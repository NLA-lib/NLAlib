/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedBlas
public import NLAlibTools.Fortran.LuRoundedStorage
public import NLAlibTools.Fortran.LuRealization

/-!
# Realization of all rounded BLAS views in rectangular LU

The external handler reads J and JP from physical storage and implements each supported
array operation independently. At a fixed layout it works on every fully initialized
active matrix. It may inspect all its entries. Its contract specifies final memory,
including physical padding.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops LuRuntime

variable {m n : Nat}

/-- Decode every logical entry of the caller's packed rectangle. -/
def Call.readRect (x : Call m n) (μ : Mem Value) : Option (Rect m n) :=
  let entry (i : Fin m) (j : Fin n) := getReal μ (2, x.offA + (j.val * x.lda + i.val))
  if h : ∀ i j, (entry i j).isSome then some (fun i j => (entry i j).get (h i j)) else none

/-- Any initialized physical frame decodes to its active rectangle. -/
theorem Call.readRect_mem (x : Call m n) (s : Frame m n) :
    x.readRect (x.mem s) = some s.a := by
  simp [readRect, getReal, x.read_entry]

/-- Write the active matrix rectangle into the existing backing buffer, retaining every
unrelated word in it. The scratch and other caller buffers are preserved. -/
def Call.putRect (x : Call m n) (μ : Mem Value) (a : Rect m n) : Mem Value :=
  {μ with store := μ.store.modify 2 (fun buf => buf.mapIdx (fun off old =>
    let q := off - x.offA
    if h : x.offA ≤ off ∧ q % x.lda < m ∧ q / x.lda < n then
      some (.real (a ⟨_,h.2.1⟩ ⟨_,h.2.2⟩)) else old))}

/-- Overlaying the active rectangle is exactly the corresponding update to the input frame. -/
theorem Call.putRect_mem (x : Call m n) (s : Frame m n) (a : Rect m n) :
    x.putRect (x.mem s) a = x.mem {s with a := a} := by
  have hh : (x.matrix s.a).mapIdx (fun off old =>
      let q := off - x.offA
      if h : x.offA ≤ off ∧ q % x.lda < m ∧ q / x.lda < n then
        some (.real (a ⟨_,h.2.1⟩ ⟨_,h.2.2⟩)) else old) = x.matrix a := by
    apply List.ext_getElem
    · simp
    · intro off h₁ h₂
      simp only [List.getElem_mapIdx, matrix, List.getElem_ofFn]
      split <;> rfl
  exact congrArg (fun buf => (⟨(x.mem s).store.set 2 buf, x.pos⟩ : Mem Value)) hh

/-- Decode a positive one-based signed integer cell as a bounded index. -/
def indexCell (d : Nat) (μ : Mem Value) (b : Nat) : Option (Fin d) := do
  let .int t ← μ.store.get b 0 | none
  if h : 1 ≤ t ∧ (t - 1).toNat < d then return ⟨_,h.2⟩ else none

private theorem indexCell_some {μ : Mem Value} {b d : Nat} (k : Fin d)
    (h : μ.store.get b 0 = some (.int (k.val + 1))) : indexCell d μ b = some k := by
  simp [indexCell, h, k.isLt]

/-- Unit-stride scaling of the active column by an already evaluated coefficient. -/
def scaleRect (o : RoundedOps) (α : ℚ) (a : Rect m n) (k : Fin (min m n)) : Rect m n :=
  fun i j => if j = stageCol k ∧ k.val < i.val then o.scale α (a i j) else a i j

/-- Physical BLAS result handler at one valid layout, with a runtime stage decoded from J.
The shared reciprocal is rounded once and supplied as the coefficient for DSCAL. -/
def Call.viewCalls (x : Call m n) (o : RoundedOps) : Externals := fun name args ins outs μ => do
  let base := (2, x.offA)
  let k ← indexCell (min m n) μ 10
  let a ← x.readRect μ
  match name with
  | "DSWAP" =>
    guard (matchView Source.exchange args [(1,0), base, (3,0), (10,0), (11,0)] ins outs base)
    let p ← indexCell m μ 11
    return x.putRect μ (swapRows a k p)
  | "DSCAL" =>
    guard (matchView Source.scale args [(0,0), (10,0), (6,0), base, (3,0)] ins outs base)
    let pivot := a (stageRow k) (stageCol k)
    guard (pivot ≠ 0)
    return x.putRect μ (scaleRect o (o.divide 1 pivot) a k)
  | "DGER" =>
    guard (matchView Source.update args [(0,0), (10,0), (1,0), (6,0), base, (3,0)]
      ins outs base)
    return x.putRect μ (roundedGer o a k)
  | _ => none

private theorem read_stage (x : Call m n) (s : Frame m n) (k : Fin (min m n))
    (hj : s.j = some (k.val + 1)) : indexCell (min m n) (x.mem s) 10 = some k := by
  apply indexCell_some
  change s.j.map (fun t => Value.int t) = _
  rw [hj]
  simp

/-- One implementation realizes all three memory-result contracts for every stage and every
active rectangular matrix of the given layout, under the same rounded scalar operations. -/
theorem externalBlas_viewCalls (x : Call m n) (o : RoundedOps) :
    ExternalBlas (x.viewCalls o) x o := by
  constructor
  · intro k s p hj hp _
    have hJP : indexCell m (x.mem s) 11 = some p := by
      apply indexCell_some
      change s.jp.map _ = _
      rw [hp]
      rfl
    simp [Call.viewCalls, read_stage x s k hj, x.readRect_mem, hJP, matchView, x.putRect_mem]
  · intro k s hj _ hs
    have hn : s.a (stageRow k) (stageCol k) ≠ 0 := by
      intro he
      have := x.hsf
      rw [he, abs_zero] at hs
      exact (not_lt_of_ge hs) this
    have he : scaleRect o (o.divide 1 (s.a (stageRow k) (stageCol k))) s.a k =
        roundedColumn o x.sf s.a k := by
      ext i j
      simp [scaleRect, roundedColumn, RoundedOps.multiplier, hs, hn]
    simp [Call.viewCalls, read_stage x s k hj, x.readRect_mem, hn, he, matchView, x.putRect_mem]
  · intro k s hj _
    simp [Call.viewCalls, read_stage x s k hj, x.readRect_mem, matchView, x.putRect_mem]

end NLAlib.Fortran.Lu.RoundedRun
