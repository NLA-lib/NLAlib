/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuBlas

/-!
# Joint realization of the exact first-iteration BLAS views

For each valid layout a single physical backend reads the current rectangular
matrix and row index, applies the requested independent BLAS action and writes
the result back into the same active cells. The alias and offset profile is
fixed by the caller's layout. This supplies a constructive consistency witness
for the three exact external hypotheses across all input matrix values.

## Main results

* `firstBlas_viewCalls` realizes the three contracts simultaneously.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

open Ops LuRuntime

variable {m n : Nat}

/-- Decode all active rational words of a physical matrix. An out-of-bounds or
uninitialized active word fails while padding is never examined. -/
def Input.readPanel (x : Input m n) (mem : Mem Value) : Option (Panel m n) :=
  let entry (i : Fin (m + 1)) (j : Fin (n + 1)) :=
    getReal mem (2, x.offA + (i.val + x.lda * j.val))
  if h : ∀ i j, (entry i j).isSome then
    some (fun i j => (entry i j).get (h i j))
  else none

/-- Matrix recovery for an arbitrary finite input and arbitrary valid column stride. -/
theorem Input.readPanel_active (x : Input m n) (s : State m n) :
    x.readPanel (x.active s) = some s.a := by
  have he (i : Fin (m + 1)) (j : Fin (n + 1)) :
      getReal (x.active s) (2, x.offA + (i.val + x.lda * j.val)) = some (s.a i j) := by
    simp [getReal, x.active_get_matrix s i j]
  simp [readPanel, he]

/-- Replace exactly the active matrix cells of the given buffer, preserving all
other caller words, including unused words in the same buffer. -/
def Layout.putPanel (l : Layout) (a : Panel m n) (mem : Mem Value) : Mem Value :=
  {mem with store := mem.store.modify 2 (fun buf => buf.mapIdx (l.matrixWord a))}

private theorem matrixWord_overlay (l : Layout) (a b : Panel m n) (k : Nat) (old : Option Value) :
    l.matrixWord a k (l.matrixWord b k old) = l.matrixWord a k old := by
  by_cases hb : l.offA ≤ k <;>
    by_cases hloc : (k - l.offA) % l.lda < m + 1 ∧ (k - l.offA) / l.lda < n + 1 <;>
    simp [Layout.matrixWord, hb, hloc]

/-- Writing a fresh physical matrix is exactly the state update on its active rectangle. -/
theorem Layout.putPanel_image (l : Layout) (s : State m n) (a : Panel m n) :
    l.putPanel a (l.image s) = l.image {s with a := a} := by
  refine congrArg (fun st => (⟨st, l.base.pos⟩ : Mem Value)) ?_
  change ((l.image s).store.modify 2 _) = (l.image _).store
  apply List.ext_getElem?
  intro b
  simp only [List.getElem?_modify, image, List.getElem?_mapIdx]
  cases hb : l.base.store[b]? with
  | none => simp
  | some buf =>
    simp only [Option.map_some]
    by_cases h : 2 = b
    · subst b
      simp only [if_true]
      apply congrArg some
      apply List.ext_getElem
      · simp
      · intro k _ _
        simp only [List.getElem_mapIdx]
        exact matrixWord_overlay l _ _ k _
    · simp only [if_neg h]
      apply congrArg some
      apply List.mapIdx_eq_mapIdx_iff.mpr
      intro k hk
      unfold word
      split <;> first | rfl | contradiction

/-- Rebind the physical overlay specifically to the active first-iteration state. -/
theorem Input.putPanel_active (x : Input m n) (s : State m n) (a : Panel m n) :
    x.layout.putPanel a (x.active s) = x.active {s with a := a} :=
  x.layout.putPanel_image {s with j := some 1} a

/-- For the supported physical views, check the external function's actual expressions
and ordered base operands before interpreting a call. -/
def matchView (source : Code) (args : List Expr) (expected ins outs : List Address)
    (base : Address) : Bool :=
  decide (args = Source.actuals source ∧ expected = ins ∧ outs = [base])

/-- Exact actions for the three first-iteration BLAS views at one caller layout.
The same handler works on every active rational matrix at that layout. It obtains
JP from the actual memory and rejects unsupported operands or a pivot outside the view. -/
def Input.viewCalls (x : Input m n) : Externals := fun name args ins outs mem => do
  let base := (2, x.offA)
  let a ← x.readPanel mem
  match name with
  | "DSWAP" =>
    guard (matchView Source.exchange args [(1,0), base, (3,0), (10,0), (11,0)] ins outs base)
    let .int jp ← mem.store.get 11 0 | none
    if h : 1 ≤ jp ∧ (jp - 1).toNat < m + 1 then
      return x.layout.putPanel (swap a ⟨_, h.2⟩) mem
    else none
  | "DSCAL" =>
    guard (matchView Source.scale args [(0,0), (10,0), (6,0), base, (3,0)] ins outs base)
    guard (a 0 0 ≠ 0)
    return x.layout.putPanel (scal a (1 / a 0 0)) mem
  | "DGER" =>
    guard (matchView Source.update args [(0,0), (10,0), (1,0), (6,0), base, (3,0)]
      ins outs base)
    return x.layout.putPanel (ger a (-1)) mem
  | _ => none

/-- A single concrete external handler obeys all three laws for arbitrary active values
at any fixed valid layout. These are exactly the supported first-iteration BLAS views. -/
theorem firstBlas_viewCalls (x : Input m n) : FirstBlas (x.viewCalls) x := by
  constructor
  · intro s p hp _
    have hjp : (x.active s).store.get 11 0 = some (.int (p.val + 1)) := by
      unfold Input.active
      rw [Layout.image_get]
      change s.jp.map _ = _
      rw [hp]; rfl
    have hp' : 1 ≤ (p.val : Int) + 1 ∧ ((p.val : Int) + 1 - 1).toNat < m + 1 := by
      constructor <;> omega
    simpa [Input.viewCalls, x.readPanel_active, matchView, hjp, hp'] using
      x.putPanel_active s (swap s.a p)
  · intro s _ hs
    have hn : s.a 0 0 ≠ 0 := by
      intro hz
      have hneg : x.sfmin ≤ 0 := by simpa [hz] using hs
      exact (not_le_of_gt x.sfmin_pos) hneg
    simpa [Input.viewCalls, x.readPanel_active, matchView, hn] using
      x.putPanel_active s (scal s.a (1 / s.a 0 0))
  · intro s _
    simpa [Input.viewCalls, x.readPanel_active, matchView] using
      x.putPanel_active s (ger s.a (-1))

end NLAlib.Fortran.Lu
