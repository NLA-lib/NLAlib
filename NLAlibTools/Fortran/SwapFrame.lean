/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Dlaswp
public import NLAlibTools.Fortran.LuRoundedMatrix
public import NLAlibTools.Fortran.Range
public import NLAlibTools.Fortran.RowSwaps

/-!
# Physical arrays and scalar temporaries of DLASWP

The two arrays start at independent offsets and occupy separate caller buffers.
The layout overlays only active words, so its complete output specifies padding as well.
-/

@[expose] public section
namespace NLAlib.Fortran.RowSwaps

open Ops

/-- An arbitrary padded matrix buffer passed by sequence association. -/
structure View (m n : Nat) where
  /-- Leading dimension. -/
  lda : Nat
  /-- Offset of the top left entry. -/
  offA : Nat
  /-- Caller backing buffer. -/
  aStore : Buf Value
  /-- Columns have distinct active addresses. -/
  hld : max 1 m ≤ lda
  /-- The rectangle fits the backing buffer. -/
  ha (i : Fin m) (j : Fin n) : offA + (j.val * lda + i.val) < aStore.length

variable {m n : Nat}

/-- Image of a matrix in the caller buffer; all other words retain their caller values. -/
def View.image (x : View m n) (a : Lu.Rect m n) : Buf Value :=
  List.ofFn fun off : Fin x.aStore.length =>
    let q := off.val - x.offA
    if h : x.offA ≤ off.val ∧ q % x.lda < m ∧ q / x.lda < n then
      some (.real (a ⟨_,h.2.1⟩ ⟨_,h.2.2⟩)) else x.aStore[off.val]

@[simp] theorem View.image_length (x : View m n) (a : Lu.Rect m n) :
    (x.image a).length = x.aStore.length := by simp [image]

/-- Array argument with the same original padding as a prior call and fresh active entries. -/
def View.Holds (x : View m n) (a : Lu.Rect m n) : Prop :=
  ∀ i j, x.aStore[x.offA + (j.val * x.lda + i.val)]'(x.ha i j) = some (.real (a i j))

theorem View.image_of_holds (x : View m n) (a : Lu.Rect m n) (ha : x.Holds a) :
    x.image a = x.aStore := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [View.image, List.getElem_ofFn]
    split
    · rename_i h
      let r : Fin m := ⟨(j-x.offA) % x.lda, h.2.1⟩
      let c : Fin n := ⟨(j-x.offA) / x.lda, h.2.2⟩
      have he : x.offA + (c.val * x.lda + r.val) = j := by
        have hh := Nat.mod_add_div (j-x.offA) x.lda
        dsimp only [c,r]
        rw [mul_comm _ x.lda]
        omega
      exact (ha r c).symm.trans (by simp [he])
    · rfl

private theorem bounds (x : View m n) (i : Fin m) (j : Fin n) :
    (j.val * x.lda + i.val) % x.lda = i.val ∧ (j.val * x.lda + i.val) / x.lda = j.val := by
  have hl : i.val < x.lda := lt_of_lt_of_le i.isLt (le_trans (le_max_right ..) x.hld)
  have hp : 0 < x.lda := by omega
  simp [Nat.add_comm (j.val * x.lda), Nat.add_mul_div_right, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, hp]

theorem View.read_image (x : View m n) (a : Lu.Rect m n) (i : Fin m) (j : Fin n) :
    ((x.image a)[x.offA + (j.val*x.lda+i.val)]? : Option (Option Value)).join =
      some (.real (a i j)) := by
  rw [List.getElem?_eq_getElem (by simpa using x.ha i j)]
  simp [image, (bounds x i j).1, (bounds x i j).2]

/-- Matrix with just one word replaced. -/
def entry (a : Lu.Rect m n) (i : Fin m) (j : Fin n) (v : Rat) : Lu.Rect m n :=
  fun r c => if r = i ∧ c = j then v else a r c

theorem View.set_image (x : View m n) (a : Lu.Rect m n) (i : Fin m) (j : Fin n) (v : ℚ) :
    (x.image a).set (x.offA + (j.val*x.lda+i.val)) (some (.real v)) =
      x.image (entry a i j v) := by
  apply List.ext_getElem
  · simp
  · intro off h₁ h₂
    rw [List.getElem_set]
    by_cases he : x.offA + (j.val*x.lda+i.val) = off
    · subst off
      simp [View.image, entry, (bounds x i j).1, (bounds x i j).2]
    · simp only [he, if_false, View.image, List.getElem_ofFn, entry]
      split
      · rename_i h
        rw [if_neg]
        rintro ⟨hr,hc⟩
        have hr' := congrArg Fin.val hr
        have hc' := congrArg Fin.val hc
        dsimp at hr' hc'
        have ha := Nat.mod_add_div (off - x.offA) x.lda
        rw [hr', hc', mul_comm x.lda j.val] at ha
        omega
      · rfl

/-- Seven-argument caller layout; the pivot subrange is nonempty. The stride sign
controls traversal and its magnitude selects the integer storage words read. -/
structure Call (m n : Nat) extends View m n where
  /-- First row offset, zero-based. -/
  lo : Nat
  /-- Number of candidate pivot rows. -/
  len : Nat
  /-- Absolute pivot storage stride. -/
  stride : Nat
  /-- Negative increment selects reverse traversal. -/
  rev : Bool
  /-- Pivot buffer base offset. -/
  offP : Nat
  /-- Physical pivot buffer, including unused entries. -/
  pStore : Buf Value
  /-- Caller tape position. -/
  pos : Nat := 0
  /-- At least one row in this pivot range. -/
  hlen : 0 < len
  /-- Last candidate row exists. -/
  hrows : lo + len ≤ m
  /-- Valid default integers, including the exit index of the last 32-column strip. -/
  hint : max (n+32) (max (m+1) lda) ≤ maxInteger
  /-- Integer pivot addressing, including the last update of IX and the increment itself. -/
  hix : lo + 1 + len*stride ≤ maxInteger

/-- Signed INCX in the caller's integer word. -/
def Call.increment (x : Call m n) : Int := if x.rev then -(x.stride : Int) else x.stride

/-- Pivot vector interpreted at its actual source addresses. Unused positions can be unset. -/
def Call.Pivots (x : Call m n) (p : Fin x.len → Fin m) : Prop :=
  ∀ t, (x.pStore[x.offP + (x.lo + t.val*x.stride)]?).join =
    some (.int ((p t).val + 1 : Nat))

/-- One-based argument scalars and the two actual arrays at procedure entry/return. -/
def Call.caller (x : Call m n) (a : Buf Value) : Mem Value :=
  ⟨[[some (.int n)],a,[some (.int x.lda)],[some (.int (x.lo+1 : Nat))],
    [some (.int (x.lo+x.len : Nat))],x.pStore,[some (.int x.increment)]],x.pos⟩

/-- Conventional argument frame for the two independent array views. -/
def Call.env (x : Call m n) : Env :=
  Env.frame [x.aStore.length-x.offA,x.pStore.length-x.offP]
    [(0,0),(1,x.offA),(2,0),(3,0),(4,0),(5,x.offP),(6,0)]

/-- Temporary scalar words and the active matrix during execution. -/
structure State (m n : Nat) where
  /-- Active matrix. -/
  a : Lu.Rect m n
  /-- The ten integer locals, temporary real, and private return flag. -/
  reg : Fin 12 → Option Value

/-- Replace one scratch register. -/
def State.put (s : State m n) (r : Fin 12) (v : Value) : State m n :=
  {s with reg := Function.update s.reg r (some v)}

/-- State with allocated but uninitialized source locals and live return flag. -/
def start (a : Lu.Rect m n) : State m n :=
  ⟨a, fun r => if r = 11 then some (.logical true) else none⟩

/-- Memory under the scopes of all eleven local variables and the return flag. -/
def Call.mem (x : Call m n) (s : State m n) : Mem Value :=
  ⟨(x.caller (x.image s.a)).store ++ List.ofFn (fun r : Fin 12 => [s.reg r]),x.pos⟩

/-- Inside a sequence of DO binders, only the suffix of the index environment varies. -/
def Call.scope (x : Call m n) (extra : List Nat) : Env :=
  ⟨x.env.idx ++ extra,List.range 19⟩

/-- Chronological row-pair list corresponding to the actual signed pivot vector. -/
def Call.pairs (x : Call m n) (p : Fin x.len → Fin m) : List (Fin m × Fin m) :=
  let ps := List.ofFn fun k : Fin x.len => (⟨x.lo+k.val,by have := x.hrows; omega⟩, p k)
  if x.stride = 0 then [] else if x.rev then ps.reverse else ps

end NLAlib.Fortran.RowSwaps
