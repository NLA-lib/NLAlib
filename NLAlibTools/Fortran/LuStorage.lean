/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuPrimitives

/-!
# Physical views for the exact LU iteration

The mathematical rectangle is laid out at the caller's base address using the
given leading dimension. Words outside its logical rows and columns retain
their previous contents. The first pivot occupies one word of a separate buffer.

## Main results

* `Input.active_get_matrix` recovers any exact matrix entry from its physical word.
* `Input.active_divide` identifies one direct-division assignment with one memory update.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

open Ops

variable {m n : Nat}

/-- Every buffer shape is retained by the physical image. -/
theorem Layout.image_shape (l : Layout) (s : State m n) :
    (l.image s).store.shape = l.base.store.shape := by
  apply List.ext_getElem?
  intro b
  cases h : l.base.store[b]? <;> simp [Layout.image, Store.shape, h]

/-- Every primitive sees the caller's original capacities and scalar widths. -/
theorem Input.active_shape (x : Input m n) (s : State m n) :
    (x.active s).store.shape = x.layout.base.store.shape :=
  x.layout.image_shape _

/-- Read any physical cell by mapping its original word through the address decoder. -/
theorem Layout.image_get (l : Layout) (s : State m n) (b k : Nat) :
    (l.image s).store.get b k = (l.base.store[b]?.bind fun buf =>
      (buf[k]?).bind (l.word s b k)) := by
  simp only [Store.get, Layout.image, List.getElem?_mapIdx]
  cases l.base.store[b]? with
  | none => rfl
  | some buf =>
    simp only [Option.map_some, Option.bind_some, List.getElem?_mapIdx]
    cases buf[k]? <;> rfl

/-- Decode one of the active matrix entries; neither padding nor the contents of the
caller's backing buffer outside the view enter the result. -/
theorem Input.active_get_matrix (x : Input m n) (s : State m n)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (x.active s).store.get 2 (x.offA + (i.val + x.lda * j.val)) = some (.real (s.a i j)) := by
  have hj : x.lda * j.val ≤ n * x.lda := by
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have hk : x.offA + (i.val + x.lda * j.val) < x.aSpace.length := by
    have := x.a_fits
    omega
  unfold active
  rw [Layout.image_get]
  change (some x.aSpace |>.bind fun buf =>
    buf[x.offA + (i.val + x.lda * j.val)]? |>.bind _) = _
  rw [Option.bind_some, List.getElem?_eq_getElem hk, Option.bind_some]
  apply Layout.matrixWord_entry x.layout _ x.stride_ok

/-- All words of the pivot buffer except its first active entry retain the caller's values. -/
theorem Input.active_get_piv_other (x : Input m n) (s : State m n) {k : Nat}
    (hk : k ≠ x.offPiv) : (x.active s).store.get 4 k = (x.pivSpace[k]?).join := by
  change (x.layout.image _).store.get _ _ = _
  rw [Layout.image_get]
  change (x.pivSpace[k]?.bind fun old => if k = x.offPiv then _ else old) = _
  simp only [if_neg hk]
  cases x.pivSpace[k]? <;> rfl

/-- Read the physical one-based pivot-log entry, including its possible uninitialized input. -/
theorem Input.active_get_piv (x : Input m n) (s : State m n) :
    (x.active s).store.get 4 x.offPiv = s.ipiv.map Value.int := by
  change (x.layout.image _).store.get _ _ = _
  rw [Layout.image_get]
  have hp : x.offPiv < x.pivSpace.length := by have := x.piv_fits; omega
  change (x.pivSpace[x.offPiv]?.bind fun _ => if x.offPiv = x.offPiv then _ else _) = _
  simp only [List.getElem?_eq_getElem hp, Option.bind_some, if_true]

/-- Word addresses before the matrix or outside its active rows or columns (including
padding) contain precisely what the caller supplied. -/
theorem Input.active_get_matrix_frame (x : Input m n) (s : State m n) (k : Nat)
    (hk : k < x.offA ∨ m + 1 ≤ (k - x.offA) % x.lda ∨ n + 1 ≤ (k - x.offA) / x.lda) :
    (x.active s).store.get 2 k = (x.aSpace[k]?).join := by
  change (x.layout.image _).store.get _ _ = _
  rw [Layout.image_get]
  change (x.aSpace[k]?.bind fun old => x.layout.matrixWord s.a k old) = _
  cases hcell : x.aSpace[k]? with
  | none => rfl
  | some old =>
    change x.layout.matrixWord s.a k old = old
    by_cases hb : x.offA ≤ k
    · have hloc : ¬((k - x.offA) % x.lda < m + 1 ∧ (k - x.offA) / x.lda < n + 1) := by
        omega
      simp [Layout.matrixWord, Input.layout, hb, hloc]
    · simp [Layout.matrixWord, Input.layout, hb]

/-- A pointwise one-word change to an image is exactly one Ops memory update, with the
same bounds behavior, even in buffers with uninitialized words. -/
theorem Layout.image_upd_of_word (l : Layout) (s t : State m n) (b k : Nat) (v : Value)
    (changeWord : ∀ b' k' old, l.word t b' k' old =
      if b' = b ∧ k' = k then some v else l.word s b' k' old) :
    (l.image s).upd (b, k) v = l.image t := by
  refine congrArg (fun st => (⟨st, l.base.pos⟩ : Mem Value)) ?_
  change ((l.image s).store.upd b k v) = (l.image t).store
  apply List.ext_getElem?
  intro j
  rw [Store.getElem?_upd]
  simp only [image, List.getElem?_mapIdx]
  cases hj : l.base.store[j]? with
  | none => simp
  | some buf =>
    simp only [Option.map_some]
    by_cases h : b = j
    · subst j
      simp only [if_true, Option.some.injEq]
      apply List.ext_getElem
      · simp
      · intro t' h₁ h₂
        simp only [List.getElem_set, List.getElem_mapIdx, changeWord, true_and]
        by_cases ht : k = t' <;> simp [ht, Ne.symm]
    · simp only [if_neg h, Option.some.injEq, List.mapIdx_eq_mapIdx_iff]
      intro j' hj'
      rw [changeWord, if_neg (by tauto)]

/-- Changing an active column-zero entry changes precisely the expected physical word. -/
theorem Layout.matrixWord_divide (l : Layout) (a : Panel m n) (hm : m + 1 ≤ l.lda)
    (r : Fin (m + 1)) (k : Nat) (old : Option Value) :
    l.matrixWord (divideRow a r.val) k old =
      if k = l.offA + r.val then some (.real (a r 0 / a 0 0)) else l.matrixWord a k old := by
  by_cases he : k = l.offA + r.val
  · subst k
    have h := l.matrixWord_entry (divideRow a r.val) hm r 0 old
    simpa [divideRow] using h
  · rw [if_neg he]
    unfold matrixWord
    split
    · rename_i hb
      dsimp only
      split
      · rename_i hinside
        simp only [Option.some.injEq, Value.real.injEq, divideRow]
        apply if_neg
        rintro ⟨hr, hc⟩
        have hc' := congrArg Fin.val hc
        change (k - l.offA) / l.lda = 0 at hc'
        have heq := Nat.mod_add_div (k - l.offA) l.lda
        rw [hc', Nat.mul_zero, Nat.add_zero] at heq
        exact he (by omega)
      · rfl
    · rfl

/-- A physical write at row r in the first column realizes the corresponding mathematical
scalar-division assignment and leaves all other cells and buffers alone. -/
theorem Input.active_divide (x : Input m n) (s : State m n) (r : Fin (m + 1)) :
    (x.active s).upd (2, x.offA + r.val) (.real (s.a r 0 / s.a 0 0)) =
      x.active {s with a := divideRow s.a r.val} := by
  apply Layout.image_upd_of_word
  intro b k old
  by_cases hb : b = 2
  · subst b
    simp only [true_and]
    exact x.layout.matrixWord_divide s.a x.stride_ok r k old
  · rw [if_neg (by tauto)]
    unfold Layout.word
    split <;> first | rfl | contradiction

end NLAlib.Fortran.Lu
