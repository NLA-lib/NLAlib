/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.RowSwaps
public import NLAlibTools.Fortran.LuRoundedOutput
public import Mathlib.Data.List.OfFn

/-!
# Passing the square LU pivot log and success status to a solve

## Main results

* `order_square_log` identifies the row swaps consumed by the solve with the LU permutation.
* `diagonal_of_success` recovers nonzero stored diagonal entries from the factorization status.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

open RoundedRun

variable {n : Nat}

/-- The pivot list read by the square solve: each stage exchanges its current row for
the absolute one-based IPIV entry, converted back to zero-based indexing. -/
def squarePivot (p : Fin (min n n) → Fin n) (k : Fin n) : Fin n :=
  p ⟨k.val, by simpa only [min_self] using k.isLt⟩

private theorem order_prefix (p : Fin (min n n) → Fin n) (k : Nat) (hk : k ≤ n) :
    RowSwaps.order (List.ofFn fun i : Fin k =>
      let j : Fin n := i.castLE hk
      (j, squarePivot p j)) = pivotOrder p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k ≤ n := by omega
    have hk₁ : k < min n n := by omega
    rw [List.ofFn_succ', List.concat_eq_append, RowSwaps.order, List.foldl_append]
    change (Equiv.swap (⟨k, _⟩ : Fin n) (p ⟨k, hk₁⟩)).trans
      (RowSwaps.order (List.ofFn fun i : Fin k =>
        let j : Fin n := i.castLE hk'
        (j, squarePivot p j))) = _
    rw [ih hk', pivotOrder, dif_pos hk₁]
    rfl

/-- Chronological swap order on all square IPIV entries is the permutation which occurred
in the componentwise factorization residual. -/
theorem order_square_log (p : Fin (min n n) → Fin n) :
    RowSwaps.order (List.ofFn fun k => (k, squarePivot p k)) = pivotOrder p (min n n) := by
  rw [show pivotOrder p (min n n) = pivotOrder p n from congrArg _ (min_self n)]
  exact order_prefix p n le_rfl

private theorem roundedStep_diagonal_lt {m t : Nat} (op : RoundedOps) (sf : ℚ)
    (a : Rect m t) (p : Fin m) (k h : Fin (min m t)) (ha : h.val ≤ p.val)
    (hlt : k.val < h.val) :
    roundedStep op sf a h p (stageRow k) (stageCol k) = a (stageRow k) (stageCol k) := by
  have hne : stageRow k ≠ stageRow h := fun he =>
    Nat.ne_of_lt hlt (congrArg (fun v : Fin m => v.val) he)
  have hnp : stageRow k ≠ p := fun he => (Nat.ne_of_lt (hlt.trans_le ha)) (congrArg Fin.val he)
  simp [roundedStep, roundedGer, roundedColumn, swapRows,
    show ¬ h.val < (stageRow k).val from not_lt_of_ge hlt.le,
    Equiv.swap_apply_of_ne_of_ne hne hnp]

private theorem preserved_pivot {m l : Nat} (op : RoundedOps) (x : RoundedRun.Call m l)
    (pick : Selector m l) (hp : ∀ a k, StagePivot a k (pick a k)) (s : Frame m l)
    (k : Fin (min m l)) (t : Nat) (hk : k.val < t) (ht : t ≤ min m l) :
    (states op x pick s t).a (stageRow k) (stageCol k) = pivotWord op x pick s k := by
  induction t with
  | zero => omega
  | succ t ih =>
    have ht' : t < min m l := by omega
    let h : Fin (min m l) := ⟨t, ht'⟩
    let a := (states op x pick s t).a
    change (states op x pick s (t+1)).a _ _ = _
    rw [states, dif_pos ht']
    change roundedStep op x.sf a h (pick a h) (stageRow k) (stageCol k) = _
    by_cases he : t = k.val
    · subst t
      change roundedStep op x.sf _ k _ (stageRow k) (stageCol k) = _
      simp [roundedStep, roundedGer, roundedColumn, swapRows, stageRow, pivotWord, selected, a, h]
    · rw [roundedStep_diagonal_lt op x.sf a _ k h (hp a h).active (by dsimp [h]; omega)]
      exact ih (by omega) (by omega)

/-- A zero returned INFO gives all nonzero upper-factor diagonal entries in the packed array.
The proof follows the permanent position of the pivot through all later row interchanges. -/
theorem diagonal_of_success (op : RoundedOps) (x : RoundedRun.Call n n) (pick : Selector n n)
    (hp : ∀ a k, StagePivot a k (pick a k)) (a : Rect n n)
    (success : (finished op x pick (x.initial a)).info = 0) (i : Fin n) :
    (finished op x pick (x.initial a)).a i i ≠ 0 := by
  let k : Fin (min n n) := ⟨i.val, by simpa only [min_self] using i.isLt⟩
  have hi := preserved_pivot op x pick hp (x.initial a) k (min n n) k.isLt le_rfl
  change (states op x pick (x.initial a) (min n n)).a i i ≠ 0
  change (states op x pick (x.initial a) (min n n)).a i i = _ at hi
  rw [hi]
  have hstat := states_status op x pick (x.initial a) rfl (min n n) le_rfl
  rw [show (states op x pick (x.initial a) (min n n)).info = 0 from success] at hstat
  rcases hstat with h | ⟨t, ht, _⟩
  · exact h.2 k k.isLt
  · omega

end NLAlib.Fortran.Lu.Solve
