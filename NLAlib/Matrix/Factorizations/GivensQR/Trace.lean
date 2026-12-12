/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.GivensQR.Traversal
public import NLAlib.Matrix.Factorizations.GivensQR.Elimination

/-!
# Word-level factors of full Givens QR

Every pivot uses the two stored entries of the current factor to choose the rotation applied
to both matrices. The trace includes the explicit clearing of each lower pivot.

## Main results

* `NLAlib.GivensQR.upper` establishes the upper trapezoidal shape of the computed factor.
-/
@[expose] public section
namespace NLAlib.GivensQR
open Ops

variable {m n : ℕ}

/-- One stored elimination on the factor and the matching adjoint update of the full basis. -/
noncomputable def step (M : Machine ℝ) : Transition m n := fun d i k s =>
  ⟨eliminationBasis M i k d s.r s.q, eliminationRows M i k d s.r⟩

/-- The final full basis and rectangular factor after all adjacent eliminations. -/
noncomputable def fold (M : Machine ℝ) (s : Factors m n) : Factors m n :=
  columnPrefix (step M) s n

private theorem clears (M : Machine ℝ) : ClearsPivot (step (m := m) (n := n) M) where
  zero d i k S := eliminationRows_pivot M i k d S.r
  earlier d i k S r _c h := eliminationRows_prefix M i k d S.r r h
  other d i k S _r c hi hk := eliminationRows_other M i k d S.r c hi hk

/-- Induction on the actual stored elimination sequence with both affected rows zero to the
left of each pivot. The final factor is upper trapezoidal. -/
theorem fold_invariant (M : Machine ℝ) (s₀ : Factors m n) (P : ℕ → Factors m n → Prop)
    (start : P 0 s₀) (preserve : ∀ (a : ℕ) (d : Fin n) (i k : Fin m) (s : Factors m n),
      k.val = i.val + 1 → (∀ c < d, s.r i c = 0 ∧ s.r k c = 0) →
      P a s → P (a + 1) (step M d i k s)) :
    ∃ a : ℕ, a ≤ n * m ∧ P a (fold M s₀) ∧ IsUpperTrapezoidal (fold M s₀).r :=
  traverse_invariant (step M) (clears M) s₀ P start preserve

/-- Exact upper trapezoidal shape of the factor produced by the stored elimination sequence. -/
theorem upper (M : Machine ℝ) (s : Factors m n) : IsUpperTrapezoidal (fold M s).r := by
  obtain ⟨_,_,_,h⟩ := fold_invariant M s (fun _ _ => True) trivial (by intros; trivial)
  exact h

end NLAlib.GivensQR
