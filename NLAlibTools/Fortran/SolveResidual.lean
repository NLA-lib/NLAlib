/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedResidual
public import Mathlib.Tactic.Abel

/-!
# Residual of solving with a computed pivoted LU factorization

The two triangular calls may each incur a different componentwise backward error on each
right-hand side. The LU error allowance is a matrix, so the measured entrywise bounds
from the generated factorization can be used directly. Real-valued transposition includes
the LAPACK conjugate-transpose flag in this real routine. The decomposition follows the
two-solve residual identity in `NLAlib.Matrix.Perturbation.LUErr`.

## Main results

* `forward_residual` bounds each entry after pivoting the right-hand sides before the solves.
* `transpose_residual` bounds each entry after undoing the pivots on the returned solutions.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

variable {n r : Nat}

/-- Apply a permutation by looking up the original row supplying each output row. -/
def rows (σ : Equiv.Perm (Fin n)) (B : Rect n r) : Rect n r := fun i j => B (σ i) j

/-- Unit lower square matrix decoded from the packed array. -/
def lower (P : Rect n n) : Rect n n := fun i j =>
  if j < i then P i j else if i = j then 1 else 0

/-- Upper square matrix decoded from the packed array. -/
def upper (P : Rect n n) : Rect n n := fun i j => if i ≤ j then P i j else 0

/-- Entrywise absolute values of a matrix. -/
def magnitude (B : Rect n r) : Rect n r := fun i j => |B i j|

/-- Componentwise relative backward error required of a single triangular solve. The
allowance weights the computed entries in each right-hand side independently. -/
def TriangularError (η : ℚ) (T : Rect n n) (B X : Rect n r) : Prop :=
  ∀ i j, |B i j - (T * X) i j| ≤ η * (magnitude T * magnitude X) i j

/-- The square indexing agrees with the rectangular factors used in the LU theorem. -/
theorem square_packed_product (P : Rect n n) :
    packedLower P * packedUpper P = lower P * upper P := by
  ext i j
  simp only [Matrix.mul_apply]
  let e : Fin (min n n) ≃ Fin n := finCongr (min_self n)
  calc
    _ = ∑ t : Fin (min n n), lower P i (e t) * upper P (e t) j := by
      apply Finset.sum_congr rfl
      intro t _
      have eqval : i.val = t.val ↔ i = e t := by
        change i.val = t.val ↔ i = ⟨t.val, _⟩
        exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp only [packedLower, packedUpper, lower, upper, eqval]
      rfl
    _ = _ := e.sum_comp (fun t => lower P i t * upper P t j)

/-- Three terms from the factorization, first triangular solve, and second triangular solve.
The factorization allowance `E` is in the row order of the packed factors. -/
def solveBudget (E F G : Rect n n) (η₁ η₂ : ℚ) (Y X : Rect n r) : Rect n r :=
  E * magnitude X + η₁ • (magnitude F * magnitude Y) +
    magnitude F * (η₂ • (magnitude G * magnitude X))

private theorem abs_product {A E : Rect n n} {X H : Rect n r}
    (ha : ∀ i j, |A i j| ≤ E i j) (hx : ∀ i j, |X i j| ≤ H i j)
    (i : Fin n) (j : Fin r) : |(A * X) i j| ≤ (E * H) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (ha i k) (hx k j) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))

private theorem two_solves {A F G E : Rect n n} {B X Y : Rect n r} {η₁ η₂ : ℚ}
    (hA : ∀ i j, |A i j - (F * G) i j| ≤ E i j)
    (h₁ : TriangularError η₁ F B Y) (h₂ : TriangularError η₂ G Y X)
    (i : Fin n) (j : Fin r) :
    |B i j - (A * X) i j| ≤ solveBudget E F G η₁ η₂ Y X i j := by
  have h : B - A * X = -((A - F * G) * X) + (B - F * Y) + F * (Y - G * X) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  change |(B - A * X) i j| ≤ _
  rw [h]
  simp only [Matrix.add_apply, Matrix.neg_apply]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_neg]
    exact add_le_add (abs_product hA (fun _ _ => le_rfl) i j) (h₁ i j)
  · exact abs_product (fun _ _ => le_rfl) h₂ i j

private theorem rows_mul (σ : Equiv.Perm (Fin n)) (A : Rect n n) (X : Rect n r) :
    rows σ A * X = rows σ (A * X) := by ext i j; rfl

/-- In the `N` path the first solve receives the permuted right-hand sides. Undo the row
order on the three residual terms to bound the original system in its caller's order. -/
theorem forward_residual {A P E : Rect n n} {B X Y : Rect n r} {ηL ηU : ℚ}
    (σ : Equiv.Perm (Fin n))
    (hA : ∀ i j, |A (σ i) j - (lower P * upper P) i j| ≤ E i j)
    (hL : TriangularError ηL (lower P) (rows σ B) Y)
    (hU : TriangularError ηU (upper P) Y X) (i : Fin n) (j : Fin r) :
    |B i j - (A * X) i j| ≤ solveBudget E (lower P) (upper P) ηL ηU Y X (σ.symm i) j := by
  have h := two_solves (A := rows σ A) hA hL hU (σ.symm i) j
  simpa only [rows_mul, rows, Equiv.apply_symm_apply] using h

private theorem transpose_mul_unpermute (σ : Equiv.Perm (Fin n)) (A : Rect n n)
    (Z : Rect n r) : (rows σ A).transpose * Z = A.transpose * rows σ.symm Z := by
  ext i j
  change (∑ k, A (σ k) i * Z k j) = ∑ k, A k i * Z (σ.symm k) j
  simpa only [Equiv.symm_apply_apply] using
    Equiv.sum_comp σ (fun k => A k i * Z (σ.symm k) j)

/-- In the transpose path the upper-transposed solve precedes the lower-transposed solve.
The generated code reverses the row swaps on the last intermediate solution `Z`. -/
theorem transpose_residual {A P E : Rect n n} {B Z Y : Rect n r} {ηL ηU : ℚ}
    (σ : Equiv.Perm (Fin n))
    (hA : ∀ i j, |A (σ i) j - (lower P * upper P) i j| ≤ E i j)
    (hU : TriangularError ηU (upper P).transpose B Y)
    (hL : TriangularError ηL (lower P).transpose Y Z) (i : Fin n) (j : Fin r) :
    |B i j - (A.transpose * rows σ.symm Z) i j| ≤
      solveBudget E.transpose (upper P).transpose (lower P).transpose ηU ηL Y Z i j := by
  rw [← transpose_mul_unpermute]
  apply two_solves _ hU hL
  intro k t
  rw [← Matrix.transpose_mul]
  exact hA t k

end NLAlib.Fortran.Lu.Solve
