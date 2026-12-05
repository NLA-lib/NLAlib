/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SolveAccuracy
public import NLAlibTools.Fortran.SolveSubstitution
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Realizations of the triangular numerical contracts

The exact rational solve works simultaneously on all four flags at a valid packed
factor. A conventional substitution backend that rounds each arithmetic step can use
the standard-model trace theorem on the right-hand sides actually executed.

## Main results

* `exact_contract` realizes the four numerical laws with zero error.
* `substitution_contract` supplies the dimension-dependent coefficient for a backend
  admitting the specified standard-model traces.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

variable {n r : Nat}

private theorem factor_det (P : Rect n n) (hd : ∀ i, P i i ≠ 0) (k : TriKind) :
    IsUnit (k.factor P).det := by
  have hl : (lower P).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [lower, not_lt_of_ge hij.le, ne_of_lt hij]
  have hu : (upper P).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [upper, not_le_of_gt hij]
  have hL : (lower P).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hl]
    simp [lower]
  have hU : (upper P).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hu]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simpa only [upper, le_refl, if_true] using hd i
  cases k <;> simp only [TriKind.factor, Matrix.det_transpose, hL] <;>
    first | exact isUnit_one | exact isUnit_iff_ne_zero.mpr hU

/-- Mathematical exact realization, defined on all inputs and used only on successful
packed factorizations. Each call reads the triangular factor for its particular flag. -/
noncomputable def exactPass (P : Rect n n) (k : TriKind) (B : Rect n r) : Rect n r :=
  (k.factor P)⁻¹ * B

/-- One common realization satisfies every DTRSM flag on every RHS at zero error. -/
theorem exact_contract (P : Rect n n) :
    TriangularContract P (fun _ => 0) (exactPass P) (fun _ (_ : Rect n r) => True) := by
  intro k b hd _ i j
  have heq : k.factor P * exactPass P k b = b :=
    Matrix.mul_nonsing_inv_cancel_left _ _ (factor_det P hd k)
  simp only [heq, sub_self, abs_zero, zero_mul, le_refl]

/-- If an implementation realizes the four triangular substitutions under its per-RHS
arithmetic range and relative error law, the corresponding contract coefficient is
$((1-u)^n)^{-1}-1$ for each call. Each column may have different rounding errors. -/
theorem substitution_contract (P : Rect n n) {u : ℚ} (hu : 0 ≤ u) (hu₁ : u < 1)
    (tri : TriKind → Rect n r → Rect n r) :
    TriangularContract P (fun _ => substitutionAllowance n u) tri
      (fun k b => SubstitutionColumns u (k.factor P) b (tri k b)) :=
  fun _ _ _ hr => hr.triangular_error hu hu₁

end NLAlib.Fortran.Lu.Solve
