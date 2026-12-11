/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.RealJacobiMaxFree
public import NLAlib.Krylov.Functions.ExponentialOptimality.ShiftReduction

/-!
# Scalar shifts of leading Jacobi blocks

Track the effect of a scalar shift on both the exponential and polynomial defect.

## Main results

* `cfc_exp_sub_smul_one`
* `polyDefectNat_exp_sub_smul_one`
-/

set_option maxHeartbeats 400000

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder NNReal BigOperators

@[expose] public section

namespace NLAlib

open NLAlib

/-- Positive exponential functional calculus under a real scalar shift. -/
theorem cfc_exp_sub_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (theta : ℝ) :
    cfc Real.exp (A - theta • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Real.exp (-theta) • cfc Real.exp A := by
  rw [show A - theta • (1 : Matrix (Fin n) (Fin n) ℝ) =
    (1 : ℝ) • A + (-theta) • (1 : Matrix (Fin n) (Fin n) ℝ) by module]
  rw [hA.cfc_affine]
  have hfun : (fun x : ℝ => Real.exp (1 * x + -theta)) =
      (fun x => Real.exp (-theta) * Real.exp x) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _)]

/-- Defect of the positive exponential under a real scalar shift. -/
theorem polyDefectNat_exp_sub_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (theta : ℝ) (b : Fin n → ℝ) (d : ℕ) :
    polyDefectNat (A - theta • (1 : Matrix (Fin n) (Fin n) ℝ)) b Real.exp d =
      Real.exp (-theta) * polyDefectNat A b Real.exp d := by
  rw [show A - theta • (1 : Matrix (Fin n) (Fin n) ℝ) =
    (1 : ℝ) • A + (-theta) • (1 : Matrix (Fin n) (Fin n) ℝ) by module]
  rw [polyDefectNat_affine hA one_ne_zero]
  have hfun : (fun x : ℝ => Real.exp (1 * x + -theta)) =
      (fun x => Real.exp (-theta) * Real.exp x) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, polyDefectNat_const_mul, abs_of_pos (Real.exp_pos _)]

/-- The leading principal block commutes with a scalar matrix shift. -/
theorem submatrix_sub_smul_one {k n : ℕ} {e : Fin k → Fin n}
    (he : Function.Injective e) (A : Matrix (Fin n) (Fin n) ℝ) (theta : ℝ) :
    (A - theta • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix e e =
      A.submatrix e e - theta • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.one_apply]
  · have heij : e i ≠ e j := fun h => hij (he h)
    simp [Matrix.one_apply, hij, heij]

/-- The explicit leading-block residual scales exactly under a common scalar shift. -/
theorem cfc_exp_sub_extend_sub_smul_one {k n : ℕ} [NeZero k] [NeZero n]
    {e : Fin k → Fin n} (he : Function.Injective e)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsHermitian) (theta : ℝ) :
    cfc Real.exp (J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Pi.single 0 1 -
        Function.extend e
          (cfc Real.exp ((J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix e e) *ᵥ
            Pi.single 0 1) 0 =
      Real.exp (-theta) •
        (cfc Real.exp J *ᵥ Pi.single 0 1 -
          Function.extend e
            (cfc Real.exp (J.submatrix e e) *ᵥ Pi.single 0 1) 0) := by
  have hextend (x : Fin k → ℝ) :
      Function.extend e (Real.exp (-theta) • x) 0 =
        Real.exp (-theta) • Function.extend e x 0 := by
    simpa using Function.extend_smul (Real.exp (-theta)) e x (0 : Fin n → ℝ)
  rw [submatrix_sub_smul_one he, cfc_exp_sub_smul_one hJ,
    cfc_exp_sub_smul_one (hJ.submatrix e), Matrix.smul_mulVec, Matrix.smul_mulVec,
    hextend, ← smul_sub]

/-- The spectral norm of a symmetric principal compression is bounded by that of the full
matrix.  Thus `specNorm K` is a convenient formalization of the largest Ritz value. -/
theorem specNorm_submatrix_le_trans {k n : ℕ} {e : Fin k → Fin n}
    (he : Function.Injective e) (J : Matrix (Fin n) (Fin n) ℝ) {rho : ℝ}
    (hrho : specNorm J ≤ rho) : specNorm (J.submatrix e e) ≤ rho :=
  (specNorm_submatrix_le J he he).trans hrho

/-- Shifting by a principal compression's spectral norm makes it nonpositive. -/
theorem sub_specNorm_smul_one_nonpos {k : ℕ} {K : Matrix (Fin k) (Fin k) ℝ}
    (hK : K.IsHermitian) :
    K - specNorm K • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ 0 := by
  have h := hK.le_specNorm_smul_one
  exact sub_nonpos.mpr h

/-- The diagonal lower bound needed for the first tail equation after the Ritz shift. -/
theorem neg_rho_le_diag_sub_specNorm_submatrix {k n : ℕ} {e : Fin k → Fin n}
    (he : Function.Injective e) {J : Matrix (Fin n) (Fin n) ℝ}
    (hJnonneg : ∀ i j, 0 ≤ J i j) {rho : ℝ} (hrho : specNorm J ≤ rho) (i : Fin n) :
    -rho ≤ J i i - specNorm (J.submatrix e e) := by
  have htheta := specNorm_submatrix_le_trans he J hrho
  have hdiag := hJnonneg i i
  linarith

/-- Time-dependent form of the scalar-shift identity for positive exponentials. -/
theorem cfc_exp_smul_sub_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (theta s : ℝ) :
    cfc (fun x => Real.exp (s * x)) (A - theta • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Real.exp (-s * theta) • cfc (fun x => Real.exp (s * x)) A := by
  rw [show A - theta • (1 : Matrix (Fin n) (Fin n) ℝ) =
    (1 : ℝ) • A + (-theta) • (1 : Matrix (Fin n) (Fin n) ℝ) by module]
  rw [hA.cfc_affine]
  have hfun : (fun x : ℝ => Real.exp (s * (1 * x + -theta))) =
      (fun x => Real.exp (-s * theta) * Real.exp (s * x)) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _)]

/-- The Ritz-shifted head propagator is a contraction, with no growing exponential
factor. -/
theorem specNorm_exp_smul_sub_specNorm_smul_one_le_one {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) {s : ℝ} (hs : 0 ≤ s) :
    specNorm (NormedSpace.exp
      (s • (K - specNorm K • (1 : Matrix (Fin n) (Fin n) ℝ)))) ≤ 1 := by
  rw [← (hK.sub (isHermitian_real_smul_one (specNorm K))).cfc_exp_eq_matrix_exp_smul,
    cfc_exp_smul_sub_smul_one hK, hK.cfc_exp_eq_matrix_exp_smul,
    specNorm_real_smul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-s * specNorm K) * specNorm (NormedSpace.exp (s • K))
      ≤ Real.exp (-s * specNorm K) * Real.exp (specNorm (s • K)) :=
        mul_le_mul_of_nonneg_left (specNorm_exp_le _) (Real.exp_pos _).le
    _ = Real.exp (-s * specNorm K) * Real.exp (s * specNorm K) := by
      rw [specNorm_real_smul, abs_of_nonneg hs]
    _ = 1 := by
      rw [← Real.exp_add]
      simp

/-- The energy of a nonpositive real symmetric generator is nonpositive. -/
theorem inner_toEuclideanCLMReal_nonpos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA0 : A ≤ 0) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (toEuclideanCLMReal A x) ≤ 0 := by
  have hp := (Matrix.le_iff.mp hA0).re_quadForm_nonneg x.ofLp
  have hid : inner ℝ x (Matrix.toEuclideanLin A x) =
      RCLike.re (quadForm A x.ofLp) := by
    simp only [PiLp.inner_apply, quadForm, dotProduct, map_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    convert! real_inner_eq_re_inner ℝ (x.ofLp i) ((A *ᵥ x.ofLp) i) using 1
    simp only [RCLike.inner_apply, mul_comm]
    rfl
  change inner ℝ x (Matrix.toEuclideanLin A x) ≤ 0
  rw [hid]
  simpa only [zero_sub, quadForm_neg_left, map_neg, neg_nonneg] using hp

/-- Entrywise nonnegativity is preserved by a real scalar shift of the generator. -/
theorem dgkExpCurve_sub_smul_one_nonneg {n : ℕ} [NeZero n]
    {J : Matrix (Fin n) (Fin n) ℝ}
    (hJnonneg : ∀ i j, 0 ≤ J i j) (theta : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ i, 0 ≤ dgkExpCurve (J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 s i := by
  let B := J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hscalar : s • B = s • J + (-(s * theta)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [B]
    module
  have hfactor : NormedSpace.exp (s • B) = Real.exp (-(s * theta)) • NormedSpace.exp (s • J) := by
    rw [hscalar, exp_add_real_smul_one]
  intro i
  change 0 ≤ (NormedSpace.exp (s • B) *ᵥ Pi.single (0 : Fin n) 1) i
  rw [hfactor, Matrix.smul_mulVec]
  exact mul_nonneg (Real.exp_pos _).le (exp_smul_mulVec_single_nonneg hJnonneg hs 0 i)

/-- Transfer a positive-exponential estimate from a commonly shifted Jacobi problem. -/
theorem real_jacobi_bound_of_sub_smul_one {k n d : ℕ} [NeZero k] [NeZero n]
    {e : Fin k → Fin n} (he : Function.Injective e)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsHermitian) (theta C : ℝ)
    (hshift : ‖WithLp.toLp 2
        (cfc Real.exp (J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Pi.single 0 1 -
          Function.extend e
            (cfc Real.exp ((J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix e e) *ᵥ
              Pi.single 0 1) 0)‖ ≤
        C * polyDefectNat (J - theta • (1 : Matrix (Fin n) (Fin n) ℝ))
          (Pi.single 0 1) Real.exp d) :
    ‖WithLp.toLp 2 (cfc Real.exp J *ᵥ Pi.single 0 1 -
        Function.extend e
          (cfc Real.exp (J.submatrix e e) *ᵥ Pi.single 0 1) 0)‖ ≤
      C * polyDefectNat J (Pi.single 0 1) Real.exp d := by
  rw [cfc_exp_sub_extend_sub_smul_one he hJ,
    polyDefectNat_exp_sub_smul_one hJ, WithLp.toLp_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hshift
  apply le_of_mul_le_mul_left (a := Real.exp (-theta)) _ (Real.exp_pos _)
  calc
    Real.exp (-theta) * _ ≤ C * (Real.exp (-theta) *
      polyDefectNat J (Pi.single 0 1) Real.exp d) := hshift
    _ = Real.exp (-theta) * (C * polyDefectNat J (Pi.single 0 1) Real.exp d) := by ring

end NLAlib
