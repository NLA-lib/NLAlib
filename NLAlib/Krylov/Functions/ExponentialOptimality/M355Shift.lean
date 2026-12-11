/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.RealJacobiMaxFree
public import NLAlib.Krylov.Functions.ExponentialOptimality.ShiftReduction

/-!
# Shift identities for Jacobi comparison bounds

Transfer exponential curves and errors under scalar shifts.

## Main results

* `m355_cfc_exp_sub_smul_one`
* `m355_dgkExpCurve_one_sub_smul_one`
-/

set_option maxHeartbeats 400000

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder NNReal BigOperators

@[expose] public section

namespace NLAlib

open NLAlib

/-- Positive exponential functional calculus under a real scalar shift. -/
theorem m355_cfc_exp_sub_smul_one {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsHermitian) (theta : ℝ) :
    cfc Real.exp (J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Real.exp (-theta) • cfc Real.exp J := by
  rw [show J - theta • (1 : Matrix (Fin n) (Fin n) ℝ) =
    (1 : ℝ) • J + (-theta) • (1 : Matrix (Fin n) (Fin n) ℝ) by module]
  rw [hJ.cfc_affine]
  have hfun : (fun x : ℝ => Real.exp (1 * x + -theta)) =
      (fun x => Real.exp (-theta) * Real.exp x) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, cfc_const_mul _ _ J (J.finite_real_spectrum.continuousOn _)]

/-- The unit positive-exponential curve scales by `exp (-theta)` under a common
scalar shift. -/
theorem m355_dgkExpCurve_one_sub_smul_one {n : ℕ} [NeZero n]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsHermitian) (theta : ℝ) :
    dgkExpCurve (J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 1 =
      Real.exp (-theta) • dgkExpCurve J 0 1 := by
  have hB : (J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    hJ.sub (isHermitian_real_smul_one theta)
  rw [dgkExpCurve_one_eq_cfc hB, dgkExpCurve_one_eq_cfc hJ,
    m355_cfc_exp_sub_smul_one hJ, Matrix.smul_mulVec]

/-- The tail norm in the M3.5.5 interface scales exactly under a common shift. -/
theorem m355_dgk_tail_norm_sub_smul_one {k n : ℕ} [NeZero n] (hkn : k < n)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsHermitian) (theta : ℝ) :
    ‖WithLp.toLp 2 (fun i : Fin (n - k) =>
      dgkExpCurve (J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 1
        (dgkTailIndex hkn i))‖ =
      Real.exp (-theta) * ‖WithLp.toLp 2 (fun i : Fin (n - k) =>
        dgkExpCurve J 0 1 (dgkTailIndex hkn i))‖ := by
  have hcurve := m355_dgkExpCurve_one_sub_smul_one hJ theta
  have htail : (fun i : Fin (n - k) =>
      dgkExpCurve (J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 1
        (dgkTailIndex hkn i)) =
      Real.exp (-theta) • (fun i : Fin (n - k) =>
        dgkExpCurve J 0 1 (dgkTailIndex hkn i)) := by
    funext i
    exact congrFun hcurve (dgkTailIndex hkn i)
  rw [htail, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- The leading principal block commutes with a scalar matrix shift. -/
theorem m355_submatrix_sub_smul_one {k n : ℕ} {e : Fin k → Fin n}
    (he : Function.Injective e) (J : Matrix (Fin n) (Fin n) ℝ) (theta : ℝ) :
    (J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix e e =
      J.submatrix e e - theta • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · have heij : e i ≠ e j := fun h => hij (he h)
    simp [hij, heij]

/-- The full-minus-leading-block residual scales under a common scalar shift. -/
theorem m355_cfc_exp_sub_extend_sub_smul_one {k n : ℕ} [NeZero k] [NeZero n]
    {e : Fin k → Fin n} (he : Function.Injective e)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsHermitian) (theta : ℝ) :
    cfc Real.exp (J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Pi.single 0 1 -
        Function.extend e
          (cfc Real.exp ((J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix e e) *ᵥ
            Pi.single 0 1) 0 =
      Real.exp (-theta) •
        (cfc Real.exp J *ᵥ Pi.single 0 1 -
          Function.extend e (cfc Real.exp (J.submatrix e e) *ᵥ Pi.single 0 1) 0) := by
  have hext : Function.extend e
      (Real.exp (-theta) • (cfc Real.exp (J.submatrix e e) *ᵥ Pi.single 0 1)) 0 =
      Real.exp (-theta) • Function.extend e
        (cfc Real.exp (J.submatrix e e) *ᵥ Pi.single 0 1) 0 := by
    simpa only [smul_zero] using
      (Function.extend_smul (Real.exp (-theta)) e
        (cfc Real.exp (J.submatrix e e) *ᵥ Pi.single 0 1) (0 : Fin n → ℝ))
  rw [m355_submatrix_sub_smul_one he, m355_cfc_exp_sub_smul_one hJ,
    m355_cfc_exp_sub_smul_one (hJ.submatrix e),
    Matrix.smul_mulVec (Real.exp (-theta)) (cfc Real.exp J) (Pi.single 0 1),
    Matrix.smul_mulVec (Real.exp (-theta)) (cfc Real.exp (J.submatrix e e))
      (Pi.single 0 1), hext, ← smul_sub]

/-- Transfer the error--tail formulation of M3.5.5 from `J - theta I` to `J`.
The coefficient need not be independent of `theta`; only the exact common scaling is
used. -/
theorem real_jacobi_m355_of_sub_smul_one {k n : ℕ} [NeZero k] [NeZero n]
    (hkn : k < n) {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsHermitian)
    (theta C : ℝ)
    (hshift : ‖WithLp.toLp 2
        (cfc Real.exp (J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Pi.single 0 1 -
          Function.extend (Fin.castLE hkn.le)
            (cfc Real.exp ((J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix
              (Fin.castLE hkn.le) (Fin.castLE hkn.le)) *ᵥ Pi.single 0 1) 0)‖ ≤
        C * ‖WithLp.toLp 2 (fun i : Fin (n - k) =>
          dgkExpCurve (J - theta • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 1
            (dgkTailIndex hkn i))‖) :
    ‖WithLp.toLp 2 (cfc Real.exp J *ᵥ Pi.single 0 1 -
        Function.extend (Fin.castLE hkn.le)
          (cfc Real.exp (J.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) *ᵥ
            Pi.single 0 1) 0)‖ ≤
      C * ‖WithLp.toLp 2 (fun i : Fin (n - k) =>
        dgkExpCurve J 0 1 (dgkTailIndex hkn i))‖ := by
  rw [m355_cfc_exp_sub_extend_sub_smul_one (Fin.castLE_injective hkn.le) hJ,
    m355_dgk_tail_norm_sub_smul_one hkn hJ, WithLp.toLp_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hshift
  apply le_of_mul_le_mul_left (a := Real.exp (-theta)) _ (Real.exp_pos _)
  calc
    Real.exp (-theta) * _ ≤ C * (Real.exp (-theta) * ‖WithLp.toLp 2
      (fun i : Fin (n - k) => dgkExpCurve J 0 1 (dgkTailIndex hkn i))‖) := hshift
    _ = Real.exp (-theta) * (C * ‖WithLp.toLp 2
      (fun i : Fin (n - k) => dgkExpCurve J 0 1 (dgkTailIndex hkn i))‖) := by ring

end NLAlib
