/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.HouseholderCompact

/-!
# Real Householder generation with the LARFG identity convention

Real LAPACK LARFG returns the identity when the input tail is zero. Otherwise its cleared
coordinate is $\beta=-\operatorname{sign}(\alpha)\|\mathbf{x}\|$, with positive sign at
$\alpha=0$. The definitions here implement that exact matrix and cleared-coordinate convention
using the existing Householder reflector. They preserve its unitary and clearing proofs.

This is an exact mathematical generator, not a stored Ops program or a proof of LAPACK's
floating-point implementation. The compact normalization uses the existing norm coefficient;
the alternate scalar formula $\tau=(\beta-\alpha)/\beta$ and safe-minimum rescaling are not
asserted here. Complex LARFG requires a different real-beta, adjoint-clearing construction.

## Main results

* `NLAlib.realHouseholder_mulVec`: exact clearing with the zero-tail identity convention.
* `NLAlib.hasOrthonormalCols_realHouseholder`: the generated matrix is orthogonal.
* `NLAlib.realHouseholder_of_tail_eq_zero`: a zero tail leaves the input unchanged.
* `NLAlib.realHouseholder_eq_compactReflector`: normalize the nonzero-tail branch.
* `NLAlib.realHouseholderBeta_of_head_eq_zero`: the zero-head sign tie is negative.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace NLAlib

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The existing real phase-based Householder vector adds the Euclidean norm at a nonnegative
pivot and subtracts it at a negative pivot. The zero pivot uses the positive phase, avoiding
cancellation in both branches. -/
theorem householderVector_real (x : m → ℝ) (p : m) :
    householderVector x p =
      x + (if x p < 0 then -‖WithLp.toLp 2 x‖ else ‖WithLp.toLp 2 x‖) • Pi.single p 1 := by
  by_cases hzero : x p = 0
  · simp [householderVector, hzero]
  by_cases hneg : x p < 0
  · simp [householderVector, hzero, hneg, Real.norm_eq_abs, abs_of_neg hneg]
  · have hpos : 0 < x p := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hzero)
    simp [householderVector, hzero, hneg, Real.norm_eq_abs, abs_of_pos hpos]

/-- The real normalization denominator has magnitude equal to the sum of the head magnitude
and the vector norm. The stable sign therefore avoids cancellation, including at a zero head. -/
theorem abs_householderVector_real_apply_self (x : m → ℝ) (p : m) :
    |householderVector x p p| = |x p| + ‖WithLp.toLp 2 x‖ := by
  rw [householderVector_real, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one]
  by_cases hneg : x p < 0
  · rw [if_pos hneg, abs_of_neg hneg,
      abs_of_nonpos (by linarith [norm_nonneg (WithLp.toLp 2 x)])]
    ring
  · rw [if_neg hneg, abs_of_nonneg (le_of_not_gt hneg),
      abs_of_nonneg (by linarith [norm_nonneg (WithLp.toLp 2 x)])]

/-- For a nonzero real input, the stable Householder vector has a nonzero pivot, so dividing
by that pivot produces a valid implicit-unit compact representation. -/
theorem householderVector_real_apply_self_ne_zero (x : m → ℝ) (p : m) (hx : x ≠ 0) :
    householderVector x p p ≠ 0 := by
  intro hv
  have hnorm := abs_householderVector_real_apply_self x p
  rw [hv, abs_zero] at hnorm
  have hn : ‖WithLp.toLp 2 x‖ = 0 := by
    linarith [abs_nonneg (x p), norm_nonneg (WithLp.toLp 2 x)]
  exact hx ((WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp hn))

/-- The real LARFG cleared-coordinate convention: retain the pivot for a zero tail;
otherwise use $\|\mathbf{x}\|$ at a negative pivot and $-\|\mathbf{x}\|$ at a nonnegative
pivot. In particular the zero-head sign tie uses the negative norm. -/
noncomputable def realHouseholderBeta (x : m → ℝ) (p : m) : ℝ :=
  if x = x p • Pi.single p 1 then x p
  else if x p < 0 then ‖WithLp.toLp 2 x‖ else -‖WithLp.toLp 2 x‖

/-- The real LARFG exact-matrix convention: identity when all coordinates except the pivot
are zero, and the existing stable-sign Householder reflector otherwise. This definition
specifies neither word-level storage nor finite-range rescaling. -/
noncomputable def realHouseholder (x : m → ℝ) (p : m) : Matrix m m ℝ :=
  if x = x p • Pi.single p 1 then 1 else householder (householderVector x p)

/-- A real vector with zero tail produces the identity, including a negative or zero pivot. -/
theorem realHouseholder_of_tail_eq_zero (x : m → ℝ) (p : m)
    (htail : ∀ i, i ≠ p → x i = 0) : realHouseholder x p = 1 := by
  have hx : x = x p • Pi.single p 1 := by
    ext i
    by_cases hi : i = p
    · subst i
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · simp only [htail i hi, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_eq_mul, mul_zero]
  rw [realHouseholder, if_pos hx]

/-- The generated real reflector clears the tail and produces the LARFG beta convention.
For a zero tail it leaves the pivot unchanged; otherwise a zero pivot chooses negative beta. -/
theorem realHouseholder_mulVec (x : m → ℝ) (p : m) :
    realHouseholder x p *ᵥ x = realHouseholderBeta x p • Pi.single p 1 := by
  by_cases htail : x = x p • Pi.single p 1
  · rw [realHouseholder, realHouseholderBeta, if_pos htail, if_pos htail,
      Matrix.one_mulVec]
    exact htail
  · rw [realHouseholder, realHouseholderBeta, if_neg htail, if_neg htail,
      householder_mulVec_householderVector, householderVector_real]
    split_ifs <;> module

/-- Every real reflector generated with the LARFG zero-tail convention has orthonormal columns,
including the identity branch and the all-zero input. -/
theorem hasOrthonormalCols_realHouseholder (x : m → ℝ) (p : m) :
    HasOrthonormalCols (realHouseholder x p) := by
  unfold realHouseholder
  split_ifs
  · rw [HasOrthonormalCols, Matrix.conjTranspose_one, Matrix.one_mul]
  · exact hasOrthonormalCols_householder _

/-- For a nonzero tail, the real LARFG-convention matrix is exactly the compact normalized
representation of the stable Householder vector. Its coefficient here is the real norm
formula; equivalence to the alternate LAPACK scalar formula is not asserted. -/
theorem realHouseholder_eq_compactReflector (x : m → ℝ) (p : m)
    (htail : x ≠ x p • Pi.single p 1) :
    realHouseholder x p =
      compactReflector p ((householderVector x p p)⁻¹ • householderVector x p)
        (2 / ‖WithLp.toLp 2 (compactReflectorVector p
          ((householderVector x p p)⁻¹ • householderVector x p))‖ ^ 2) := by
  have hx : x ≠ 0 := by
    intro hz
    apply htail
    simp only [hz, Pi.zero_apply, zero_smul]
  rw [realHouseholder, if_neg htail]
  exact (compactReflector_normalize_eq_householder p
    (householderVector_real_apply_self_ne_zero x p hx)).symm

/-- A zero tail retains the original pivot as the cleared coordinate, rather than forcing a
nonnegative diagonal or flipping a negative pivot. -/
theorem realHouseholderBeta_of_tail_eq_zero (x : m → ℝ) (p : m)
    (htail : ∀ i, i ≠ p → x i = 0) : realHouseholderBeta x p = x p := by
  have hx := realHouseholder_mulVec x p
  rw [realHouseholder_of_tail_eq_zero x p htail, Matrix.one_mulVec] at hx
  have hp := congrFun hx p
  simpa only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] using hp.symm

/-- When the head is zero and the tail is nonzero, the LARFG sign tie produces the negative
Euclidean norm. This differs from the nonnegative-beta LARFGP convention. -/
theorem realHouseholderBeta_of_head_eq_zero (x : m → ℝ) (p : m)
    (hhead : x p = 0) (hx : x ≠ 0) :
    realHouseholderBeta x p = -‖WithLp.toLp 2 x‖ := by
  have htail : x ≠ x p • Pi.single p 1 := by
    simpa only [hhead, zero_smul] using hx
  rw [realHouseholderBeta, if_neg htail, hhead, if_neg (lt_irrefl 0)]

end NLAlib
