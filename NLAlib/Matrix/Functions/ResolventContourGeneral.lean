/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecificLimits.Normed
public import NLAlib.Matrix.Functions.ResolventContour

/-!
# Resolvent contours without diagonalisation

`NLAlib.Matrix.Functions.ResolventContour` proves the contour identities for a matrix given by a
diagonalisation. Here the resolvent and polynomial identities hold for every complex square
matrix of positive size on every positively oriented circle enclosing its spectrum.
This gives a polynomial estimate without an eigenvector matrix.

The argument has three parts.

* **The resolvent is differentiable off the spectrum.** The matrix inverse is `Ring.inverse`
  (`Matrix.nonsing_inv_eq_ringInverse`), and in the `Matrix.Norms.L2Operator` norm the square
  matrices are a `NormedRing` with summable geometric series, so `hasFDerivAt_ringInverse` applies
  at the unit $z\mathbf{I}-\mathbf{A}$.
* **The circle integral is independent of the radius.** Cauchy–Goursat on the annulus between two
  circles enclosing the spectrum, where the resolvent is differentiable
  (`Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable`).
* **The normalised integral is the identity.** As the radius $R$ tends to infinity, the
  resolvent differs from $(z-c)^{-1}\mathbf{I}$ by $O(R^{-2})$ uniformly on the circle.
  The normalised integral therefore differs from $\mathbf{I}$ by $O(R^{-1})$. Independence
  of the radius gives equality even for defective matrices.

## Main results

* `NLAlib.differentiableAt_matrixResolvent`: the resolvent is differentiable off the spectrum.
* `NLAlib.norm_inverse_one_sub_le` bounds the inverse of a perturbation of the identity.
* `NLAlib.specNorm_matrixResolvent_le_inv_sub`: the same bound on a circle outside the spectrum.
* `NLAlib.circleIntegral_matrixResolvent_eq_of_le`: the circle integral is independent of the
  radius.
* `NLAlib.IsResolventEnclosingCircle.two_pi_i_inv_smul_circleIntegral_matrixResolvent_eq_one`:
  the normalised integral of the resolvent is the identity.
-/

@[expose] public section

open MeasureTheory Metric Real Set Polynomial
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The inverse in the normed-ring structure -/

/-- The resolvent is complex differentiable off the spectrum by composing inversion at a
unit with the affine map $z \mapsto z\mathbf{I}-\mathbf{A}$. -/
theorem differentiableAt_matrixResolvent (A : Matrix n n ℂ) {z : ℂ} (hz : z ∉ spectrum ℂ A) :
    DifferentiableAt ℂ (fun w : ℂ => matrixResolvent A w) z := by
  have hshift : DifferentiableAt ℂ (fun w : ℂ => w • (1 : Matrix n n ℂ) - A) z :=
    (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w • (1 : Matrix n n ℂ)) z).sub_const A
  have hunit : IsUnit (z • (1 : Matrix n n ℂ) - A) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp hz
  simpa only [matrixResolvent, Matrix.nonsing_inv_eq_ringInverse] using hshift.inverse hunit

/-- The resolvent is complex differentiable on any set that avoids the spectrum. -/
theorem differentiableOn_matrixResolvent (A : Matrix n n ℂ) (s : Set ℂ)
    (hs : ∀ z ∈ s, z ∉ spectrum ℂ A) :
    DifferentiableOn ℂ (fun w : ℂ => matrixResolvent A w) s :=
  fun z hz => (differentiableAt_matrixResolvent A (hs z hz)).differentiableWithinAt

/-- The resolvent is continuous on any set that avoids the spectrum. -/
theorem continuousOn_matrixResolvent (A : Matrix n n ℂ) (s : Set ℂ)
    (hs : ∀ z ∈ s, z ∉ spectrum ℂ A) :
    ContinuousOn (fun w : ℂ => matrixResolvent A w) s :=
  (differentiableOn_matrixResolvent A s hs).continuousOn

omit [Fintype n] in
/-- Shifting both $z$ and $\mathbf{A}$ by the same scalar preserves the resolvent. -/
theorem smul_one_sub_eq_smul_one_sub (A : Matrix n n ℂ) (c z : ℂ) :
    z • (1 : Matrix n n ℂ) - A = (z - c) • 1 - (A - c • 1) := by
  rw [sub_smul, sub_sub_sub_cancel_right]

variable [Nonempty n]

/-! ### The Neumann bound -/

/-- For nonempty $n$ and $\|\mathbf{X}\|_2 < 1$, the Neumann series gives
$\|(\mathbf{I}-\mathbf{X})^{-1}\|_2 \le (1-\|\mathbf{X}\|_2)^{-1}$. -/
theorem norm_inverse_one_sub_le {x : Matrix n n ℂ} (hx : ‖x‖ < 1) :
    ‖(1 - x)⁻¹‖ ≤ (1 - ‖x‖)⁻¹ := by
  have hsum : (∑' i : ℕ, x ^ i) = (1 - x)⁻¹ := by
    rw [geom_series_eq_inverse x hx, Matrix.nonsing_inv_eq_ringInverse]
  calc ‖(1 - x)⁻¹‖ = ‖∑' i : ℕ, x ^ i‖ := by rw [hsum]
    _ ≤ ‖(1 : Matrix n n ℂ)‖ - 1 + (1 - ‖x‖)⁻¹ := tsum_geometric_le_of_norm_lt_one x hx
    _ = (1 - ‖x‖)⁻¹ := by rw [norm_one, sub_self, zero_add]

omit [Nonempty n] in
/-- For $\lvert z-c\rvert>\|\mathbf{A}-c\mathbf{I}\|_2$, factor out the scalar shift to get
$$(z\mathbf{I}-\mathbf{A})^{-1}
= (z-c)^{-1}(\mathbf{I}-(z-c)^{-1}(\mathbf{A}-c\mathbf{I}))^{-1}.$$ -/
theorem matrixResolvent_eq_smul_inv_one_sub (A : Matrix n n ℂ) {c z : ℂ}
    (hB : ‖A - c • 1‖ < ‖z - c‖) :
    matrixResolvent A z = (z - c)⁻¹ • (1 - (z - c)⁻¹ • (A - c • 1))⁻¹ := by
  have hzc : z - c ≠ 0 := by
    intro h; rw [h, norm_zero] at hB; exact absurd hB (not_lt.mpr (norm_nonneg _))
  have hX : ‖(z - c)⁻¹ • (A - c • 1)‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_one₀ (norm_pos_iff.mpr hzc)).mpr hB
  have hMu : IsUnit (1 - (z - c)⁻¹ • (A - c • 1) : Matrix n n ℂ) :=
    ⟨Units.oneSub _ hX, rfl⟩
  set M : Matrix n n ℂ := 1 - (z - c)⁻¹ • (A - c • 1) with hM
  have hMfac : z • (1 : Matrix n n ℂ) - A = (z - c) • M := by
    rw [hM, smul_one_sub_eq_smul_one_sub A c z, smul_sub, smul_smul, mul_inv_cancel₀ hzc,
      one_smul]
  have hfact : matrixResolvent A z = ((z - c) • M)⁻¹ := by rw [matrixResolvent, hMfac]
  rw [hfact]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hzc, one_smul]
  exact Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hMu)

/-- For nonempty $n$ and $\lvert z-c\rvert=R>\|\mathbf{A}-c\mathbf{I}\|_2$, Neumann summation bounds
the resolvent norm by $(R-\|\mathbf{A}-c\mathbf{I}\|_2)^{-1}$. -/
theorem specNorm_matrixResolvent_le_inv_sub (A : Matrix n n ℂ) {c : ℂ} {R : ℝ}
    (hR : ‖A - c • 1‖ < R) {z : ℂ} (hz : z ∈ sphere c R) :
    specNorm (matrixResolvent A z) ≤ (R - ‖A - c • 1‖)⁻¹ := by
  have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg _) hR
  have hdist : ‖z - c‖ = R := by simpa only [mem_sphere, Complex.dist_eq] using hz
  have hzc : z - c ≠ 0 := by
    intro h; rw [h, norm_zero] at hdist; linarith
  have hBz : ‖A - c • 1‖ < ‖z - c‖ := by rw [hdist]; exact hR
  have hX : ‖(z - c)⁻¹ • (A - c • 1)‖ < 1 := by
    rw [norm_smul, norm_inv, hdist]
    exact (inv_mul_lt_one₀ hRpos).mpr hR
  have hM : ‖(1 - (z - c)⁻¹ • (A - c • 1) : Matrix n n ℂ)⁻¹‖ ≤ (1 - R⁻¹ * ‖A - c • 1‖)⁻¹ := by
    refine (norm_inverse_one_sub_le hX).trans_eq ?_
    rw [norm_smul, norm_inv, hdist]
  rw [specNorm_eq_norm, matrixResolvent_eq_smul_inv_one_sub A hBz, norm_smul, norm_inv, hdist]
  calc R⁻¹ * ‖(1 - (z - c)⁻¹ • (A - c • 1) : Matrix n n ℂ)⁻¹‖
      ≤ R⁻¹ * (1 - R⁻¹ * ‖A - c • 1‖)⁻¹ := by gcongr
    _ = (R - ‖A - c • 1‖)⁻¹ := by
        have hB0 : 0 ≤ ‖A - c • 1‖ := norm_nonneg _
        field_simp

/-! ### Independence of the radius -/

omit [Nonempty n] in
/-- Concentric circles enclosing the spectrum give equal resolvent integrals by
Cauchy–Goursat on the intervening annulus. -/
theorem circleIntegral_matrixResolvent_eq_of_le (A : Matrix n n ℂ) {c : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hspec : ∀ z ∈ spectrum ℂ A, z ∈ ball c r) :
    (∮ z in C(c, R), matrixResolvent A z) = ∮ z in C(c, r), matrixResolvent A z := by
  have hoff : ∀ z ∈ closedBall c R \ ball c r, z ∉ spectrum ℂ A := fun z hz hzspec =>
    hz.2 (hspec z hzspec)
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (f := fun z => matrixResolvent A z) hr hrR countable_empty ?_ ?_
  · exact continuousOn_matrixResolvent A _ hoff
  · intro z hz
    exact differentiableAt_matrixResolvent A
      (hoff z ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩)

omit [Nonempty n] in
/-- The shifted resolvent identity for $\mathbf{R}=(z\mathbf{I}-\mathbf{A})^{-1}$ is
$(z-c)\mathbf{R}=\mathbf{I}+(\mathbf{A}-c\mathbf{I})\mathbf{R}$. -/
theorem smul_sub_mul_matrixResolvent (A : Matrix n n ℂ) {c z : ℂ} (hz : z ∉ spectrum ℂ A) :
    (z - c) • matrixResolvent A z = 1 + (A - c • 1) * matrixResolvent A z := by
  have hunit : IsUnit (z • (1 : Matrix n n ℂ) - A) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp hz
  have hdet : IsUnit ((z • (1 : Matrix n n ℂ) - A).det) :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have h1 : (z • (1 : Matrix n n ℂ) - A) * matrixResolvent A z = 1 := by
    rw [matrixResolvent, Matrix.mul_nonsing_inv (A := z • (1 : Matrix n n ℂ) - A) hdet]
  have hsum : (z • (1 : Matrix n n ℂ) - A) + (A - c • 1) = (z - c) • 1 := by
    rw [sub_smul]; abel
  calc (z - c) • matrixResolvent A z
      = ((z - c) • (1 : Matrix n n ℂ)) * matrixResolvent A z := by
        rw [Matrix.smul_mul, Matrix.one_mul]
    _ = ((z • (1 : Matrix n n ℂ) - A) + (A - c • 1)) * matrixResolvent A z := by rw [hsum]
    _ = 1 + (A - c • 1) * matrixResolvent A z := by rw [add_mul, h1]

omit [Nonempty n] in
/-- For $z \ne c$ off the spectrum, the resolvent $\mathbf{R}$ satisfies
$\mathbf{R}-(z-c)^{-1}\mathbf{I}=(z-c)^{-1}(\mathbf{A}-c\mathbf{I})\mathbf{R}$. -/
theorem matrixResolvent_sub_inv_smul_one (A : Matrix n n ℂ) {c z : ℂ} (hz : z ∉ spectrum ℂ A)
    (hzc : z ≠ c) :
    matrixResolvent A z - (z - c)⁻¹ • (1 : Matrix n n ℂ)
      = (z - c)⁻¹ • ((A - c • 1) * matrixResolvent A z) := by
  have hzc0 : z - c ≠ 0 := sub_ne_zero.mpr hzc
  have h := smul_sub_mul_matrixResolvent (c := c) A hz
  calc matrixResolvent A z - (z - c)⁻¹ • (1 : Matrix n n ℂ)
      = (z - c)⁻¹ • ((z - c) • matrixResolvent A z) - (z - c)⁻¹ • (1 : Matrix n n ℂ) := by
        rw [smul_smul, inv_mul_cancel₀ hzc0, one_smul]
    _ = (z - c)⁻¹ • ((z - c) • matrixResolvent A z - 1) := by rw [smul_sub]
    _ = (z - c)⁻¹ • ((1 + (A - c • 1) * matrixResolvent A z) - 1) := by rw [h]
    _ = (z - c)⁻¹ • ((A - c • 1) * matrixResolvent A z) := by rw [add_sub_cancel_left]

omit [Nonempty n] in
/-- The circle $\lvert z-c\rvert=R$ avoids the spectrum if $R>\|\mathbf{A}-c\mathbf{I}\|_2$. -/
theorem notMem_spectrum_of_lt_norm (A : Matrix n n ℂ) {c : ℂ} {R : ℝ}
    (hR : ‖A - c • 1‖ < R) {z : ℂ} (hz : z ∈ sphere c R) : z ∉ spectrum ℂ A := by
  have hdist : ‖z - c‖ = R := by simpa only [mem_sphere, Complex.dist_eq] using hz
  have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg _) hR
  have hzc : z - c ≠ 0 := by
    intro h; rw [h, norm_zero] at hdist; linarith
  have hBz : ‖A - c • 1‖ < ‖z - c‖ := by rw [hdist]; exact hR
  have hX : ‖(z - c)⁻¹ • (A - c • 1)‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_one₀ (norm_pos_iff.mpr hzc)).mpr hBz
  have hMu : IsUnit (1 - (z - c)⁻¹ • (A - c • 1) : Matrix n n ℂ) :=
    ⟨Units.oneSub _ hX, rfl⟩
  have hMfac : z • (1 : Matrix n n ℂ) - A = (z - c) • (1 - (z - c)⁻¹ • (A - c • 1)) := by
    rw [smul_one_sub_eq_smul_one_sub A c z, smul_sub, smul_smul, mul_inv_cancel₀ hzc, one_smul]
  have hsc : IsUnit ((algebraMap ℂ (Matrix n n ℂ)) (z - c)) :=
    (isUnit_iff_ne_zero.mpr hzc).map (algebraMap ℂ (Matrix n n ℂ))
  have hunit : IsUnit (z • (1 : Matrix n n ℂ) - A) := by
    rw [hMfac, Algebra.smul_def]
    exact IsUnit.mul hsc hMu
  intro hzspec
  exact (spectrum.notMem_iff).mpr (by
    simpa only [Algebra.algebraMap_eq_smul_one] using hunit) hzspec

/-- For nonempty $n$ and $R>d=\|\mathbf{A}-c\mathbf{I}\|_2$, the normalised resolvent
integral over $\lvert z-c\rvert=R$ differs from $\mathbf{I}$ by at most $d/(R-d)$ in norm. -/
theorem norm_two_pi_i_inv_smul_circleIntegral_matrixResolvent_sub_one_le (A : Matrix n n ℂ)
    {c : ℂ} {R : ℝ} (hR : ‖A - c • 1‖ < R) :
    ‖((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), matrixResolvent A z) - 1‖
      ≤ ‖A - c • 1‖ * (R - ‖A - c • 1‖)⁻¹ := by
  have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg _) hR
  have hoff : ∀ z ∈ sphere c R, z ∉ spectrum ℂ A := fun z hz =>
    notMem_spectrum_of_lt_norm A hR hz
  have hne : ∀ z ∈ sphere c R, z - c ≠ 0 := by
    intro z hz h
    have hd : ‖z - c‖ = R := by simpa only [mem_sphere, Complex.dist_eq] using hz
    rw [h, norm_zero] at hd; linarith
  have hi1 : CircleIntegrable (fun z => matrixResolvent A z) c R :=
    (continuousOn_matrixResolvent A _ hoff).circleIntegrable hRpos.le
  have hi2 : CircleIntegrable (fun z : ℂ => (z - c)⁻¹ • (1 : Matrix n n ℂ)) c R :=
    (((continuousOn_id.sub continuousOn_const).inv₀ hne).smul continuousOn_const).circleIntegrable
      hRpos.le
  have hsplit : (∮ z in C(c, R), matrixResolvent A z)
      = (∮ z in C(c, R), (z - c)⁻¹ • (1 : Matrix n n ℂ))
        + ∮ z in C(c, R), (matrixResolvent A z - (z - c)⁻¹ • (1 : Matrix n n ℂ)) := by
    rw [← circleIntegral.integral_add
      (f := fun z => (z - c)⁻¹ • (1 : Matrix n n ℂ))
      (g := fun z => matrixResolvent A z - (z - c)⁻¹ • (1 : Matrix n n ℂ)) hi2 (hi1.sub hi2)]
    exact circleIntegral.integral_congr hRpos.le (fun z _ => (add_sub_cancel _ _).symm)
  have hscalar : (∮ z in C(c, R), (z - c)⁻¹ • (1 : Matrix n n ℂ))
      = (2 * π * Complex.I) • (1 : Matrix n n ℂ) := by
    rw [circleIntegral.integral_smul_const,
      circleIntegral.integral_sub_inv_of_mem_ball (by simpa [mem_ball, dist_self] using hRpos)]
  -- the pointwise bound on the remainder
  have hpoint : ∀ z ∈ sphere c R,
      ‖matrixResolvent A z - (z - c)⁻¹ • (1 : Matrix n n ℂ)‖
        ≤ ‖A - c • 1‖ * (R - ‖A - c • 1‖)⁻¹ * R⁻¹ := by
    intro z hz
    have hd : ‖z - c‖ = R := by simpa only [mem_sphere, Complex.dist_eq] using hz
    rw [matrixResolvent_sub_inv_smul_one A (hoff z hz)
      (fun h => hne z hz (by rw [h, sub_self])), norm_smul, norm_inv, hd]
    refine (mul_le_mul_of_nonneg_left (norm_mul_le (A - c • 1) (matrixResolvent A z))
      (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (specNorm_matrixResolvent_le_inv_sub A hR hz) (norm_nonneg _)) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have hrem : ‖∮ z in C(c, R), (matrixResolvent A z - (z - c)⁻¹ • (1 : Matrix n n ℂ))‖
      ≤ 2 * π * ‖A - c • 1‖ * (R - ‖A - c • 1‖)⁻¹ := by
    refine (circleIntegral.norm_integral_le_of_norm_le_const hRpos.le (C :=
      ‖A - c • 1‖ * (R - ‖A - c • 1‖)⁻¹ * R⁻¹) hpoint).trans_eq ?_
    have hR0 : R ≠ 0 := hRpos.ne'
    field_simp
  -- combine
  have hmain : ((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), matrixResolvent A z) - 1
      = (2 * π * Complex.I : ℂ)⁻¹ •
        (∮ z in C(c, R), (matrixResolvent A z - (z - c)⁻¹ • (1 : Matrix n n ℂ))) := by
    rw [hsplit, hscalar]
    simp only [smul_add, smul_smul]
    rw [inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]
    abel
  have hnorm : ‖(2 * π * Complex.I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hmain, norm_smul, hnorm]
  refine (mul_le_mul_of_nonneg_left hrem (by positivity)).trans ?_
  refine le_of_eq ?_
  field_simp

/-- **The normalised resolvent integral is the identity.** For a complex square matrix on a
nonempty index set and a positively oriented circle whose open disk contains the spectrum, the
normalised circle integral of the resolvent is the identity matrix. The integral is
independent of the radius (`NLAlib.circleIntegral_matrixResolvent_eq_of_le`) and tends to the
identity along large radii
(`NLAlib.norm_two_pi_i_inv_smul_circleIntegral_matrixResolvent_sub_one_le`).
See [Higham2008, Definition 1.11 and Theorem 1.12] for the Cauchy integral formula.
Result: resolvent-contour-identity -/
theorem IsResolventEnclosingCircle.two_pi_i_inv_smul_circleIntegral_matrixResolvent_eq_one
    {A : Matrix n n ℂ} {c : ℂ} {r : ℝ} (h : IsResolventEnclosingCircle A c r) :
    (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), matrixResolvent A z = 1 := by
  obtain ⟨hr, hspec⟩ := h
  set B : Matrix n n ℂ := A - c • 1 with hB
  -- the normalised integrals at two radii beyond `‖B‖` agree
  have hindep : ∀ R R' : ℝ, max r ‖B‖ < R → max r ‖B‖ < R' →
      (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), matrixResolvent A z
        = (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R'), matrixResolvent A z := by
    intro R R' hR hR'
    have hRr : r ≤ R := le_of_lt (lt_of_le_of_lt (le_max_left r ‖B‖) hR)
    have hR'r : r ≤ R' := le_of_lt (lt_of_le_of_lt (le_max_left r ‖B‖) hR')
    rw [circleIntegral_matrixResolvent_eq_of_le A hr hRr hspec,
      circleIntegral_matrixResolvent_eq_of_le A hr hR'r hspec]
  -- a radius beyond `max r ‖B‖`
  obtain ⟨R₀, hR₀⟩ : ∃ R : ℝ, max r ‖B‖ < R := ⟨max r ‖B‖ + 1, by linarith⟩
  -- the estimate at such a radius
  have hbound : ∀ R : ℝ, max r ‖B‖ < R →
      ‖((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), matrixResolvent A z) - 1‖
        ≤ ‖B‖ * (R - ‖B‖)⁻¹ := by
    intro R hR
    have hRB : ‖B‖ < R := lt_of_le_of_lt (le_max_right r ‖B‖) hR
    have hBR : ‖A - c • 1‖ < R := by rwa [hB] at hRB
    exact norm_two_pi_i_inv_smul_circleIntegral_matrixResolvent_sub_one_le A hBR
  -- radii beyond `max r ‖B‖` make the bound as small as one likes
  have hsmall_exists : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, max r ‖B‖ < R ∧ ‖B‖ * (R - ‖B‖)⁻¹ < ε := by
    intro ε hε
    by_cases hB0 : ‖B‖ = 0
    · exact ⟨max r ‖B‖ + 1, by linarith, by rw [hB0, zero_mul]; exact hε⟩
    · have hBpos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB0)
      refine ⟨max r ‖B‖ + ‖B‖ / ε + 1, by
        have h1 : 0 ≤ ‖B‖ / ε := div_nonneg (norm_nonneg B) hε.le
        linarith, ?_⟩
      have hden : ‖B‖ / ε < max r ‖B‖ + ‖B‖ / ε + 1 - ‖B‖ := by
        have hle : ‖B‖ ≤ max r ‖B‖ := le_max_right r ‖B‖
        linarith
      have hpos : 0 < max r ‖B‖ + ‖B‖ / ε + 1 - ‖B‖ := lt_trans (by positivity) hden
      rw [← div_eq_mul_inv, div_lt_iff₀ hpos]
      have hcancel : ‖B‖ / ε * ε = ‖B‖ := div_mul_cancel₀ ‖B‖ hε.ne'
      nlinarith
  -- so the normalised integral at `R₀` is the identity
  have hD0 : ((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R₀), matrixResolvent A z) - 1 = 0 := by
    by_contra hne0
    have hpos : 0 < ‖((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R₀), matrixResolvent A z) - 1‖ :=
      norm_pos_iff.mpr hne0
    obtain ⟨R, hR, hlt⟩ := hsmall_exists _ hpos
    have hDR : (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), matrixResolvent A z
        = (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R₀), matrixResolvent A z :=
      hindep R R₀ hR hR₀
    have hle : ‖((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R₀), matrixResolvent A z) - 1‖
        ≤ ‖B‖ * (R - ‖B‖)⁻¹ := by
      rw [← hDR]
      exact hbound R hR
    linarith
  -- transfer back to the given radius by independence of the radius
  have hR₀r : r ≤ R₀ := le_of_lt (lt_of_le_of_lt (le_max_left r ‖B‖) hR₀)
  have hfin : (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R₀), matrixResolvent A z
      = (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), matrixResolvent A z := by
    rw [circleIntegral_matrixResolvent_eq_of_le A hr hR₀r hspec]
  rw [← hfin]
  exact sub_eq_zero.mp hD0

/-! ### Polynomials through the contour -/

omit [Nonempty n] in
/-- A point of the sphere is outside the open disk, so it is not in the spectrum. -/
theorem notMem_spectrum_of_mem_sphere {A : Matrix n n ℂ} {c : ℂ} {r : ℝ}
    (hspec : ∀ w ∈ spectrum ℂ A, w ∈ ball c r) {z : ℂ} (hz : z ∈ sphere c r) :
    z ∉ spectrum ℂ A := by
  intro hzs
  have h1 : z ∈ ball c r := hspec z hzs
  rw [mem_ball] at h1
  rw [mem_sphere] at hz
  linarith

omit [Nonempty n] in
/-- A constant matrix passes through a circle integral on the left. -/
theorem circleIntegral_mul_left (M : Matrix n n ℂ) {F : ℂ → Matrix n n ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hF : ContinuousOn F (sphere c r)) :
    (∮ z in C(c, r), M * F z) = M * ∮ z in C(c, r), F z := by
  have hcont : ContinuousOn (fun z => M * F z) (sphere c r) := continuousOn_const.mul hF
  apply Matrix.ext
  intro i j
  rw [circleIntegral_apply hr hcont i j]
  simp only [Matrix.mul_apply, circleIntegral_apply hr hF]
  rw [circleIntegral.integral_fun_sum (s := Finset.univ) (f := fun k z => M i k * F z k j)
    (fun k _ => ContinuousOn.circleIntegrable hr (continuousOn_const.mul
      ((entryCLM k j).continuous.comp_continuousOn hF)))]
  exact Finset.sum_congr rfl fun k _ =>
    circleIntegral.integral_const_mul (M i k) (fun z => F z k j) c r

omit [Nonempty n] in
/-- The circle integral of $z^k\mathbf{I}$ vanishes. -/
theorem circleIntegral_pow_smul_one (k : ℕ) (c : ℂ) (r : ℝ) :
    (∮ z in C(c, r), z ^ k • (1 : Matrix n n ℂ)) = 0 := by
  rw [circleIntegral.integral_smul_const]
  have hzero : (∮ z in C(c, r), z ^ k) = 0 := by
    simpa only [sub_zero, zpow_natCast] using
      circleIntegral.integral_sub_zpow_of_ne (n := (k : ℤ)) (by omega) c 0 r
  rw [hzero, zero_smul]

omit [Nonempty n] in
/-- Off the spectrum, the resolvent $\mathbf{R}=(z\mathbf{I}-\mathbf{A})^{-1}$ satisfies
$z\mathbf{R}=\mathbf{I}+\mathbf{A}\mathbf{R}$. -/
theorem smul_mul_matrixResolvent (A : Matrix n n ℂ) {z : ℂ} (hz : z ∉ spectrum ℂ A) :
    z • matrixResolvent A z = 1 + A * matrixResolvent A z := by
  have hunit : IsUnit (z • (1 : Matrix n n ℂ) - A) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp hz
  have hdet : IsUnit ((z • (1 : Matrix n n ℂ) - A).det) :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have h1 : (z • (1 : Matrix n n ℂ) - A) * matrixResolvent A z = 1 := by
    rw [matrixResolvent, Matrix.mul_nonsing_inv (A := z • (1 : Matrix n n ℂ) - A) hdet]
  calc z • matrixResolvent A z
      = (z • (1 : Matrix n n ℂ)) * matrixResolvent A z := by
        rw [Matrix.smul_mul, Matrix.one_mul]
    _ = ((z • (1 : Matrix n n ℂ) - A) + A) * matrixResolvent A z := by rw [sub_add_cancel]
    _ = 1 + A * matrixResolvent A z := by rw [add_mul, h1]

omit [Nonempty n] in
/-- On a circle enclosing the spectrum, the resolvent $\mathbf{R}(z)$ satisfies
$\oint z^k\mathbf{R}(z)\,dz=\mathbf{A}^k\oint\mathbf{R}(z)\,dz$ by induction using
$z\mathbf{R}(z)=\mathbf{I}+\mathbf{A}\mathbf{R}(z)$ and $\oint z^j\,dz=0$ for $j\ge 0$. -/
theorem circleIntegral_pow_smul_matrixResolvent (A : Matrix n n ℂ) {c : ℂ} {r : ℝ}
    (hspec : ∀ w ∈ spectrum ℂ A, w ∈ ball c r) (hr : 0 ≤ r) (k : ℕ) :
    (∮ z in C(c, r), z ^ k • matrixResolvent A z)
      = A ^ k * ∮ z in C(c, r), matrixResolvent A z := by
  have hoff : ∀ z ∈ sphere c r, z ∉ spectrum ℂ A := fun z hz =>
    notMem_spectrum_of_mem_sphere hspec hz
  have hcont : ContinuousOn (fun z => matrixResolvent A z) (sphere c r) :=
    continuousOn_matrixResolvent A _ hoff
  induction k with
  | zero => simp only [pow_zero, one_smul, one_mul]
  | succ k ih =>
    have hpt : ∀ z ∈ sphere c r, z ^ (k + 1) • matrixResolvent A z
        = z ^ k • (1 : Matrix n n ℂ) + A * (z ^ k • matrixResolvent A z) := by
      intro z hz
      rw [pow_succ', ← smul_smul, smul_comm z (z ^ k), smul_mul_matrixResolvent A (hoff z hz),
        smul_add, ← Matrix.mul_smul]
    have hck : ContinuousOn (fun z => z ^ k • matrixResolvent A z) (sphere c r) :=
      (continuousOn_id.pow k).smul hcont
    have hck1 : ContinuousOn (fun z => A * (z ^ k • matrixResolvent A z)) (sphere c r) :=
      continuousOn_const.mul hck
    have hc0 : CircleIntegrable (fun z => z ^ k • (1 : Matrix n n ℂ)) c r :=
      (((continuousOn_id.pow k)).smul continuousOn_const).circleIntegrable hr
    calc (∮ z in C(c, r), z ^ (k + 1) • matrixResolvent A z)
        = (∮ z in C(c, r),
            (z ^ k • (1 : Matrix n n ℂ) + A * (z ^ k • matrixResolvent A z))) := by
          exact circleIntegral.integral_congr hr hpt
      _ = (∮ z in C(c, r), z ^ k • (1 : Matrix n n ℂ))
            + ∮ z in C(c, r), A * (z ^ k • matrixResolvent A z) := by
          rw [circleIntegral.integral_add hc0 (hck1.circleIntegrable hr)]
      _ = A * ∮ z in C(c, r), z ^ k • matrixResolvent A z := by
          rw [circleIntegral_pow_smul_one, circleIntegral_mul_left A hr hck, zero_add]
      _ = A ^ (k + 1) * ∮ z in C(c, r), matrixResolvent A z := by
          rw [ih, pow_succ', ← mul_assoc]

/-- **Polynomials through the resolvent contour.** For a complex square matrix on a nonempty
index set, a positively oriented circle whose open disk contains the spectrum, and a complex
polynomial,
$$\frac{1}{2\pi i}\oint_{\lvert z - c\rvert = r} p(z)(z\mathbf{I} - \mathbf{A})^{-1}dz
= p(\mathbf{A}).$$
No diagonalisation is used: the powers reduce to the resolvent integral
(`NLAlib.circleIntegral_pow_smul_matrixResolvent`) and the resolvent integral is the identity
(`NLAlib.IsResolventEnclosingCircle.two_pi_i_inv_smul_circleIntegral_matrixResolvent_eq_one`).
See [Higham2008, Definition 1.11 and Theorem 1.12] for the Cauchy integral formula.
Result: resolvent-contour-polynomial-spectrum -/
theorem IsResolventEnclosingCircle.two_pi_i_inv_smul_circleIntegral_matrixResolvent_aeval
    {A : Matrix n n ℂ} {c : ℂ} {r : ℝ} (h : IsResolventEnclosingCircle A c r) (p : ℂ[X]) :
    (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), p.eval z • matrixResolvent A z
      = Polynomial.aeval A p := by
  have hH := h
  obtain ⟨hr, hspec⟩ := h
  have hoff : ∀ z ∈ sphere c r, z ∉ spectrum ℂ A := fun z hz =>
    notMem_spectrum_of_mem_sphere hspec hz
  have hcont : ContinuousOn (fun z => matrixResolvent A z) (sphere c r) :=
    continuousOn_matrixResolvent A _ hoff
  have hR : (∮ z in C(c, r), matrixResolvent A z) = (2 * π * Complex.I) • (1 : Matrix n n ℂ) := by
    rw [← two_pi_i_inv_smul_circleIntegral_matrixResolvent_eq_one hH, smul_smul,
      mul_inv_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hcp : CircleIntegrable (fun z => p.eval z • matrixResolvent A z) c r :=
      (((Polynomial.differentiable p).continuous.continuousOn).smul hcont).circleIntegrable hr.le
    have hcq : CircleIntegrable (fun z => q.eval z • matrixResolvent A z) c r :=
      (((Polynomial.differentiable q).continuous.continuousOn).smul hcont).circleIntegrable hr.le
    have hpq : (∮ z in C(c, r), (p + q).eval z • matrixResolvent A z)
        = (∮ z in C(c, r), p.eval z • matrixResolvent A z)
          + ∮ z in C(c, r), q.eval z • matrixResolvent A z := by
      rw [← circleIntegral.integral_add hcp hcq]
      exact circleIntegral.integral_congr hr.le (fun z _ => by
        rw [Polynomial.eval_add, add_smul])
    rw [hpq, smul_add, hp, hq, ← map_add]
  | monomial e a =>
    have hcongr : (∮ z in C(c, r), (Polynomial.monomial e a).eval z • matrixResolvent A z)
        = a • ∮ z in C(c, r), z ^ e • matrixResolvent A z := by
      rw [← circleIntegral.integral_smul (a : ℂ) (fun z => z ^ e • matrixResolvent A z) c r]
      exact circleIntegral.integral_congr hr.le (fun z _ => by
        rw [Polynomial.eval_monomial, mul_smul])
    rw [hcongr, circleIntegral_pow_smul_matrixResolvent A hspec hr.le e, hR, Matrix.mul_smul,
      Matrix.mul_one, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_smul,
      smul_smul, mul_right_comm (2 * π * Complex.I : ℂ)⁻¹ a (2 * π * Complex.I),
      inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul, Matrix.smul_mul, Matrix.one_mul]

end NLAlib
