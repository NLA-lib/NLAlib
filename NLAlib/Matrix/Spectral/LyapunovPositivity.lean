/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.ForMathlib.LinearAlgebra.Matrix.PosDef
public import NLAlib.Matrix.Spectral.LyapunovIntegral

/-!
# Positivity of the continuous Lyapunov integral

For a Hurwitz stable $\mathbf{A}$ and a positive semidefinite forcing $\mathbf{Q}$ the Lyapunov
integral $\mathbf{X}=\int_0^\infty e^{t\mathbf{A}}\mathbf{Q}e^{t\mathbf{A}^{\mathsf{H}}}dt$ is
positive semidefinite, and positive definite for a positive definite forcing: the integrand is a
congruence of $\mathbf{Q}$, and the integral of a positive semidefinite valued function is positive
semidefinite because the trace pairing with a positive semidefinite test matrix is a nonnegative
real integral. For positive definite forcing the Lyapunov equation rules out every
nonzero null vector of the integral.

## Main results

* `Matrix.IsHermitian.lyapunovOrbit_isHermitian` and `NLAlib.lyapunovIntegral_isHermitian`.
* `NLAlib.IsHermitian.posSemidef_lyapunovIntegral` gives positive semidefiniteness.
* `NLAlib.posDef_lyapunovIntegral` gives positive definiteness for positive definite forcing.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open NormedSpace (exp)

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable local instance : NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

private noncomputable local instance : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _

/-- Conjugation is a continuous real-linear map on matrices. -/
noncomputable def conjTransposeCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toLinearMap :=
    { toFun := fun M => Mᴴ
      map_add' := fun M N => by simp only [Matrix.conjTranspose_add]
      map_smul' := fun c M => by
        simp only [Matrix.conjTranspose_smul, star_trivial, RingHom.id_apply] }
  cont := by fun_prop

/-- The real trace pairing with a fixed matrix, $M\mapsto\operatorname{Re}\operatorname{tr}
(YM)$, is a continuous real-linear functional. -/
noncomputable def traceMulReCLM (Y : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun M => RCLike.re (Matrix.trace (Y * M))
      map_add' := fun M N => by
        simp only [Matrix.mul_add, Matrix.trace_add, map_add]
      map_smul' := fun c M => by
        simp only [Matrix.mul_smul, Matrix.trace_smul, RCLike.smul_re, smul_eq_mul,
          RingHom.id_apply] }
  cont := by fun_prop

variable {A Q : Matrix n n ℂ} {M μ : ℝ}

/-- The orbit of a Hermitian forcing is Hermitian: it is a congruence
$e^{t\mathbf{A}}\mathbf{Q}e^{t\mathbf{A}^{\mathsf{H}}}$. -/
theorem _root_.Matrix.IsHermitian.lyapunovOrbit_isHermitian (hQ : Q.IsHermitian) (t : ℝ) :
    (lyapunovOrbit A Q t).IsHermitian := by
  change (exp (t • A) * Q * (exp (t • A))ᴴ)ᴴ = exp (t • A) * Q * (exp (t • A))ᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hQ.eq, Matrix.mul_assoc]

/-- The Lyapunov integral of a Hermitian forcing is Hermitian: conjugation commutes with the
integral, and it fixes the integrand pointwise.
No printed source. -/
theorem lyapunovIntegral_isHermitian (hM : 0 < M) (hμ : 0 < μ)
    (hdecay : ∀ t : ℝ, 0 ≤ t → specNorm (exp (t • A)) ≤ M * Real.exp (-(μ * t)))
    (hQ : Q.IsHermitian) : (lyapunovIntegral A Q).IsHermitian := by
  change (lyapunovIntegral A Q)ᴴ = lyapunovIntegral A Q
  have hint : IntegrableOn (lyapunovOrbit A Q) (Ioi 0) :=
    integrableOn_lyapunovOrbit hM hμ hdecay
  have h := (conjTransposeCLM).integral_comp_comm hint
  have hconj : (∫ t in Ioi (0 : ℝ), (lyapunovOrbit A Q t)ᴴ) = lyapunovIntegral A Q := by
    refine integral_congr_ae ?_
    filter_upwards with t
    exact (hQ.lyapunovOrbit_isHermitian t).eq
  simp only [conjTransposeCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk] at h
  conv_lhs => rw [(show lyapunovIntegral A Q = ∫ t in Ioi (0 : ℝ), lyapunovOrbit A Q t from rfl)]
  rw [← h, hconj]

/-- **Positivity of the Lyapunov integral.** If $M,\mu>0$ and
$\|e^{t\mathbf{A}}\|_2\le M e^{-\mu t}$ for $t\ge 0$, the continuous Lyapunov integral for
positive semidefinite forcing is positive semidefinite. Test with a positive semidefinite
$\mathbf{Y}$, where $\operatorname{tr}(\mathbf{Y}e^{t\mathbf{A}}\mathbf{Q}
e^{t\mathbf{A}^{\mathsf{H}}})\ge0$ and the trace pairing commutes with the integral.
No printed source.
Result: lyapunov-integral -/
theorem IsHermitian.posSemidef_lyapunovIntegral (hM : 0 < M) (hμ : 0 < μ)
    (hdecay : ∀ t : ℝ, 0 ≤ t → specNorm (exp (t • A)) ≤ M * Real.exp (-(μ * t)))
    {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) : (lyapunovIntegral A Q).PosSemidef := by
  have hHerm : (lyapunovIntegral A Q).IsHermitian :=
    lyapunovIntegral_isHermitian hM hμ hdecay hQ.isHermitian
  have hint : IntegrableOn (lyapunovOrbit A Q) (Ioi 0) :=
    integrableOn_lyapunovOrbit hM hμ hdecay
  refine hHerm.posSemidef_iff_trace_mul_nonneg.mpr fun Y hY => ?_
  -- the trace pairing with a positive semidefinite test matrix is a nonnegative real integral
  have hval : RCLike.re ((lyapunovIntegral A Q * Y).trace) =
      ∫ t in Ioi (0 : ℝ), RCLike.re ((lyapunovOrbit A Q t * Y).trace) := by
    have h := (traceMulReCLM Y).integral_comp_comm hint
    simp only [traceMulReCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [Matrix.trace_mul_comm (lyapunovIntegral A Q) Y]
    change RCLike.re (Matrix.trace (Y * ∫ t in Ioi (0 : ℝ), lyapunovOrbit A Q t)) =
      ∫ t in Ioi (0 : ℝ), RCLike.re (Matrix.trace (lyapunovOrbit A Q t * Y))
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
      simp only [Matrix.trace_mul_comm Y (lyapunovOrbit A Q t)])
  have hreal : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ RCLike.re ((lyapunovOrbit A Q t * Y).trace) := by
    intro t _
    exact (RCLike.nonneg_iff.mp
      ((hQ.mul_mul_conjTranspose_same (exp (t • A))).trace_mul_nonneg hY)).1
  refine RCLike.nonneg_iff.mpr ⟨?_, ?_⟩
  · rw [hval]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hreal t ht
  · have hstar : star ((lyapunovIntegral A Q * Y).trace) =
        (lyapunovIntegral A Q * Y).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hHerm.eq,
        hY.isHermitian.eq, Matrix.trace_mul_comm]
    exact Complex.conj_eq_iff_im.mp hstar

/-- **Positive definiteness of the Lyapunov integral.** If $M,\mu>0$ and
$\|e^{t\mathbf{A}}\|_2\le M e^{-\mu t}$ for $t\ge 0$, then for positive definite $\mathbf{Q}$
the matrix $\int_0^\infty e^{t\mathbf{A}}\mathbf{Q}e^{t\mathbf{A}^{\mathsf{H}}}\,dt$
is positive definite.
No printed source.
Result: lyapunov-integral -/
theorem posDef_lyapunovIntegral (hM : 0 < M) (hμ : 0 < μ)
    (hdecay : ∀ t : ℝ, 0 ≤ t → specNorm (exp (t • A)) ≤ M * Real.exp (-(μ * t)))
    (hQ : Q.PosDef) : (lyapunovIntegral A Q).PosDef := by
  have hX := IsHermitian.posSemidef_lyapunovIntegral hM hμ hdecay hQ.posSemidef
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hX.isHermitian fun v hv => ?_
  refine lt_of_le_of_ne (hX.dotProduct_mulVec_nonneg v) fun hzero => ?_
  have hvX := (hX.dotProduct_mulVec_zero_iff v).mp hzero.symm
  have hleft : star v ᵥ* lyapunovIntegral A Q = 0 := by
    rw [← hX.isHermitian.eq, ← Matrix.star_mulVec, hvX, star_zero]
  have heq := mul_add_mul_conjTranspose_lyapunovIntegral_of_specNorm_exp_smul_le
    (Q := Q) hM hμ hdecay
  have hq : star v ⬝ᵥ ((A * lyapunovIntegral A Q + lyapunovIntegral A Q * Aᴴ) *ᵥ v) = 0 := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, hvX, Matrix.mulVec_zero,
      dotProduct_zero, zero_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hleft,
      zero_dotProduct]
  rw [heq, Matrix.neg_mulVec, dotProduct_neg, neg_eq_zero] at hq
  exact (hQ.dotProduct_mulVec_pos hv).ne' hq

end NLAlib
