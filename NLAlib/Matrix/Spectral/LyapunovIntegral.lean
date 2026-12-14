/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.HurwitzStability
public import NLAlib.Matrix.Spectral.LyapunovResidual
public import NLAlib.Matrix.Spectral.SpectrumHurwitz
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The continuous Lyapunov integral

For a Hurwitz stable matrix $\mathbf{A}$ and a forcing $\mathbf{Q}$ the integral
$$\mathbf{X}=\int_0^\infty e^{t\mathbf{A}}\mathbf{Q}e^{t\mathbf{A}^{\mathsf{H}}}\,dt$$
converges, because the exponential decay estimate
`NLAlib.IsHurwitzStable.exists_specNorm_exp_smul_le_mul_exp_neg` bounds the integrand by
$M^2e^{-2\mu t}\|\mathbf{Q}\|_2$. It solves
$\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$, and together with the
uniqueness of `NLAlib.IsHurwitzStable.existsUnique_mul_add_mul_conjTranspose_eq_neg` it is the
solution of the Lyapunov equation. Positive semidefinite forcing gives a positive semidefinite
integral, and the decay constants bound the solution,
$\|\mathbf{X}\|_2\le M^2\|\mathbf{Q}\|_2/(2\mu)$.

The integrals are Bochner integrals of matrix-valued functions; the fixed matrix factors are
moved past them through the continuous linear maps `NLAlib.mulLeftCLM` and
`NLAlib.mulRightCLM`.

## Main results

* `NLAlib.lyapunovOrbit`, `NLAlib.lyapunovIntegral`: the integrand and the solution.
* `NLAlib.hasDerivAt_lyapunovOrbit`: the orbit solves the differential equation.
* `NLAlib.mul_add_mul_conjTranspose_lyapunovIntegral_of_specNorm_exp_smul_le`: the integral
  solves the equation.
* `NLAlib.IsHurwitzStable.eq_lyapunovIntegral`: it is the unique solution.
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

/-! ### Moving fixed factors past a Bochner integral -/

/-- Left multiplication by a fixed matrix is a continuous real-linear map. -/
noncomputable def mulLeftCLM (A : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toLinearMap :=
    { toFun := fun M => A * M
      map_add' := fun M N => Matrix.mul_add A M N
      map_smul' := fun c M => Matrix.mul_smul A c M }
  cont := by fun_prop

/-- Right multiplication by a fixed matrix is a continuous real-linear map. -/
noncomputable def mulRightCLM (A : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toLinearMap :=
    { toFun := fun M => M * A
      map_add' := fun M N => Matrix.add_mul M N A
      map_smul' := fun c M => Matrix.smul_mul c M A }
  cont := by fun_prop

/-! ### The orbit and its derivative -/

/-- The Lyapunov orbit $\mathbf{Q}\mapsto e^{t\mathbf{A}}\mathbf{Q}e^{t\mathbf{A}^{\mathsf{H}}}$
of a forcing matrix. -/
noncomputable def lyapunovOrbit (A Q : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  exp (t • A) * Q * (exp (t • A))ᴴ

/-- **The Lyapunov orbit solves the differential equation.** The time derivative of the orbit is
$\mathbf{A}$ times the orbit plus the orbit times $\mathbf{A}^{\mathsf{H}}$, by the product rule
for the matrix exponential. No printed source.
Result: lyapunov-integral -/
theorem hasDerivAt_lyapunovOrbit (A Q : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (lyapunovOrbit A Q)
      (A * lyapunovOrbit A Q t + lyapunovOrbit A Q t * Aᴴ) t := by
  have hsmul : ∀ s : ℝ, (exp (s • A))ᴴ = exp (s • Aᴴ) := by
    intro s
    rw [← Matrix.exp_conjTranspose]
    congr 1
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hL : HasDerivAt (fun s : ℝ => exp (s • A)) (exp (t • A) * A) t :=
    hasDerivAt_exp_smul_const A t
  have hR : HasDerivAt (fun s : ℝ => exp (s • Aᴴ)) (exp (t • Aᴴ) * Aᴴ) t :=
    hasDerivAt_exp_smul_const Aᴴ t
  have h := (hL.mul_const Q).mul hR
  have hcomm : Commute A (exp (t • A)) := ((Commute.refl A).smul_right t).exp_right
  have hd : (exp (t • A) * A) * Q * exp (t • Aᴴ) +
      (exp (t • A) * Q) * (exp (t • Aᴴ) * Aᴴ) =
        A * lyapunovOrbit A Q t + lyapunovOrbit A Q t * Aᴴ := by
    rw [← hsmul t]
    have h1 : (exp (t • A) * A) * Q * (exp (t • A))ᴴ =
        A * (exp (t • A) * Q * (exp (t • A))ᴴ) := by
      simp only [Matrix.mul_assoc]
      conv_rhs => rw [← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc]
    have h2 : (exp (t • A) * Q) * ((exp (t • A))ᴴ * Aᴴ) =
        (exp (t • A) * Q * (exp (t • A))ᴴ) * Aᴴ := by
      simp only [Matrix.mul_assoc]
    rw [h1, h2]
    rfl
  convert! h using 1
  · funext s
    simp only [Pi.mul_apply, lyapunovOrbit, ← hsmul s]
  · exact hd.symm

/-- The orbit starts at the forcing: $e^{0}\mathbf{Q}e^{0}=\mathbf{Q}$. -/
theorem lyapunovOrbit_zero (A Q : Matrix n n ℂ) : lyapunovOrbit A Q 0 = Q := by
  simp [lyapunovOrbit]

/-! ### Integrability and the decay of the orbit -/

variable {A Q : Matrix n n ℂ} {M μ : ℝ}

/-- The exponential identity behind the decay of the orbit:
$e^{-\mu t}e^{-\mu t}=e^{-2\mu t}$. -/
private theorem exp_neg_mul_sq (c : ℝ) (t : ℝ) :
    Real.exp (-(c * t)) * Real.exp (-(c * t)) = Real.exp (-(2 * c) * t) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Integrability of the comparison function $t\mapsto Ce^{-2\mu t}$ on $(0,\infty)$,
in the restricted-measure form used by the comparison test. -/
theorem integrable_const_mul_exp_neg (hμ : 0 < μ) (C : ℝ) :
    Integrable (fun t : ℝ => C * Real.exp (-(2 * μ) * t)) (volume.restrict (Ioi 0)) := by
  have h : IntegrableOn (fun t : ℝ => Real.exp ((-(2 * μ)) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  simpa only [neg_mul] using h.integrable.const_mul C

/-- The orbit is bounded by the square of the decay estimate:
$\|e^{t\mathbf{A}}\mathbf{Q}e^{t\mathbf{A}^{\mathsf{H}}}\|_2
\le M^2e^{-2\mu t}\|\mathbf{Q}\|_2$. -/
theorem norm_lyapunovOrbit_le (hM : 0 ≤ M)
    (hdecay : ∀ t : ℝ, 0 ≤ t → specNorm (exp (t • A)) ≤ M * Real.exp (-(μ * t)))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖lyapunovOrbit A Q t‖ ≤ specNorm Q * M ^ 2 * Real.exp (-(2 * μ) * t) := by
  rw [specNorm_eq_norm, lyapunovOrbit]
  calc specNorm (exp (t • A) * Q * (exp (t • A))ᴴ)
      ≤ specNorm (exp (t • A) * Q) * specNorm (exp (t • A))ᴴ := specNorm_mul_le _ _
    _ ≤ (specNorm (exp (t • A)) * specNorm Q) * specNorm (exp (t • A)) := by
          rw [specNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (specNorm_mul_le _ _) (specNorm_nonneg _)
    _ ≤ ((M * Real.exp (-(μ * t))) * specNorm Q) * (M * Real.exp (-(μ * t))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (hdecay t ht) (specNorm_nonneg Q))
            (hdecay t ht) (specNorm_nonneg _)
            (mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (specNorm_nonneg Q))
    _ = specNorm Q * M ^ 2 * (Real.exp (-(μ * t)) * Real.exp (-(μ * t))) := by ring
    _ = specNorm Q * M ^ 2 * Real.exp (-(2 * μ) * t) := by rw [exp_neg_mul_sq]

/-- The orbit is integrable when the decay estimate holds with a positive rate. -/
theorem integrableOn_lyapunovOrbit (hM : 0 < M) (hμ : 0 < μ)
    (hdecay : ∀ t : ℝ, 0 ≤ t → specNorm (exp (t • A)) ≤ M * Real.exp (-(μ * t))) :
    IntegrableOn (lyapunovOrbit A Q) (Ioi 0) := by
  have hcont : Continuous (lyapunovOrbit A Q) := by
    unfold lyapunovOrbit
    fun_prop
  change Integrable (lyapunovOrbit A Q) (volume.restrict (Ioi 0))
  refine Integrable.mono' (integrable_const_mul_exp_neg hμ (specNorm Q * M ^ 2))
    (hcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_lyapunovOrbit_le hM.le hdecay ht.le

/-- The orbit vanishes at infinity, from the decay estimate. -/
theorem tendsto_lyapunovOrbit_zero (hM : 0 < M) (hμ : 0 < μ)
    (hdecay : ∀ t : ℝ, 0 ≤ t → specNorm (exp (t • A)) ≤ M * Real.exp (-(μ * t))) :
    Tendsto (lyapunovOrbit A Q) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(2 * μ) * t)) atTop (𝓝 0) := by
    have hμt : Tendsto (fun t : ℝ => (2 * μ) * t) atTop atTop :=
      (Filter.tendsto_const_mul_atTop_of_pos (by linarith)).mpr tendsto_id
    have hfun : (fun t : ℝ => Real.exp (-(2 * μ) * t)) =
        (fun x => Real.exp (-x)) ∘ fun t : ℝ => 2 * μ * t := by
      funext t
      simp only [Function.comp_apply, neg_mul]
    rw [hfun]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hμt
  have hg : Tendsto (fun t : ℝ => specNorm Q * M ^ 2 * Real.exp (-(2 * μ) * t)) atTop (𝓝 0) := by
    have h := hlim.const_mul (specNorm Q * M ^ 2)
    simpa only [mul_zero] using h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hg)
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact norm_nonneg _
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact norm_lyapunovOrbit_le hM.le hdecay ht

/-- The derivative of the orbit is integrable: its norm is bounded by
$2\|\mathbf{A}\|_2M^2e^{-2\mu t}\|\mathbf{Q}\|_2$. -/
theorem integrableOn_lyapunovOrbit_deriv (hM : 0 < M) (hμ : 0 < μ)
    (hdecay : ∀ t : ℝ, 0 ≤ t → specNorm (exp (t • A)) ≤ M * Real.exp (-(μ * t))) :
    IntegrableOn (fun t : ℝ => A * lyapunovOrbit A Q t + lyapunovOrbit A Q t * Aᴴ) (Ioi 0) := by
  have hcont : Continuous fun t : ℝ =>
      A * lyapunovOrbit A Q t + lyapunovOrbit A Q t * Aᴴ := by
    unfold lyapunovOrbit
    fun_prop
  have hbound : ∀ t ∈ Ioi (0 : ℝ),
      ‖A * lyapunovOrbit A Q t + lyapunovOrbit A Q t * Aᴴ‖ ≤
        (2 * specNorm A) * (specNorm Q * M ^ 2) * Real.exp (-(2 * μ) * t) := by
    intro t ht
    have hM0 : 0 ≤ M := hM.le
    have h1 : ‖A * lyapunovOrbit A Q t‖ ≤ specNorm A * ‖lyapunovOrbit A Q t‖ := by
      rw [specNorm_eq_norm]
      exact specNorm_mul_le _ _
    have h2 : ‖lyapunovOrbit A Q t * Aᴴ‖ ≤ specNorm A * ‖lyapunovOrbit A Q t‖ := by
      have h := specNorm_mul_le (lyapunovOrbit A Q t) Aᴴ
      rw [specNorm_conjTranspose, specNorm_eq_norm, specNorm_eq_norm] at h
      calc ‖lyapunovOrbit A Q t * Aᴴ‖ ≤ ‖lyapunovOrbit A Q t‖ * specNorm A := h
        _ = specNorm A * ‖lyapunovOrbit A Q t‖ := by ring
    have h3 := norm_lyapunovOrbit_le (Q := Q) hM0 hdecay ht.le
    calc ‖A * lyapunovOrbit A Q t + lyapunovOrbit A Q t * Aᴴ‖
        ≤ ‖A * lyapunovOrbit A Q t‖ + ‖lyapunovOrbit A Q t * Aᴴ‖ := norm_add_le _ _
      _ ≤ specNorm A * ‖lyapunovOrbit A Q t‖ + specNorm A * ‖lyapunovOrbit A Q t‖ := by
            linarith
      _ = 2 * specNorm A * ‖lyapunovOrbit A Q t‖ := by ring
      _ ≤ 2 * specNorm A * (specNorm Q * M ^ 2 * Real.exp (-(2 * μ) * t)) := by
            have hA : 0 ≤ specNorm A := specNorm_nonneg A
            nlinarith [h3, hA]
      _ = (2 * specNorm A) * (specNorm Q * M ^ 2) * Real.exp (-(2 * μ) * t) := by ring
  change Integrable (fun t : ℝ => A * lyapunovOrbit A Q t + lyapunovOrbit A Q t * Aᴴ)
    (volume.restrict (Ioi 0))
  refine Integrable.mono'
    (integrable_const_mul_exp_neg hμ ((2 * specNorm A) * (specNorm Q * M ^ 2)))
    (hcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hbound t ht

/-- **The continuous Lyapunov integral** $\int_0^\infty
e^{t\mathbf{A}}\mathbf{Q}e^{t\mathbf{A}^{\mathsf{H}}}\,dt$, as a Bochner integral of
matrix-valued functions. -/
noncomputable def lyapunovIntegral (A Q : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t in Ioi 0, lyapunovOrbit A Q t

/-- **The Lyapunov integral solves the Lyapunov equation.** Under the decay estimate,
$\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$ for
$\mathbf{X}=\int_0^\infty e^{t\mathbf{A}}\mathbf{Q}e^{t\mathbf{A}^{\mathsf{H}}}dt$: the
fundamental theorem of calculus on $(0,\infty)$ applied to the orbit, whose derivative is
$\mathbf{A}$ times the orbit plus the orbit times $\mathbf{A}^{\mathsf{H}}$, gives the integral
of the derivative as $-\mathbf{Q}$, and the fixed factors move past the integral.
No printed source.
Result: lyapunov-integral -/
theorem mul_add_mul_conjTranspose_lyapunovIntegral_of_specNorm_exp_smul_le
    {A Q : Matrix n n ℂ} {M μ : ℝ}
    (hM : 0 < M) (hμ : 0 < μ)
    (hdecay : ∀ t : ℝ, 0 ≤ t → specNorm (exp (t • A)) ≤ M * Real.exp (-(μ * t))) :
    A * lyapunovIntegral A Q + lyapunovIntegral A Q * Aᴴ = -Q := by
  have hcont : Continuous (lyapunovOrbit A Q) := by
    unfold lyapunovOrbit
    fun_prop
  have hint : IntegrableOn (lyapunovOrbit A Q) (Ioi 0) :=
    integrableOn_lyapunovOrbit hM hμ hdecay
  have hint' : IntegrableOn
      (fun t : ℝ => A * lyapunovOrbit A Q t + lyapunovOrbit A Q t * Aᴴ)
      (Ioi 0) :=
    integrableOn_lyapunovOrbit_deriv hM hμ hdecay
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (lyapunovOrbit A Q) (A * lyapunovOrbit A Q t + lyapunovOrbit A Q t * Aᴴ) t :=
    fun t _ => hasDerivAt_lyapunovOrbit A Q t
  have hlim : Tendsto (lyapunovOrbit A Q) atTop (𝓝 0) :=
    tendsto_lyapunovOrbit_zero hM hμ hdecay
  have hftc : (∫ t in Ioi (0 : ℝ),
      (A * lyapunovOrbit A Q t + lyapunovOrbit A Q t * Aᴴ)) = 0 - lyapunovOrbit A Q 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv hint' hlim
  have hintL : IntegrableOn (fun t : ℝ => A * lyapunovOrbit A Q t) (Ioi 0) :=
    (mulLeftCLM A).integrable_comp hint
  have hintR : IntegrableOn (fun t : ℝ => lyapunovOrbit A Q t * Aᴴ) (Ioi 0) :=
    (mulRightCLM Aᴴ).integrable_comp hint
  have hleft : A * lyapunovIntegral A Q = ∫ t in Ioi (0 : ℝ), A * lyapunovOrbit A Q t := by
    have h := (mulLeftCLM A).integral_comp_comm hint
    simpa only [mulLeftCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Function.comp_apply, lyapunovIntegral] using h.symm
  have hright : lyapunovIntegral A Q * Aᴴ =
      ∫ t in Ioi (0 : ℝ), lyapunovOrbit A Q t * Aᴴ := by
    have h := (mulRightCLM Aᴴ).integral_comp_comm hint
    simpa only [mulRightCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Function.comp_apply, lyapunovIntegral] using h.symm
  have hsum := integral_add hintL hintR
  calc A * lyapunovIntegral A Q + lyapunovIntegral A Q * Aᴴ
      = (∫ t in Ioi (0 : ℝ), A * lyapunovOrbit A Q t) +
          ∫ t in Ioi (0 : ℝ), lyapunovOrbit A Q t * Aᴴ := by rw [hleft, hright]
    _ = ∫ t in Ioi (0 : ℝ), (A * lyapunovOrbit A Q t + lyapunovOrbit A Q t * Aᴴ) := hsum.symm
    _ = 0 - lyapunovOrbit A Q 0 := hftc
    _ = -Q := by rw [lyapunovOrbit_zero, zero_sub]

/-- **Hurwitz Lyapunov integral, the equation.** With the decay constants supplied by Hurwitz
stability itself, the integral $\int_0^\infty e^{t\mathbf{A}}\mathbf{Q}
e^{t\mathbf{A}^{\mathsf{H}}}\,dt$ solves
$\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$.
No printed source.
Result: lyapunov-integral -/
theorem IsHurwitzStable.mul_add_mul_conjTranspose_lyapunovIntegral {A : Matrix n n ℂ}
    (hA : IsHurwitzStable A) (Q : Matrix n n ℂ) :
    A * lyapunovIntegral A Q + lyapunovIntegral A Q * Aᴴ = -Q := by
  obtain ⟨M, μ, hM, hμ, hdecay⟩ := hA.exists_specNorm_exp_smul_le_mul_exp_neg
  exact mul_add_mul_conjTranspose_lyapunovIntegral_of_specNorm_exp_smul_le hM hμ hdecay

/-- **The integral is the unique solution.** Every solution of the Hurwitz Lyapunov equation
equals the integral, by uniqueness of the equation.
No printed source.
Result: lyapunov-integral -/
theorem IsHurwitzStable.eq_lyapunovIntegral {A Q X : Matrix n n ℂ} (hA : IsHurwitzStable A)
    (hX : A * X + X * Aᴴ = -Q) : X = lyapunovIntegral A Q :=
  (hA.existsUnique_mul_add_mul_conjTranspose_eq_neg Q).unique hX
    (hA.mul_add_mul_conjTranspose_lyapunovIntegral Q)

end NLAlib
