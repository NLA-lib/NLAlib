/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.ForMathlib.Analysis.SpecificLimits.ArithmeticGeometric
public import NLAlib.Regression.ExtendedKaczmarz

/-!
# Extended Kaczmarz: the expectation recurrences and the finite-iteration bound

We integrate the one-step estimates of `NLAlib.Regression.ExtendedKaczmarz` and combine the
resulting recurrences to bound the mean-square error after a fixed number of steps.

Fix $\mathbf{A} \ne \mathbf{0}$. Write $\mathbf{x}_q, \mathbf{z}_q$ for the components of
$\mathsf{extendedKaczmarzIterate}(\mathbf{A}, \iota, \mathbf{b}, \mathbf{x}_0, \mathbf{z}_0, q)$,
$p_i = \|\mathbf{a}_i\|^2/\|\mathbf{A}\|_{\mathsf{F}}^2$ and
$q_j = \|\mathbf{a}^{(j)}\|^2/\|\mathbf{A}\|_{\mathsf{F}}^2$ for the row and column weights,
$\kappa_{\mathsf{F}}^2 = \|\mathbf{A}\|_{\mathsf{F}}^2\|\mathbf{A}^{+}\|_2^2$ and
$\alpha = 1 - 1/\kappa_{\mathsf{F}}^2$. The method draws the pair $(\iota_q.1, \iota_q.2)$
independently at every step, which is the hypothesis
`HasLaw ι (iidSequence (samplingMeasure (rowColumnNormSqDistribution A))) μ`.

The row recurrence bounds the error about $\mathbf{x}_\star$ with
$\mathbf{A}\mathbf{x}_\star = \mathbf{b} - \mathbf{z}_\star$ when the initial solution error is
in the row space. Its additive term depends on the error in $\mathbf{z}_q$. This error decays
geometrically in mean square if $\mathbf{A}^{\mathsf{H}}\mathbf{z}_\star = \mathbf{0}$ and
$\mathbf{z}_\star - \mathbf{z}_0$ lies in the column space. Both range conditions hold for
the minimum-norm solution $\mathbf{x}_\star = \mathbf{A}^{+}\mathbf{b}$ with
$\mathbf{x}_0 = \mathbf{0}$ and $\mathbf{z}_0 = \mathbf{b}$, even for rank-deficient matrices.
[ZouziasFreris2013]; [Needell2010]; [StrohmerVershynin2009].

## Main results

* `NLAlib.integral_norm_sq_sub_div_add`: the integral of the one-step expression, for an abstract
  integrand.
* `NLAlib.one_div_frobPseudoConditionNumber_sq_mul_integral_norm_sq_le` and its conjugate-transpose
  form: the contraction of the integral by the row space resp. the column space.
* `NLAlib.integral_norm_sub_extendedKaczmarzIterate_succ_fst_sq_le_of_hasLaw_iidSequence`:
  the row recurrence.
* `NLAlib.integral_norm_sub_extendedKaczmarzIterate_succ_snd_sq_le_of_hasLaw_iidSequence`:
  the column recurrence.
* `NLAlib.integral_norm_sub_extendedKaczmarzIterate_snd_sq_le_of_hasLaw_iidSequence`:
  the column error decays at the
  Kaczmarz rate.
* `NLAlib.integral_norm_sub_pinv_mulVec_extendedKaczmarzIterate_fst_sq_le_of_hasLaw_iidSequence`:
  randomized extended
  Kaczmarz converges to the minimum-norm least-squares solution.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n]

/-! ### Integrals of the one-step expression and of its contraction -/

section General

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Integrals of pointwise equal integrands are equal. -/
private lemma integral_congr_all {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (h : ∀ ω, f ω = g ω) : ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ :=
  integral_congr_ae (ae_of_all μ h)

/-- **The integral of the one-step expression**: for a state sequence with square-integrable
$\mathbf{v}$ and $\mathbf{A}\mathbf{v}$ and a square-integrable driving term $\mathbf{e}$,
$$\int \Bigl(\|\mathbf{v}_\omega\|^2 - \frac{\|\mathbf{A}\mathbf{v}_\omega\|^2}
{\|\mathbf{A}\|_{\mathsf{F}}^2} +
\frac{\|\mathbf{e}_\omega\|^2}{\|\mathbf{A}\|_{\mathsf{F}}^2}\Bigr)
= \int\|\mathbf{v}_\omega\|^2 - \frac{\int\|\mathbf{A}\mathbf{v}_\omega\|^2}
{\|\mathbf{A}\|_{\mathsf{F}}^2} +
\frac{\int\|\mathbf{e}_\omega\|^2}{\|\mathbf{A}\|_{\mathsf{F}}^2}\,,$$
by linearity of the integral. Stated for abstract sequences so that the linearity step costs nothing
to elaborate when the sequences are the iterates.
[ZouziasFreris2013, proof of Theorem 8]. -/
theorem integral_norm_sq_sub_div_add (A : Matrix m n 𝕜) {v : Ω → n → 𝕜} {e : Ω → m → 𝕜}
    (hv : Integrable (fun ω => ‖WithLp.toLp 2 (v ω)‖ ^ 2) μ)
    (hAv : Integrable (fun ω => ‖WithLp.toLp 2 (A *ᵥ v ω)‖ ^ 2) μ)
    (he : Integrable (fun ω => ‖WithLp.toLp 2 (e ω)‖ ^ 2) μ) :
    ∫ ω, (‖WithLp.toLp 2 (v ω)‖ ^ 2 - ‖WithLp.toLp 2 (A *ᵥ v ω)‖ ^ 2 / frobNorm A ^ 2 +
        ‖WithLp.toLp 2 (e ω)‖ ^ 2 / frobNorm A ^ 2) ∂μ =
      ∫ ω, ‖WithLp.toLp 2 (v ω)‖ ^ 2 ∂μ -
        (∫ ω, ‖WithLp.toLp 2 (A *ᵥ v ω)‖ ^ 2 ∂μ) / frobNorm A ^ 2 +
        (∫ ω, ‖WithLp.toLp 2 (e ω)‖ ^ 2 ∂μ) / frobNorm A ^ 2 := by
  calc ∫ ω, (‖WithLp.toLp 2 (v ω)‖ ^ 2 - ‖WithLp.toLp 2 (A *ᵥ v ω)‖ ^ 2 / frobNorm A ^ 2 +
        ‖WithLp.toLp 2 (e ω)‖ ^ 2 / frobNorm A ^ 2) ∂μ
      = ∫ ω, (‖WithLp.toLp 2 (v ω)‖ ^ 2 - ‖WithLp.toLp 2 (A *ᵥ v ω)‖ ^ 2 / frobNorm A ^ 2) ∂μ +
          ∫ ω, ‖WithLp.toLp 2 (e ω)‖ ^ 2 / frobNorm A ^ 2 ∂μ :=
        integral_add
          (f := fun ω => ‖WithLp.toLp 2 (v ω)‖ ^ 2 -
            ‖WithLp.toLp 2 (A *ᵥ v ω)‖ ^ 2 / frobNorm A ^ 2)
          (g := fun ω => ‖WithLp.toLp 2 (e ω)‖ ^ 2 / frobNorm A ^ 2)
          (hv.sub (hAv.div_const _)) (he.div_const _)
    _ = (∫ ω, ‖WithLp.toLp 2 (v ω)‖ ^ 2 ∂μ -
          ∫ ω, ‖WithLp.toLp 2 (A *ᵥ v ω)‖ ^ 2 / frobNorm A ^ 2 ∂μ) +
          ∫ ω, ‖WithLp.toLp 2 (e ω)‖ ^ 2 / frobNorm A ^ 2 ∂μ := by
        rw [integral_sub (f := fun ω => ‖WithLp.toLp 2 (v ω)‖ ^ 2)
          (g := fun ω => ‖WithLp.toLp 2 (A *ᵥ v ω)‖ ^ 2 / frobNorm A ^ 2)
          hv (hAv.div_const _)]
    _ = (∫ ω, ‖WithLp.toLp 2 (v ω)‖ ^ 2 ∂μ -
          (∫ ω, ‖WithLp.toLp 2 (A *ᵥ v ω)‖ ^ 2 ∂μ) / frobNorm A ^ 2) +
          (∫ ω, ‖WithLp.toLp 2 (e ω)‖ ^ 2 ∂μ) / frobNorm A ^ 2 := by
        rw [integral_div (frobNorm A ^ 2) (fun ω => ‖WithLp.toLp 2 (A *ᵥ v ω)‖ ^ 2),
          integral_div (frobNorm A ^ 2) (fun ω => ‖WithLp.toLp 2 (e ω)‖ ^ 2)]

/-- **The row-space contraction of the integral**: for a state sequence with values in the row space
of $\mathbf{A}$,
$$\frac{1}{\kappa_{\mathsf{F}}^2}\int\|\mathbf{v}_\omega\|^2 \le
\frac{\int\|\mathbf{A}\mathbf{v}_\omega\|^2}{\|\mathbf{A}\|_{\mathsf{F}}^2}\,,$$
the integral form of `NLAlib.one_div_frobPseudoConditionNumber_sq_mul_norm_sq_le_div_frobNorm_sq`,
with no rank assumption. [ZouziasFreris2013, Lemma 6]. -/
theorem one_div_frobPseudoConditionNumber_sq_mul_integral_norm_sq_le {A : Matrix m n 𝕜}
    (hA : A ≠ 0) {v : Ω → n → 𝕜}
    (hv : Integrable (fun ω => ‖WithLp.toLp 2 (v ω)‖ ^ 2) μ)
    (hAv : Integrable (fun ω => ‖WithLp.toLp 2 (A *ᵥ v ω)‖ ^ 2) μ)
    (hmem : ∀ ω, v ω ∈ LinearMap.range Aᴴ.mulVecLin) :
    (1 / frobPseudoConditionNumber A ^ 2) * ∫ ω, ‖WithLp.toLp 2 (v ω)‖ ^ 2 ∂μ ≤
      (∫ ω, ‖WithLp.toLp 2 (A *ᵥ v ω)‖ ^ 2 ∂μ) / frobNorm A ^ 2 := by
  rw [← integral_const_mul, ← integral_div]
  exact integral_mono (hv.const_mul _) (hAv.div_const _) fun ω =>
    one_div_frobPseudoConditionNumber_sq_mul_norm_sq_le_div_frobNorm_sq hA (hmem ω)

/-- **The column-space contraction of the integral**: for a state sequence with values in the column
space of $\mathbf{A}$,
$$\frac{1}{\kappa_{\mathsf{F}}^2}\int\|\mathbf{e}_\omega\|^2 \le
\frac{\int\|\mathbf{A}^{\mathsf{H}}\mathbf{e}_\omega\|^2}{\|\mathbf{A}\|_{\mathsf{F}}^2}\,.$$
[ZouziasFreris2013, proof of Theorem 2]. -/
theorem one_div_frobPseudoConditionNumber_sq_mul_integral_norm_sq_le_conjTranspose
    {A : Matrix m n 𝕜} (hA : A ≠ 0) {e : Ω → m → 𝕜}
    (he : Integrable (fun ω => ‖WithLp.toLp 2 (e ω)‖ ^ 2) μ)
    (hAe : Integrable (fun ω => ‖WithLp.toLp 2 (Aᴴ *ᵥ e ω)‖ ^ 2) μ)
    (hmem : ∀ ω, e ω ∈ LinearMap.range A.mulVecLin) :
    (1 / frobPseudoConditionNumber A ^ 2) * ∫ ω, ‖WithLp.toLp 2 (e ω)‖ ^ 2 ∂μ ≤
      (∫ ω, ‖WithLp.toLp 2 (Aᴴ *ᵥ e ω)‖ ^ 2 ∂μ) / frobNorm A ^ 2 := by
  rw [← integral_const_mul, ← integral_div]
  exact integral_mono (he.const_mul _) (hAe.div_const _) fun ω =>
    one_div_frobPseudoConditionNumber_sq_mul_norm_sq_le_div_frobNorm_sq_conjTranspose hA (hmem ω)

/-- **The integral of the one-step column expression**: for a square-integrable state sequence
$\mathbf{e}$ with square-integrable $\mathbf{A}^{\mathsf{H}}\mathbf{e}$,
$$\int\Bigl(\|\mathbf{e}_\omega\|^2 - \frac{\|\mathbf{A}^{\mathsf{H}}\mathbf{e}_\omega\|^2}
{\|\mathbf{A}\|_{\mathsf{F}}^2}\Bigr) = \int\|\mathbf{e}_\omega\|^2 -
\frac{\int\|\mathbf{A}^{\mathsf{H}}\mathbf{e}_\omega\|^2}{\|\mathbf{A}\|_{\mathsf{F}}^2}\,.$$
[ZouziasFreris2013, proof of Theorem 2]. -/
theorem integral_norm_sq_sub_div_conjTranspose (A : Matrix m n 𝕜) {e : Ω → m → 𝕜}
    (he : Integrable (fun ω => ‖WithLp.toLp 2 (e ω)‖ ^ 2) μ)
    (hAe : Integrable (fun ω => ‖WithLp.toLp 2 (Aᴴ *ᵥ e ω)‖ ^ 2) μ) :
    ∫ ω, (‖WithLp.toLp 2 (e ω)‖ ^ 2 - ‖WithLp.toLp 2 (Aᴴ *ᵥ e ω)‖ ^ 2 / frobNorm A ^ 2) ∂μ =
      ∫ ω, ‖WithLp.toLp 2 (e ω)‖ ^ 2 ∂μ -
        (∫ ω, ‖WithLp.toLp 2 (Aᴴ *ᵥ e ω)‖ ^ 2 ∂μ) / frobNorm A ^ 2 := by
  calc ∫ ω, (‖WithLp.toLp 2 (e ω)‖ ^ 2 - ‖WithLp.toLp 2 (Aᴴ *ᵥ e ω)‖ ^ 2 / frobNorm A ^ 2) ∂μ
      = ∫ ω, ‖WithLp.toLp 2 (e ω)‖ ^ 2 ∂μ -
          ∫ ω, ‖WithLp.toLp 2 (Aᴴ *ᵥ e ω)‖ ^ 2 / frobNorm A ^ 2 ∂μ :=
        integral_sub (f := fun ω => ‖WithLp.toLp 2 (e ω)‖ ^ 2)
          (g := fun ω => ‖WithLp.toLp 2 (Aᴴ *ᵥ e ω)‖ ^ 2 / frobNorm A ^ 2)
          he (hAe.div_const _)
    _ = ∫ ω, ‖WithLp.toLp 2 (e ω)‖ ^ 2 ∂μ -
          (∫ ω, ‖WithLp.toLp 2 (Aᴴ *ᵥ e ω)‖ ^ 2 ∂μ) / frobNorm A ^ 2 := by
        rw [integral_div (frobNorm A ^ 2) (fun ω => ‖WithLp.toLp 2 (Aᴴ *ᵥ e ω)‖ ^ 2)]

end General

/-! ### The expected one-step errors -/

section Random

/-- The square of the norm of a vector is continuous. -/
private lemma continuous_norm_toLp_sq_n (𝕜 : Type*) [RCLike 𝕜] :
    Continuous fun v : n → 𝕜 => ‖WithLp.toLp 2 v‖ ^ 2 :=
  (continuous_norm.comp (PiLp.continuous_toLp 2 _)).pow 2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace m]
  [MeasurableSingletonClass m] [MeasurableSpace n] [MeasurableSingletonClass n]
  {A : Matrix m n 𝕜} {b : m → 𝕜} {ι : Ω → ℕ → m × n} {x₀ : n → 𝕜} {z₀ : m → 𝕜}

/-- **The expected squared row error after one step is the average of the step over the sampled
pair**: with the pair drawn independently at every step,
$$\mathbb{E}\|\mathbf{x}_\star - \mathbf{x}_{q+1}\|^2 = \int \sum_{i,j} p_{ij}\,
\|\mathbf{x}_\star - (\mathsf{extendedKaczmarzStep}(\mathbf{A}, \mathbf{b}, (i,j),
(\mathbf{x}_q, \mathbf{z}_q)))_1\|^2$$
for every reference point $\mathbf{x}_\star$, a rewriting lemma that splits the recurrence into a
deterministic step and a sampling average. [ZouziasFreris2013, Algorithm 3]. -/
theorem integral_norm_sub_fst_succ_sq_eq_sum_of_hasLaw_iidSequence
    (hι : HasLaw ι (iidSequence (samplingMeasure (rowColumnNormSqDistribution A))) μ)
    (hA : A ≠ 0) {xl : n → 𝕜} (q : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (xl -
        (extendedKaczmarzIterate A (ι ω) b x₀ z₀ (q + 1)).1)‖ ^ 2 ∂μ =
      ∫ ω, ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
        ‖WithLp.toLp 2 (xl - (extendedKaczmarzStep A b p
          (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q)).1)‖ ^ 2 ∂μ := by
  have hp := sum_rowColumnNormSqDistribution hA
  have : IsProbabilityMeasure (samplingMeasure (rowColumnNormSqDistribution A)) :=
    isProbabilityMeasure_samplingMeasure _ hp
  have : IsProbabilityMeasure μ := hι.isProbabilityMeasure
  have hN := continuous_norm_toLp_sq_n (n := n) 𝕜
  have hFub := integral_extendedKaczmarzIterate_of_hasLaw_iidSequence
    (w := rowColumnNormSqDistribution A) hp hι
    A b x₀ z₀ q (f := fun y : ((n → 𝕜) × (m → 𝕜)) × (m × n) =>
      ‖WithLp.toLp 2 (xl - (extendedKaczmarzStep A b y.2 y.1).1)‖ ^ 2)
    fun p => hN.comp (continuous_const.sub (continuous_fst_extendedKaczmarzStep A b p))
  calc ∫ ω, ‖WithLp.toLp 2 (xl -
        (extendedKaczmarzIterate A (ι ω) b x₀ z₀ (q + 1)).1)‖ ^ 2 ∂μ
      = ∫ ω, ‖WithLp.toLp 2 (xl - (extendedKaczmarzStep A b (ι ω q)
          (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q)).1)‖ ^ 2 ∂μ :=
        integral_congr_all fun ω => by rw [extendedKaczmarzIterate_succ]
    _ = ∫ ω, ∫ p, ‖WithLp.toLp 2 (xl - (extendedKaczmarzStep A b p
          (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q)).1)‖ ^ 2
          ∂samplingMeasure (rowColumnNormSqDistribution A) ∂μ := hFub
    _ = _ := integral_congr_all fun ω => by
        rw [integral_samplingMeasure]
        simp only [smul_eq_mul]

/-- **The expected squared column error after one step is the average of the step over the sampled
pair**. With independent norm-weighted pairs at each step, this holds for every reference point
$\mathbf{z}_\star$, just as for the row error in
`NLAlib.integral_norm_sub_fst_succ_sq_eq_sum_of_hasLaw_iidSequence`.
[ZouziasFreris2013, proof of Theorem 2]. -/
theorem integral_norm_sub_snd_succ_sq_eq_sum_of_hasLaw_iidSequence
    (hι : HasLaw ι (iidSequence (samplingMeasure (rowColumnNormSqDistribution A))) μ)
    (hA : A ≠ 0) {zs : m → 𝕜} (q : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (zs -
        (extendedKaczmarzIterate A (ι ω) b x₀ z₀ (q + 1)).2)‖ ^ 2 ∂μ =
      ∫ ω, ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
        ‖WithLp.toLp 2 (zs - (extendedKaczmarzStep A b p
          (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q)).2)‖ ^ 2 ∂μ := by
  have hp := sum_rowColumnNormSqDistribution hA
  have : IsProbabilityMeasure (samplingMeasure (rowColumnNormSqDistribution A)) :=
    isProbabilityMeasure_samplingMeasure _ hp
  have : IsProbabilityMeasure μ := hι.isProbabilityMeasure
  have hN := continuous_norm_toLp_sq_n (n := m) 𝕜
  have hFub := integral_extendedKaczmarzIterate_of_hasLaw_iidSequence
    (w := rowColumnNormSqDistribution A) hp hι
    A b x₀ z₀ q (f := fun y : ((n → 𝕜) × (m → 𝕜)) × (m × n) =>
      ‖WithLp.toLp 2 (zs - (extendedKaczmarzStep A b y.2 y.1).2)‖ ^ 2)
    fun p => hN.comp (continuous_const.sub (continuous_snd_extendedKaczmarzStep A b p))
  calc ∫ ω, ‖WithLp.toLp 2 (zs -
        (extendedKaczmarzIterate A (ι ω) b x₀ z₀ (q + 1)).2)‖ ^ 2 ∂μ
      = ∫ ω, ‖WithLp.toLp 2 (zs - (extendedKaczmarzStep A b (ι ω q)
          (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q)).2)‖ ^ 2 ∂μ :=
        integral_congr_all fun ω => by rw [extendedKaczmarzIterate_succ]
    _ = ∫ ω, ∫ p, ‖WithLp.toLp 2 (zs - (extendedKaczmarzStep A b p
          (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q)).2)‖ ^ 2
          ∂samplingMeasure (rowColumnNormSqDistribution A) ∂μ := hFub
    _ = _ := integral_congr_all fun ω => by
        rw [integral_samplingMeasure]
        simp only [smul_eq_mul]

end Random

/-! ### The two one-step recurrences -/

section Recurrence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace m]
  [MeasurableSingletonClass m] [MeasurableSpace n] [MeasurableSingletonClass n]
  {A : Matrix m n 𝕜} {b : m → 𝕜} {ι : Ω → ℕ → m × n} {x₀ : n → 𝕜} {z₀ : m → 𝕜}

/-- **The one-step recurrence of the row projection**: under the independent squared-norm sampling
of the index pairs, for a reference point $\mathbf{x}_\star$ with
$\mathbf{A}\mathbf{x}_\star = \mathbf{b} - \mathbf{z}_\star$ and
$\mathbf{x}_\star - \mathbf{x}_0$ in
the row space of $\mathbf{A}$, the squared errors satisfy
$$\mathbb{E}\|\mathbf{x}_\star - \mathbf{x}_{q+1}\|^2 \le
\Bigl(1 - \frac{1}{\|\mathbf{A}\|_{\mathsf{F}}^2\|\mathbf{A}^{+}\|_2^2}\Bigr)
\mathbb{E}\|\mathbf{x}_\star - \mathbf{x}_q\|^2 +
\frac{\mathbb{E}\|\mathbf{z}_\star - \mathbf{z}_q\|^2}{\|\mathbf{A}\|_{\mathsf{F}}^2}\,,$$
the sum of a contraction and the column error that the correction has still to remove, with no rank
assumption. The row projection contributes the negative term of
`NLAlib.norm_sub_extendedKaczmarzIterate_succ_fst_sq` and the column error its driving term, and the
contraction uses that $\mathbf{x}_\star - \mathbf{x}_q$ lies in the row space; a zero row of
$\mathbf{A}$ only weakens the bound, by the column error on that row.
[ZouziasFreris2013, (8)]; [Needell2010, (5)]. -/
theorem integral_norm_sub_extendedKaczmarzIterate_succ_fst_sq_le_of_hasLaw_iidSequence
    (hι : HasLaw ι (iidSequence (samplingMeasure (rowColumnNormSqDistribution A))) μ)
    (hA : A ≠ 0) {xl : n → 𝕜} {zs : m → 𝕜} (hb : b - A *ᵥ xl = zs)
    (hx : xl - x₀ ∈ LinearMap.range Aᴴ.mulVecLin) (q : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (xl -
        (extendedKaczmarzIterate A (ι ω) b x₀ z₀ (q + 1)).1)‖ ^ 2 ∂μ ≤
      (1 - 1 / frobPseudoConditionNumber A ^ 2) *
          ∫ ω, ‖WithLp.toLp 2 (xl - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1)‖ ^ 2 ∂μ +
        (1 / frobNorm A ^ 2) *
          ∫ ω, ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2 ∂μ := by
  have hp := sum_rowColumnNormSqDistribution hA
  have : IsProbabilityMeasure (samplingMeasure (rowColumnNormSqDistribution A)) :=
    isProbabilityMeasure_samplingMeasure _ hp
  have : IsProbabilityMeasure μ := hι.isProbabilityMeasure
  have hN := continuous_norm_toLp_sq_n (n := n) 𝕜
  have hNm := continuous_norm_toLp_sq_n (n := m) 𝕜
  have hV : Integrable (fun ω =>
      ‖WithLp.toLp 2 (xl - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1)‖ ^ 2) μ :=
    integrable_comp_extendedKaczmarzIterate
      (f := fun s : (n → 𝕜) × (m → 𝕜) => ‖WithLp.toLp 2 (xl - s.1)‖ ^ 2)
      hι.aemeasurable A b x₀ z₀ q (hN.comp (continuous_const.sub continuous_fst))
  have hAV : Integrable (fun ω => ‖WithLp.toLp 2
      (A *ᵥ (xl - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1))‖ ^ 2) μ :=
    integrable_comp_extendedKaczmarzIterate
      (f := fun s : (n → 𝕜) × (m → 𝕜) => ‖WithLp.toLp 2 (A *ᵥ (xl - s.1))‖ ^ 2)
      hι.aemeasurable A b x₀ z₀ q
      (hNm.comp (continuous_const.matrix_mulVec (continuous_const.sub continuous_fst)))
  have hE : Integrable (fun ω =>
      ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2) μ :=
    integrable_comp_extendedKaczmarzIterate
      (f := fun s : (n → 𝕜) × (m → 𝕜) => ‖WithLp.toLp 2 (zs - s.2)‖ ^ 2)
      hι.aemeasurable A b x₀ z₀ q
      (hNm.comp ((continuous_const : Continuous fun _ : (n → 𝕜) × (m → 𝕜) => zs).sub
        continuous_snd))
  have hAvg : Integrable (fun ω => ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
      ‖WithLp.toLp 2 (xl - (extendedKaczmarzStep A b p
        (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q)).1)‖ ^ 2) μ :=
    integrable_comp_extendedKaczmarzIterate
      (f := fun s : (n → 𝕜) × (m → 𝕜) => ∑ p : m × n,
        (rowColumnNormSqDistribution A p : ℝ) *
          ‖WithLp.toLp 2 (xl - (extendedKaczmarzStep A b p s).1)‖ ^ 2)
      hι.aemeasurable A b x₀ z₀ q
      (continuous_finsetSum _ fun p _ =>
        (hN.comp (continuous_const.sub (continuous_fst_extendedKaczmarzStep A b p))).const_mul _)
  have hBd : Integrable (fun ω => ‖WithLp.toLp 2
        (xl - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1)‖ ^ 2 -
      ‖WithLp.toLp 2 (A *ᵥ (xl - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1))‖ ^ 2 /
        frobNorm A ^ 2 +
      ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2 /
        frobNorm A ^ 2) μ :=
    (hV.sub (hAV.div_const _)).add (hE.div_const _)
  have hcontr := one_div_frobPseudoConditionNumber_sq_mul_integral_norm_sq_le
    (v := fun ω => xl - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1) hA hV hAV
    (fun ω => by
      have h := Submodule.sub_mem _ hx
        (extendedKaczmarzIterate_fst_sub_mem_range A (ι ω) b x₀ z₀ q)
      rwa [sub_sub_sub_cancel_right] at h)
  calc ∫ ω, ‖WithLp.toLp 2 (xl -
        (extendedKaczmarzIterate A (ι ω) b x₀ z₀ (q + 1)).1)‖ ^ 2 ∂μ
      = ∫ ω, ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
          ‖WithLp.toLp 2 (xl - (extendedKaczmarzStep A b p
            (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q)).1)‖ ^ 2 ∂μ :=
        integral_norm_sub_fst_succ_sq_eq_sum_of_hasLaw_iidSequence hι hA q
    _ ≤ ∫ ω, (‖WithLp.toLp 2 (xl - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1)‖ ^ 2 -
          ‖WithLp.toLp 2
              (A *ᵥ (xl - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1))‖ ^ 2 / frobNorm A ^ 2 +
          ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2 /
            frobNorm A ^ 2) ∂μ :=
        integral_mono hAvg hBd fun ω =>
          sum_rowColumn_norm_sub_fst_extendedKaczmarzStep_sq_le
            (x := (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1)
            (z := (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2) hA hb
    _ = ∫ ω, ‖WithLp.toLp 2 (xl - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1)‖ ^ 2 ∂μ -
          (∫ ω, ‖WithLp.toLp 2
              (A *ᵥ (xl - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1))‖ ^ 2 ∂μ) /
            frobNorm A ^ 2 +
          (∫ ω, ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2 ∂μ) /
            frobNorm A ^ 2 :=
        integral_norm_sq_sub_div_add
          (v := fun ω => xl - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1)
          (e := fun ω => zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2) A hV hAV hE
    _ ≤ (1 - 1 / frobPseudoConditionNumber A ^ 2) *
          ∫ ω, ‖WithLp.toLp 2 (xl - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1)‖ ^ 2 ∂μ +
        (1 / frobNorm A ^ 2) *
          ∫ ω, ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2 ∂μ := by
      have hrw : ∀ y : ℝ, (1 / frobNorm A ^ 2) * y = y / frobNorm A ^ 2 := fun y => by ring
      rw [hrw]
      linarith [hcontr]


/-- **The one-step recurrence of the column projection**: under the independent squared-norm
sampling of the index pairs, for a reference point $\mathbf{z}_\star$ with
$\mathbf{A}^{\mathsf{H}}\mathbf{z}_\star = \mathbf{0}$ and $\mathbf{z}_\star - \mathbf{z}_0$ in the
column space of $\mathbf{A}$, the squared errors contract at the Kaczmarz rate,
$$\mathbb{E}\|\mathbf{z}_\star - \mathbf{z}_{q+1}\|^2 \le
\Bigl(1 - \frac{1}{\|\mathbf{A}\|_{\mathsf{F}}^2\|\mathbf{A}^{+}\|_2^2}\Bigr)
\mathbb{E}\|\mathbf{z}_\star - \mathbf{z}_q\|^2\,,$$
with no rank assumption. The column projection identity holds for every matrix, zero column or not,
and the contraction uses that $\mathbf{z}_\star - \mathbf{z}_q$ lies in the column space.
[ZouziasFreris2013, proof of Theorem 2]. -/
theorem integral_norm_sub_extendedKaczmarzIterate_succ_snd_sq_le_of_hasLaw_iidSequence
    (hι : HasLaw ι (iidSequence (samplingMeasure (rowColumnNormSqDistribution A))) μ)
    (hA : A ≠ 0) {zs : m → 𝕜} (hzs : Aᴴ *ᵥ zs = 0)
    (hz : zs - z₀ ∈ LinearMap.range A.mulVecLin) (q : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (zs -
        (extendedKaczmarzIterate A (ι ω) b x₀ z₀ (q + 1)).2)‖ ^ 2 ∂μ ≤
      (1 - 1 / frobPseudoConditionNumber A ^ 2) *
        ∫ ω, ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2 ∂μ := by
  have hp := sum_rowColumnNormSqDistribution hA
  have : IsProbabilityMeasure (samplingMeasure (rowColumnNormSqDistribution A)) :=
    isProbabilityMeasure_samplingMeasure _ hp
  have : IsProbabilityMeasure μ := hι.isProbabilityMeasure
  have hN := continuous_norm_toLp_sq_n (n := n) 𝕜
  have hNm := continuous_norm_toLp_sq_n (n := m) 𝕜
  have hE : Integrable (fun ω =>
      ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2) μ :=
    integrable_comp_extendedKaczmarzIterate
      (f := fun s : (n → 𝕜) × (m → 𝕜) => ‖WithLp.toLp 2 (zs - s.2)‖ ^ 2)
      hι.aemeasurable A b x₀ z₀ q
      (hNm.comp ((continuous_const : Continuous fun _ : (n → 𝕜) × (m → 𝕜) => zs).sub
        continuous_snd))
  have hAe : Integrable (fun ω => ‖WithLp.toLp 2
      (Aᴴ *ᵥ (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2))‖ ^ 2) μ :=
    integrable_comp_extendedKaczmarzIterate
      (f := fun s : (n → 𝕜) × (m → 𝕜) => ‖WithLp.toLp 2 (Aᴴ *ᵥ (zs - s.2))‖ ^ 2)
      hι.aemeasurable A b x₀ z₀ q
      (hN.comp
        ((continuous_const : Continuous fun _ : (n → 𝕜) × (m → 𝕜) => Aᴴ).matrix_mulVec
          ((continuous_const : Continuous fun _ : (n → 𝕜) × (m → 𝕜) => zs).sub continuous_snd)))
  have hAvg : Integrable (fun ω => ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
      ‖WithLp.toLp 2 (zs - (extendedKaczmarzStep A b p
        (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q)).2)‖ ^ 2) μ :=
    integrable_comp_extendedKaczmarzIterate
      (f := fun s : (n → 𝕜) × (m → 𝕜) => ∑ p : m × n,
        (rowColumnNormSqDistribution A p : ℝ) *
          ‖WithLp.toLp 2 (zs - (extendedKaczmarzStep A b p s).2)‖ ^ 2)
      hι.aemeasurable A b x₀ z₀ q
      (continuous_finsetSum _ fun p _ =>
        (hNm.comp ((continuous_const : Continuous fun _ : (n → 𝕜) × (m → 𝕜) => zs).sub
          (continuous_snd_extendedKaczmarzStep A b p))).const_mul _)
  have hBd : Integrable (fun ω =>
      ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2 -
        ‖WithLp.toLp 2
          (Aᴴ *ᵥ (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2))‖ ^ 2 /
          frobNorm A ^ 2) μ :=
    hE.sub (hAe.div_const _)
  have hcontr := one_div_frobPseudoConditionNumber_sq_mul_integral_norm_sq_le_conjTranspose
    (e := fun ω => zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2) hA hE hAe
    (fun ω => by
      have h := Submodule.sub_mem _ hz
        (extendedKaczmarzIterate_snd_sub_mem_range A (ι ω) b x₀ z₀ q)
      rwa [sub_sub_sub_cancel_right] at h)
  calc ∫ ω, ‖WithLp.toLp 2 (zs -
        (extendedKaczmarzIterate A (ι ω) b x₀ z₀ (q + 1)).2)‖ ^ 2 ∂μ
      = ∫ ω, ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
          ‖WithLp.toLp 2 (zs - (extendedKaczmarzStep A b p
            (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q)).2)‖ ^ 2 ∂μ :=
        integral_norm_sub_snd_succ_sq_eq_sum_of_hasLaw_iidSequence (zs := zs) hι hA q
    _ ≤ ∫ ω, (‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2 -
          ‖WithLp.toLp 2
              (Aᴴ *ᵥ (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2))‖ ^ 2 /
            frobNorm A ^ 2) ∂μ :=
        integral_mono hAvg hBd fun ω =>
          (sum_rowColumn_norm_sub_snd_extendedKaczmarzStep_sq (x :=
              (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).1)
            (z := (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2) hA hzs).le
    _ = ∫ ω, ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2 ∂μ -
          (∫ ω, ‖WithLp.toLp 2
              (Aᴴ *ᵥ (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2))‖ ^ 2 ∂μ) /
            frobNorm A ^ 2 :=
        integral_norm_sq_sub_div_conjTranspose
          (e := fun ω => zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2) A hE hAe
    _ ≤ (1 - 1 / frobPseudoConditionNumber A ^ 2) *
          ∫ ω, ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2 ∂μ := by
      linarith [hcontr]

end Recurrence


/-! ### The column error decays, and the row error follows -/

section Convergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace m]
  [MeasurableSingletonClass m] [MeasurableSpace n] [MeasurableSingletonClass n]
  {A : Matrix m n 𝕜} {b : m → 𝕜} {ι : Ω → ℕ → m × n} {x₀ : n → 𝕜} {z₀ : m → 𝕜}

/-- **The column projection contracts at the Kaczmarz rate**: under the independent squared-norm
sampling of the index pairs, for a reference point $\mathbf{z}_\star$ with
$\mathbf{A}^{\mathsf{H}}\mathbf{z}_\star = \mathbf{0}$ and $\mathbf{z}_\star - \mathbf{z}_0$ in the
column space of $\mathbf{A}$, and with
$\kappa_{\mathsf{F}}^2 = \|\mathbf{A}\|_{\mathsf{F}}^2\|\mathbf{A}^{+}\|_2^2$,
$$\mathbb{E}\|\mathbf{z}_\star - \mathbf{z}_q\|^2 \le
\Bigl(1 - \frac{1}{\kappa_{\mathsf{F}}^2}\Bigr)^q\|\mathbf{z}_\star - \mathbf{z}_0\|^2\,,$$
with no rank assumption: the error about $(\mathbf{I} - \mathbf{P}_{\mathbf{A}})\mathbf{b}$ from
$\mathbf{b}$ decays geometrically. [ZouziasFreris2013, Theorem 2]. -/
theorem integral_norm_sub_extendedKaczmarzIterate_snd_sq_le_of_hasLaw_iidSequence
    (hι : HasLaw ι (iidSequence (samplingMeasure (rowColumnNormSqDistribution A))) μ)
    (hA : A ≠ 0) {zs : m → 𝕜} (hzs : Aᴴ *ᵥ zs = 0)
    (hz : zs - z₀ ∈ LinearMap.range A.mulVecLin) (q : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2 ∂μ ≤
      (1 - 1 / frobPseudoConditionNumber A ^ 2) ^ q * ‖WithLp.toLp 2 (zs - z₀)‖ ^ 2 := by
  have hp := sum_rowColumnNormSqDistribution hA
  have : IsProbabilityMeasure (samplingMeasure (rowColumnNormSqDistribution A)) :=
    isProbabilityMeasure_samplingMeasure _ hp
  have : IsProbabilityMeasure μ := hι.isProbabilityMeasure
  have hα0 := zero_le_one_sub_one_div_frobPseudoConditionNumber_sq hA
  induction q with
  | zero => simp
  | succ q ih =>
    calc ∫ ω, ‖WithLp.toLp 2 (zs -
          (extendedKaczmarzIterate A (ι ω) b x₀ z₀ (q + 1)).2)‖ ^ 2 ∂μ
        ≤ (1 - 1 / frobPseudoConditionNumber A ^ 2) *
            ∫ ω, ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q).2)‖ ^ 2 ∂μ :=
          integral_norm_sub_extendedKaczmarzIterate_succ_snd_sq_le_of_hasLaw_iidSequence
            hι hA hzs hz q
      _ ≤ (1 - 1 / frobPseudoConditionNumber A ^ 2) *
            ((1 - 1 / frobPseudoConditionNumber A ^ 2) ^ q *
              ‖WithLp.toLp 2 (zs - z₀)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih hα0
      _ = (1 - 1 / frobPseudoConditionNumber A ^ 2) ^ (q + 1) *
            ‖WithLp.toLp 2 (zs - z₀)‖ ^ 2 := by ring

end Convergence

/-! ### The finite-iteration bound -/

section Bound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-! The pieces of the finite-iteration bound, split out so that each proof is short. -/

/-- The two reference-point identities of the minimum-norm solution: the correction
$(\mathbf{I} - \mathbf{P}_{\mathbf{A}})\mathbf{b}$ is what the row projection must cancel, and it
lies in the null space of $\mathbf{A}^{\mathsf{H}}$. -/
private lemma pinv_reference_eq [DecidableEq m] {A : Matrix m n 𝕜} {b : m → 𝕜} :
    b - A *ᵥ (pinv A *ᵥ b) = (1 - rangeProjector A) *ᵥ b ∧
      Aᴴ *ᵥ ((1 - rangeProjector A) *ᵥ b) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, mul_pinv, Matrix.sub_mulVec, Matrix.one_mulVec]
  · have hmul : rangeProjector A * (1 - rangeProjector A) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, (isStarProjection_rangeProjector A).mul_self, sub_self]
    refine rangeProjector_mulVec_eq_zero_iff.mp ?_
    rw [Matrix.mulVec_mulVec, hmul]
    exact Matrix.zero_mulVec b

/-- The initial row error $\mathbf{A}^{+}\mathbf{b}$ lies in the row space of $\mathbf{A}$,
and the initial column error $-\mathbf{P}_{\mathbf{A}}\mathbf{b}$ lies in its column space. -/
private lemma pinv_reference_mem [DecidableEq m] {A : Matrix m n 𝕜} {b : m → 𝕜} :
    (pinv A *ᵥ b - 0 ∈ LinearMap.range Aᴴ.mulVecLin) ∧
      ((1 - rangeProjector A) *ᵥ b - b ∈ LinearMap.range A.mulVecLin) := by
  refine ⟨?_, ?_⟩
  · rw [sub_zero, ← range_pinv]
    exact ⟨b, rfl⟩
  · refine ⟨-(pinv A *ᵥ b), ?_⟩
    change A *ᵥ (-(pinv A *ᵥ b)) = (1 - rangeProjector A) *ᵥ b - b
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, mul_pinv]
    abel

/-- The initial row error: the iterate starts at $\mathbf{x}_0 = \mathbf{0}$. -/
private lemma integral_norm_sub_pinv_mulVec_zero [IsProbabilityMeasure μ]
    (A : Matrix m n 𝕜) (ι : Ω → ℕ → m × n) (b : m → 𝕜) :
    (∫ ω, ‖WithLp.toLp 2 (pinv A *ᵥ b -
        (extendedKaczmarzIterate A (ι ω) b 0 b 0).1)‖ ^ 2 ∂μ) =
      ‖WithLp.toLp 2 (pinv A *ᵥ b)‖ ^ 2 := by
  have hfun : (fun ω => ‖WithLp.toLp 2 (pinv A *ᵥ b -
      (extendedKaczmarzIterate A (ι ω) b 0 b 0).1)‖ ^ 2) =
      fun _ => ‖WithLp.toLp 2 (pinv A *ᵥ b)‖ ^ 2 := by
    funext ω
    rw [extendedKaczmarzIterate_zero]
    simp
  rw [hfun, integral_const, probReal_univ, one_smul]

/-- The initial column error, in the form the two-part bound uses: it is
$\|(\mathbf{I} - \mathbf{P}_{\mathbf{A}})\mathbf{b} - \mathbf{b}\|^2$. -/
private lemma integral_norm_sub_one_sub_rangeProjector_zero [DecidableEq m]
    [IsProbabilityMeasure μ]
    (A : Matrix m n 𝕜) (ι : Ω → ℕ → m × n) (b : m → 𝕜) :
    (∫ ω, ‖WithLp.toLp 2 ((1 - rangeProjector A) *ᵥ b -
        (extendedKaczmarzIterate A (ι ω) b 0 b 0).2)‖ ^ 2 ∂μ) =
      ‖WithLp.toLp 2 ((1 - rangeProjector A) *ᵥ b - b)‖ ^ 2 := by
  have hfun : (fun ω => ‖WithLp.toLp 2 ((1 - rangeProjector A) *ᵥ b -
      (extendedKaczmarzIterate A (ι ω) b 0 b 0).2)‖ ^ 2) =
      fun _ => ‖WithLp.toLp 2 ((1 - rangeProjector A) *ᵥ b - b)‖ ^ 2 := by
    funext ω
    rw [extendedKaczmarzIterate_zero]
  rw [hfun, integral_const, probReal_univ, one_smul]

/-- The initial column error is the norm of $\mathbf{A}\mathbf{A}^{+}\mathbf{b}$. -/
private lemma integral_norm_sub_one_sub_rangeProjector_zero_mulVec [DecidableEq m]
    [IsProbabilityMeasure μ]
    (A : Matrix m n 𝕜) (ι : Ω → ℕ → m × n) (b : m → 𝕜) :
    (∫ ω, ‖WithLp.toLp 2 ((1 - rangeProjector A) *ᵥ b -
        (extendedKaczmarzIterate A (ι ω) b 0 b 0).2)‖ ^ 2 ∂μ) =
      ‖WithLp.toLp 2 (A *ᵥ (pinv A *ᵥ b))‖ ^ 2 := by
  rw [integral_norm_sub_one_sub_rangeProjector_zero A ι b]
  have hvec : (1 - rangeProjector A) *ᵥ b - b = -(A *ᵥ (pinv A *ᵥ b)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, mul_pinv]
    abel
  rw [hvec, WithLp.toLp_neg, norm_neg]

/-- $\|\mathbf{A}\mathbf{A}^{+}\mathbf{b}\| \le \|\mathbf{A}\|_2
\|\mathbf{A}^{+}\mathbf{b}\|$: the squared form of the spectral-norm bound. -/
private lemma norm_sq_mulVec_pinv_mulVec_le {A : Matrix m n 𝕜} {b : m → 𝕜} :
    ‖WithLp.toLp 2 (A *ᵥ (pinv A *ᵥ b))‖ ^ 2 ≤
      specNorm A ^ 2 * ‖WithLp.toLp 2 (pinv A *ᵥ b)‖ ^ 2 := by
  have h := norm_toLp_mulVec_le A (pinv A *ᵥ b)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [mul_pow] at h2

/-- $\kappa_{\mathsf{F}}^2/\|\mathbf{A}\|_{\mathsf{F}}^2 = \|\mathbf{A}^{+}\|_2^2$. -/
private lemma frobPseudoConditionNumber_sq_div_frobNorm_sq {A : Matrix m n 𝕜}
    (hA : A ≠ 0) : frobPseudoConditionNumber A ^ 2 / frobNorm A ^ 2 =
      specNorm (pinv A) ^ 2 := by
  have hc : (0 : ℝ) < frobNorm A ^ 2 := by
    have h : frobNorm A ≠ 0 := fun h => hA (frobNorm_eq_zero_iff.mp h)
    positivity
  have h : frobPseudoConditionNumber A ^ 2 = frobNorm A ^ 2 * specNorm (pinv A) ^ 2 := by
    rw [frobPseudoConditionNumber_def, mul_pow]
  rw [h, div_eq_iff (ne_of_gt hc)]
  ring

/-- The constant of the two-part bound, as an inequality between reals: for
$y \le \sigma^2 x$ and $\kappa/c = \sigma_p^2$,
$$x + 2\,\frac{y}{c}\,\kappa \le (1 + 2\sigma^2\sigma_p^2)\,x\,.$$ -/
private lemma add_two_mul_div_mul_le {x y sA sp c κ : ℝ} (hyx : y ≤ sA ^ 2 * x)
    (hκc : κ / c = sp ^ 2) :
    x + 2 * (y / c) * κ ≤ (1 + 2 * (sA ^ 2 * sp ^ 2)) * x := by
  have h1 : 2 * (y / c) * κ = 2 * (y * (κ / c)) := by ring
  rw [h1, hκc]
  nlinarith [mul_le_mul_of_nonneg_right hyx (sq_nonneg sp)]

variable [MeasurableSpace m]
  [MeasurableSingletonClass m] [MeasurableSpace n] [MeasurableSingletonClass n]
  {A : Matrix m n 𝕜} {b : m → 𝕜} {ι : Ω → ℕ → m × n}

/-- **Randomized extended Kaczmarz converges to the minimum-norm least-squares solution**, from the
zero start: with the index pairs drawn independently, row $i$ with probability
$\|\mathbf{a}_i\|^2/\|\mathbf{A}\|_{\mathsf{F}}^2$ and column $j$ with probability
$\|\mathbf{a}^{(j)}\|^2/\|\mathbf{A}\|_{\mathsf{F}}^2$, for $\mathbf{A} \ne \mathbf{0}$ with no rank
assumption, $\kappa_{\mathsf{F}}^2 = \|\mathbf{A}\|_{\mathsf{F}}^2\|\mathbf{A}^{+}\|_2^2$ and the
iterate started at $\mathbf{x}_0 = \mathbf{0}$, $\mathbf{z}_0 = \mathbf{b}$,
$$\mathbb{E}\|\mathbf{A}^{+}\mathbf{b} - \mathbf{x}_q\|^2 \le
\Bigl(1 - \frac{1}{\kappa_{\mathsf{F}}^2}\Bigr)^{\lfloor q/2 \rfloor}
\bigl(1 + 2\|\mathbf{A}\|_2^2\|\mathbf{A}^{+}\|_2^2\bigr)\|\mathbf{A}^{+}\mathbf{b}\|^2\,.$$
The bound decays to zero even for inconsistent systems. The exponent $\lfloor q/2 \rfloor$
comes from splitting the recurrence into two parts. Zero rows and columns have sampling
probability zero.
[ZouziasFreris2013, Theorem 8]; there in the form
$(1 - 1/\kappa_{\mathsf{F}}^2)^{\lfloor T/2\rfloor}(1 + 2\kappa_2(\mathbf{A})^2)
\|\mathbf{x}^{\mathsf{LS}}\|^2$ with $\kappa_2(\mathbf{A}) = \|\mathbf{A}\|_2
\|\mathbf{A}^{+}\|_2$. The paper assumes $T > 1$, while this bound also covers $T=0,1$.
Result: extended-kaczmarz -/
theorem integral_norm_sub_pinv_mulVec_extendedKaczmarzIterate_fst_sq_le_of_hasLaw_iidSequence
    (hι : HasLaw ι (iidSequence (samplingMeasure (rowColumnNormSqDistribution A))) μ)
    (hA : A ≠ 0) (q : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (pinv A *ᵥ b -
        (extendedKaczmarzIterate A (ι ω) b 0 b q).1)‖ ^ 2 ∂μ ≤
      (1 - 1 / frobPseudoConditionNumber A ^ 2) ^ (q / 2) *
        (1 + 2 * (specNorm A ^ 2 * specNorm (pinv A) ^ 2)) *
          ‖WithLp.toLp 2 (pinv A *ᵥ b)‖ ^ 2 := by
  classical
  have : IsProbabilityMeasure (samplingMeasure (rowColumnNormSqDistribution A)) :=
    isProbabilityMeasure_samplingMeasure _ (sum_rowColumnNormSqDistribution hA)
  have : IsProbabilityMeasure μ := hι.isProbabilityMeasure
  have hc : (0 : ℝ) < frobNorm A ^ 2 := by
    have h : frobNorm A ≠ 0 := fun h => hA (frobNorm_eq_zero_iff.mp h)
    positivity
  have hpκ : (0 : ℝ) < frobPseudoConditionNumber A ^ 2 := by
    have h := one_le_frobPseudoConditionNumber hA
    nlinarith
  have hα0 := zero_le_one_sub_one_div_frobPseudoConditionNumber_sq hA
  have hα1 : 1 - 1 / frobPseudoConditionNumber A ^ 2 < 1 := by
    have h : 0 < 1 / frobPseudoConditionNumber A ^ 2 := by positivity
    linarith
  have hp : (1 - (1 - 1 / frobPseudoConditionNumber A ^ 2)) *
      frobPseudoConditionNumber A ^ 2 = 1 := by
    have h0 : (1 : ℝ) - (1 - 1 / frobPseudoConditionNumber A ^ 2) =
        1 / frobPseudoConditionNumber A ^ 2 := by ring
    rw [h0, one_div, inv_mul_cancel₀ hpκ.ne']
  obtain ⟨hb, hker⟩ := pinv_reference_eq (A := A) (b := b)
  obtain ⟨hxl_mem, hzs_mem⟩ := pinv_reference_mem (A := A) (b := b)
  have hstep : ∀ n, (∫ ω, ‖WithLp.toLp 2 (pinv A *ᵥ b -
        (extendedKaczmarzIterate A (ι ω) b 0 b (n + 1)).1)‖ ^ 2 ∂μ) ≤
      (1 - 1 / frobPseudoConditionNumber A ^ 2) *
          (∫ ω, ‖WithLp.toLp 2 (pinv A *ᵥ b -
            (extendedKaczmarzIterate A (ι ω) b 0 b n).1)‖ ^ 2 ∂μ) +
        (∫ ω, ‖WithLp.toLp 2 ((1 - rangeProjector A) *ᵥ b -
          (extendedKaczmarzIterate A (ι ω) b 0 b n).2)‖ ^ 2 ∂μ) / frobNorm A ^ 2 := fun n => by
    refine (integral_norm_sub_extendedKaczmarzIterate_succ_fst_sq_le_of_hasLaw_iidSequence
      (x₀ := 0) (z₀ := b)
      (xl := pinv A *ᵥ b) (zs := (1 - rangeProjector A) *ᵥ b) hι hA hb hxl_mem n).trans_eq ?_
    ring
  have hZ0eq := integral_norm_sub_one_sub_rangeProjector_zero (μ := μ) A ι b
  have hZ : ∀ n, (∫ ω, ‖WithLp.toLp 2 ((1 - rangeProjector A) *ᵥ b -
        (extendedKaczmarzIterate A (ι ω) b 0 b n).2)‖ ^ 2 ∂μ) ≤
      (1 - 1 / frobPseudoConditionNumber A ^ 2) ^ n *
        (∫ ω, ‖WithLp.toLp 2 ((1 - rangeProjector A) *ᵥ b -
          (extendedKaczmarzIterate A (ι ω) b 0 b 0).2)‖ ^ 2 ∂μ) := fun n => by
    rw [hZ0eq]
    exact integral_norm_sub_extendedKaczmarzIterate_snd_sq_le_of_hasLaw_iidSequence
      (x₀ := 0) (z₀ := b)
      (zs := (1 - rangeProjector A) *ᵥ b) hι hA hker hzs_mem n
  have htwo := le_pow_mul_add_of_le_mul_add
    (F := fun n => ∫ ω, ‖WithLp.toLp 2 (pinv A *ᵥ b -
      (extendedKaczmarzIterate A (ι ω) b 0 b n).1)‖ ^ 2 ∂μ)
    (Z := fun n => ∫ ω, ‖WithLp.toLp 2 ((1 - rangeProjector A) *ᵥ b -
      (extendedKaczmarzIterate A (ι ω) b 0 b n).2)‖ ^ 2 ∂μ)
    (α := 1 - 1 / frobPseudoConditionNumber A ^ 2)
    (p := frobPseudoConditionNumber A ^ 2) (c := frobNorm A ^ 2)
    hα0 hα1 hc hp (integral_nonneg fun ω => sq_nonneg _)
    (integral_nonneg fun ω => sq_nonneg _) hstep hZ q
  have hF0 := integral_norm_sub_pinv_mulVec_zero (μ := μ) A ι b
  have hZ0val := integral_norm_sub_one_sub_rangeProjector_zero_mulVec (μ := μ) A ι b
  rw [hF0, hZ0val] at htwo
  have hZ0le := norm_sq_mulVec_pinv_mulVec_le (A := A) (b := b)
  have hpdiv := frobPseudoConditionNumber_sq_div_frobNorm_sq hA
  have hαq : 0 ≤ (1 - 1 / frobPseudoConditionNumber A ^ 2) ^ (q / 2) := pow_nonneg hα0 _
  have hinner : ‖WithLp.toLp 2 (pinv A *ᵥ b)‖ ^ 2 +
      2 * (‖WithLp.toLp 2 (A *ᵥ (pinv A *ᵥ b))‖ ^ 2 / frobNorm A ^ 2) *
        frobPseudoConditionNumber A ^ 2 ≤
      (1 + 2 * (specNorm A ^ 2 * specNorm (pinv A) ^ 2)) *
        ‖WithLp.toLp 2 (pinv A *ᵥ b)‖ ^ 2 :=
    add_two_mul_div_mul_le (x := ‖WithLp.toLp 2 (pinv A *ᵥ b)‖ ^ 2)
      (y := ‖WithLp.toLp 2 (A *ᵥ (pinv A *ᵥ b))‖ ^ 2) (sA := specNorm A)
      (sp := specNorm (pinv A)) (c := frobNorm A ^ 2)
      (κ := frobPseudoConditionNumber A ^ 2) hZ0le hpdiv
  refine htwo.trans ?_
  calc (1 - 1 / frobPseudoConditionNumber A ^ 2) ^ (q / 2) *
        (‖WithLp.toLp 2 (pinv A *ᵥ b)‖ ^ 2 +
          2 * (‖WithLp.toLp 2 (A *ᵥ (pinv A *ᵥ b))‖ ^ 2 / frobNorm A ^ 2) *
            frobPseudoConditionNumber A ^ 2)
      ≤ (1 - 1 / frobPseudoConditionNumber A ^ 2) ^ (q / 2) *
          ((1 + 2 * (specNorm A ^ 2 * specNorm (pinv A) ^ 2)) *
            ‖WithLp.toLp 2 (pinv A *ᵥ b)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hinner hαq
    _ = (1 - 1 / frobPseudoConditionNumber A ^ 2) ^ (q / 2) *
          (1 + 2 * (specNorm A ^ 2 * specNorm (pinv A) ^ 2)) *
            ‖WithLp.toLp 2 (pinv A *ᵥ b)‖ ^ 2 := by ring

end Bound

end NLAlib
