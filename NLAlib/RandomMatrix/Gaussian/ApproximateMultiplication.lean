/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Norms.Compare
public import NLAlib.Probability.Tail
public import NLAlib.RandomMatrix.Gaussian.FourthMoment

/-!
# The tail of the Gaussian approximate matrix multiplication error

`NLAlib.integral_frobNorm_mul_smul_mul_conjTranspose_self_mul_sub_sq_of_hasLaw_gaussianMatrix`
gives the exact mean squared error for a normalized Gaussian sketch with $k$ nonempty,
$\mathbb{E}\|\mathbf{A}(\mathbf{G}\mathbf{G}^{\mathsf{H}}/\lvert k\rvert)\mathbf{B} -
\mathbf{A}\mathbf{B}\|_{\mathsf{F}}^2 =
(\|\mathbf{A}\|_{\mathsf{F}}^2\|\mathbf{B}\|_{\mathsf{F}}^2 +
\|\mathbf{A}\mathbf{B}\|_{\mathsf{F}}^2)/\lvert k\rvert$. Markov's inequality
(`NLAlib.measureReal_ge_le_integral_div`) turns it into the failure probability
$$\mathbb{P}\Bigl[\tau \le
\|\mathbf{A}(\mathbf{G}\mathbf{G}^{\mathsf{H}}/\lvert k\rvert)\mathbf{B} -
\mathbf{A}\mathbf{B}\|_{\mathsf{F}}\Bigr] \le
\frac{\|\mathbf{A}\|_{\mathsf{F}}^2\|\mathbf{B}\|_{\mathsf{F}}^2 +
\|\mathbf{A}\mathbf{B}\|_{\mathsf{F}}^2}{\lvert k\rvert\tau^2}$$
for $\tau > 0$. For nonzero $\mathbf{A}$ and $\mathbf{B}$ and positive $\varepsilon, \delta$,
setting $\tau = \varepsilon\|\mathbf{A}\|_{\mathsf{F}}
\|\mathbf{B}\|_{\mathsf{F}}$ gives the sketch-size criterion
of <!-- value gaussianAmmDim \varepsilon \delta -->$2/(\varepsilon^2\delta) \le \lvert k\rvert$
columns, under which the error is strictly below
$\varepsilon\|\mathbf{A}\|_{\mathsf{F}}\|\mathbf{B}\|_{\mathsf{F}}$ with probability at least
$1 - \delta$. The relative tail retains the exact numerator until the last estimate.
Bounding $\|\mathbf{A}\mathbf{B}\|_{\mathsf{F}}$ by
$\|\mathbf{A}\|_{\mathsf{F}}\|\mathbf{B}\|_{\mathsf{F}}$ gives the same factor of two as
`NLAlib.integral_frobNorm_mul_smul_mul_conjTranspose_self_mul_sub_sq_le_of_hasLaw_gaussianMatrix`.

For the mirrored form $\mathbf{A}^{\mathsf{H}}(\mathbf{S}^{\mathsf{H}}\mathbf{S})\mathbf{B}$,
see `NLAlib.HasJLMoment.measureReal_frobNorm_conjTranspose_mul_sub_ge_le`.
For the normalized Gaussian sketch $\mathbf{S}=\lvert k\rvert^{-1/2}\mathbf{G}$ with row
index type $k$, the JL moment argument assumes $0 < \varepsilon \le 1$ and
requires <!-- value jlMomentDim \varepsilon \delta -->$128\max(2, \log(1/\delta))/\varepsilon^2$
rows. The ratio of this threshold to the one here is $64\delta\max(2, \log(1/\delta))$.
It exceeds one at $\delta = 1/2$ and tends to zero as $\delta$ tends to zero.

The zero cases are separate, since the relative guarantee is not true there: if
$\mathbf{A} = \mathbf{0}$ or $\mathbf{B} = \mathbf{0}$ the error is identically zero,
so the event of *strict* relative error is empty and no sketch makes it probable. The two lemmas
`NLAlib.frobNorm_mul_smul_mul_sub_eq_zero_of_left_eq_zero` and
`…_of_right_eq_zero` state the vanishing, and
`NLAlib.measureReal_frobNorm_sub_ge_eq_zero_of_left_eq_zero`
its consequence for the upper tail.

## Main definitions

* `NLAlib.gaussianAmmDim`: the sketch size <!-- value gaussianAmmDim \varepsilon \delta -->
  $2/(\varepsilon^2\delta)$.

## Main results

* `measureReal_frobNorm_mul_smul_mul_conjTranspose_self_mul_sub_ge_le_of_hasLaw_gaussianMatrix`:
  the tail with the exact numerator, at any $\tau > 0$.
* `measureReal_frobNorm_sub_ge_le_of_hasLaw_gaussianMatrix_of_gaussianAmmDim_le`:
  the criterion, failure probability at most $\delta$ at the relative scale.
* `one_sub_le_measureReal_frobNorm_mul_smul_mul_conjTranspose_self_mul_sub_lt_mul`:
  strict relative error with probability at least $1 - \delta$.
* `measureReal_frobNorm_sub_ge_eq_zero_of_left_eq_zero`:
  the zero left factor.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace NLAlib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {a n k b : Type*} [Fintype a] [Fintype n] [Fintype k] [Fintype b]

/-- The **Gaussian AMM dimension** <!-- value gaussianAmmDim \varepsilon \delta -->
$2/(\varepsilon^2\delta)$ for positive $\varepsilon, \delta$ and nonzero factors
$\mathbf{A}, \mathbf{B}$. A standard Gaussian sketch with at
least this many columns has, up to failure probability $\delta$, the strict relative error
$\varepsilon\|\mathbf{A}\|_{\mathsf{F}}\|\mathbf{B}\|_{\mathsf{F}}$ of its normalized product
$\mathbf{A}(\mathbf{G}\mathbf{G}^{\mathsf{H}}/\lvert k\rvert)\mathbf{B}$
(`NLAlib.measureReal_frobNorm_sub_ge_le_of_hasLaw_gaussianMatrix_of_gaussianAmmDim_le`).
The criterion is the readable bound $2/(\lvert k\rvert\varepsilon^2)$ of Markov's inequality on the
exact second moment; the exact numerator gives the sharper
$(\|\mathbf{A}\|_{\mathsf{F}}^2\|\mathbf{B}\|_{\mathsf{F}}^2 +
\|\mathbf{A}\mathbf{B}\|_{\mathsf{F}}^2)/(\delta\varepsilon^2
\|\mathbf{A}\|_{\mathsf{F}}^2\|\mathbf{B}\|_{\mathsf{F}}^2)$, which this name does not track.
No printed source: Markov's inequality on
`NLAlib.integral_frobNorm_mul_smul_mul_conjTranspose_self_mul_sub_sq_of_hasLaw_gaussianMatrix`.
The value is $0$ at $\varepsilon = 0$ or $\delta = 0$ by Lean's division convention.
It is negative for $\delta < 0$ and $\varepsilon \ne 0$. -/
noncomputable irreducible_def gaussianAmmDim (ε δ : ℝ) : ℝ := 2 / (ε ^ 2 * δ)

/-- The Gaussian AMM dimension is positive for a positive distortion and failure probability. -/
theorem gaussianAmmDim_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    0 < gaussianAmmDim ε δ := by
  rw [gaussianAmmDim_def]
  positivity

/-! ### The zero cases -/

/-- A zero left factor: the normalized Gaussian sketch product of $\mathbf{A} = \mathbf{0}$ is
zero, so its Frobenius error is zero for every outcome. No printed source: elementary. -/
theorem frobNorm_mul_smul_mul_sub_eq_zero_of_left_eq_zero
    {A : Matrix a n ℝ} {B : Matrix n b ℝ} (hA : A = 0) (c : ℝ) (X : Matrix n n ℝ) :
    frobNorm (A * (c • X) * B - A * B) = 0 := by
  subst hA
  simp

/-- A zero right factor: the normalized Gaussian sketch product of $\mathbf{B} = \mathbf{0}$ is
zero, so its Frobenius error is zero for every outcome. No printed source: elementary. -/
theorem frobNorm_mul_smul_mul_sub_eq_zero_of_right_eq_zero
    {A : Matrix a n ℝ} {B : Matrix n b ℝ} (hB : B = 0) (c : ℝ) (X : Matrix n n ℝ) :
    frobNorm (A * (c • X) * B - A * B) = 0 := by
  subst hB
  simp

/-- For $\mathbf{A} = \mathbf{0}$ the upper tail of the normalized Gaussian sketch product is
empty: at every $\tau > 0$ its probability is $0$, not merely bounded. The relative form
`NLAlib.measureReal_frobNorm_sub_ge_le_of_hasLaw_gaussianMatrix_of_gaussianAmmDim_le`
is *not* true here, since its threshold $\varepsilon\|\mathbf{A}\|_{\mathsf{F}}
\|\mathbf{B}\|_{\mathsf{F}}$ is $0$; this vanishing is what the separate case records.
No printed source: negligible. -/
theorem measureReal_frobNorm_sub_ge_eq_zero_of_left_eq_zero
    {G : Ω → Matrix n k ℝ} {A : Matrix a n ℝ} {B : Matrix n b ℝ} (hA : A = 0) {τ : ℝ}
    (hτ : 0 < τ) :
    μ.real {ω | τ ≤
      frobNorm (A * ((Fintype.card k : ℝ)⁻¹ • (G ω * (G ω)ᴴ)) * B - A * B)} = 0 := by
  have h0 (ω : Ω) :
      frobNorm (A * ((Fintype.card k : ℝ)⁻¹ • (G ω * (G ω)ᴴ)) * B - A * B) = 0 :=
    frobNorm_mul_smul_mul_sub_eq_zero_of_left_eq_zero (B := B) hA
      ((Fintype.card k : ℝ)⁻¹) (G ω * (G ω)ᴴ)
  have hempty : {ω | τ ≤
      frobNorm (A * ((Fintype.card k : ℝ)⁻¹ • (G ω * (G ω)ᴴ)) * B - A * B)} = ∅ := by
    ext ω
    simp only [h0 ω, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    linarith
  rw [hempty, measureReal_empty]

/-! ### The tail -/

/-- **The Gaussian AMM tail**, with the exact numerator: for a standard Gaussian $n \times k$ matrix
$\mathbf{G}$ and fixed $\mathbf{A}$, $\mathbf{B}$ over $\mathbb{R}$, and $\tau > 0$,
$$\mathbb{P}\Bigl[\tau \le \|\mathbf{A}(\mathbf{G}\mathbf{G}^{\mathsf{H}}/\lvert k\rvert)
\mathbf{B} - \mathbf{A}\mathbf{B}\|_{\mathsf{F}}\Bigr] \le
\frac{\|\mathbf{A}\|_{\mathsf{F}}^2\|\mathbf{B}\|_{\mathsf{F}}^2 +
\|\mathbf{A}\mathbf{B}\|_{\mathsf{F}}^2}{\lvert k\rvert\tau^2}\,.$$
[Vershynin2018, Proposition 1.2.4] (Markov's inequality) on the exact second moment
`NLAlib.integral_frobNorm_mul_smul_mul_conjTranspose_self_mul_sub_sq_of_hasLaw_gaussianMatrix`;
this second moment of the error uses fourth moments of the Gaussian entries.
The sketch is nonempty (the mean squared error divides by $\lvert k\rvert$). -/
theorem measureReal_frobNorm_mul_smul_mul_conjTranspose_self_mul_sub_ge_le_of_hasLaw_gaussianMatrix
    [Nonempty k] {G : Ω → Matrix n k ℝ} (hG : HasLaw G (gaussianMatrix n k) μ)
    (A : Matrix a n ℝ) (B : Matrix n b ℝ) {τ : ℝ} (hτ : 0 < τ) :
    μ.real {ω | τ ≤
        frobNorm (A * ((Fintype.card k : ℝ)⁻¹ • (G ω * (G ω)ᴴ)) * B - A * B)} ≤
      (frobNorm A ^ 2 * frobNorm B ^ 2 + frobNorm (A * B) ^ 2) / (Fintype.card k * τ ^ 2) := by
  have : IsProbabilityMeasure μ := hG.isProbabilityMeasure
  set f : Ω → ℝ := fun ω =>
    frobNorm (A * ((Fintype.card k : ℝ)⁻¹ • (G ω * (G ω)ᴴ)) * B - A * B) with hf
  have hint : Integrable (fun ω => f ω ^ 2) μ := by
    simpa only [hf] using
      integrable_frobNorm_mul_smul_mul_conjTranspose_self_mul_sub_sq_of_hasLaw_gaussianMatrix
        (G := G) hG A B
  have hval : ∫ ω, f ω ^ 2 ∂μ =
      (frobNorm A ^ 2 * frobNorm B ^ 2 + frobNorm (A * B) ^ 2) / Fintype.card k := by
    simpa only [hf] using
      integral_frobNorm_mul_smul_mul_conjTranspose_self_mul_sub_sq_of_hasLaw_gaussianMatrix
        (G := G) hG A B
  calc μ.real {ω | τ ≤ f ω}
      ≤ μ.real {ω | τ ^ 2 ≤ f ω ^ 2} :=
        measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω => pow_le_pow_left₀ hτ.le hω 2)
    _ ≤ (∫ ω, f ω ^ 2 ∂μ) / τ ^ 2 :=
        measureReal_ge_le_integral_div (ae_of_all _ fun _ => sq_nonneg _) hint (pow_pos hτ 2)
    _ = ((frobNorm A ^ 2 * frobNorm B ^ 2 + frobNorm (A * B) ^ 2) / Fintype.card k) / τ ^ 2 := by
        rw [hval]
    _ = (frobNorm A ^ 2 * frobNorm B ^ 2 + frobNorm (A * B) ^ 2) / (Fintype.card k * τ ^ 2) := by
        rw [div_div]

/-- **The Gaussian AMM sketch size**: for $0 < \varepsilon, \delta$ and nonzero $\mathbf{A}$,
$\mathbf{B}$, a standard Gaussian $n \times k$ matrix $\mathbf{G}$ with $k$ nonempty and at
least <!-- value gaussianAmmDim \varepsilon \delta -->$2/(\varepsilon^2\delta)$ columns has
$$\mathbb{P}\Bigl[\varepsilon\|\mathbf{A}\|_{\mathsf{F}}\|\mathbf{B}\|_{\mathsf{F}} \le
\|\mathbf{A}(\mathbf{G}\mathbf{G}^{\mathsf{H}}/\lvert k\rvert)\mathbf{B} -
\mathbf{A}\mathbf{B}\|_{\mathsf{F}}\Bigr] \le \delta\,.$$
[Vershynin2018, Proposition 1.2.4] (Markov's inequality) through the tail
`NLAlib.measureReal_frobNorm_mul_smul_mul_conjTranspose_self_mul_sub_ge_le_of_hasLaw_gaussianMatrix`
at $\tau = \varepsilon\|\mathbf{A}\|_{\mathsf{F}}\|\mathbf{B}\|_{\mathsf{F}}$, the exact numerator
bounded by $2\|\mathbf{A}\|_{\mathsf{F}}^2\|\mathbf{B}\|_{\mathsf{F}}^2$, and
$2/(\lvert k\rvert\varepsilon^2) \le \delta$, which is
`NLAlib.gaussianAmmDim ε δ` $\le \lvert k\rvert$. -/
theorem measureReal_frobNorm_sub_ge_le_of_hasLaw_gaussianMatrix_of_gaussianAmmDim_le
    [Nonempty k] {G : Ω → Matrix n k ℝ} (hG : HasLaw G (gaussianMatrix n k) μ)
    {A : Matrix a n ℝ} {B : Matrix n b ℝ} (hA : A ≠ 0) (hB : B ≠ 0) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hk : gaussianAmmDim ε δ ≤ Fintype.card k) :
    μ.real {ω | ε * frobNorm A * frobNorm B ≤
      frobNorm (A * ((Fintype.card k : ℝ)⁻¹ • (G ω * (G ω)ᴴ)) * B - A * B)} ≤
        δ := by
  have : IsProbabilityMeasure μ := hG.isProbabilityMeasure
  have hkpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have ha : 0 < frobNorm A :=
    lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm (mt frobNorm_eq_zero_iff.1 hA))
  have hb : 0 < frobNorm B :=
    lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm (mt frobNorm_eq_zero_iff.1 hB))
  have hnum : frobNorm A ^ 2 * frobNorm B ^ 2 + frobNorm (A * B) ^ 2 ≤
      2 * frobNorm A ^ 2 * frobNorm B ^ 2 := by
    have h := frobNorm_mul_le A B
    nlinarith [frobNorm_nonneg (A * B)]
  have htwo : μ.real {ω | ε * frobNorm A * frobNorm B ≤
        frobNorm (A * ((Fintype.card k : ℝ)⁻¹ • (G ω * (G ω)ᴴ)) * B - A * B)} ≤
      2 / (Fintype.card k * ε ^ 2) := by
    refine
      (measureReal_frobNorm_mul_smul_mul_conjTranspose_self_mul_sub_ge_le_of_hasLaw_gaussianMatrix
        hG A B (τ := ε * frobNorm A * frobNorm B) (by positivity)).trans ?_
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
    have hd1 : (Fintype.card k : ℝ) * (ε * frobNorm A * frobNorm B) ^ 2 ≠ 0 :=
      mul_ne_zero hkpos.ne' (pow_ne_zero 2 (ne_of_gt (by positivity)))
    have hd2 : (Fintype.card k : ℝ) * ε ^ 2 ≠ 0 :=
      mul_ne_zero hkpos.ne' (pow_ne_zero 2 hε.ne')
    rw [div_eq_div_iff hd1 hd2]
    ring
  refine htwo.trans ?_
  have hk' : 2 / (ε ^ 2 * δ) ≤ (Fintype.card k : ℝ) := by
    rwa [gaussianAmmDim_def] at hk
  have h2 : 2 ≤ (Fintype.card k : ℝ) * (ε ^ 2 * δ) := (div_le_iff₀ (by positivity)).1 hk'
  rw [div_le_iff₀ (mul_pos hkpos (pow_pos hε 2))]
  nlinarith

/-- **Strict relative error**: for $0 < \varepsilon, \delta$ and nonzero $\mathbf{A}$,
$\mathbf{B}$, a standard Gaussian $n \times k$ matrix $\mathbf{G}$ with $k$ nonempty and at
least <!-- value gaussianAmmDim \varepsilon \delta -->$2/(\varepsilon^2\delta)$ columns satisfies
$$1 - \delta \le
\mathbb{P}\Bigl[\|\mathbf{A}(\mathbf{G}\mathbf{G}^{\mathsf{H}}/\lvert k\rvert)\mathbf{B} -
\mathbf{A}\mathbf{B}\|_{\mathsf{F}} <
\varepsilon\|\mathbf{A}\|_{\mathsf{F}}\|\mathbf{B}\|_{\mathsf{F}}\Bigr]\,.$$
[Vershynin2018, Proposition 1.2.4] (Markov's inequality): the complement of the tail of
`NLAlib.measureReal_frobNorm_sub_ge_le_of_hasLaw_gaussianMatrix_of_gaussianAmmDim_le`
(`MeasureTheory.probReal_compl_eq_one_sub₀`; the event is null-measurable because
$\omega \mapsto \mathbf{G}(\omega)$ is almost everywhere measurable and the error is a continuous
function of it). For $\mathbf{A} = \mathbf{0}$ or $\mathbf{B} = \mathbf{0}$ the event is empty
(`NLAlib.frobNorm_mul_smul_mul_sub_eq_zero_of_left_eq_zero`), which is why
the theorem assumes nonzero factors. -/
theorem one_sub_le_measureReal_frobNorm_mul_smul_mul_conjTranspose_self_mul_sub_lt_mul
    [Nonempty k] {G : Ω → Matrix n k ℝ} (hG : HasLaw G (gaussianMatrix n k) μ)
    {A : Matrix a n ℝ} {B : Matrix n b ℝ} (hA : A ≠ 0) (hB : B ≠ 0) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hk : gaussianAmmDim ε δ ≤ Fintype.card k) :
    1 - δ ≤ μ.real {ω |
      frobNorm (A * ((Fintype.card k : ℝ)⁻¹ • (G ω * (G ω)ᴴ)) * B - A * B) <
        ε * frobNorm A * frobNorm B} := by
  have : IsProbabilityMeasure μ := hG.isProbabilityMeasure
  have htail :=
    measureReal_frobNorm_sub_ge_le_of_hasLaw_gaussianMatrix_of_gaussianAmmDim_le
      hG hA hB hε hδ hk
  set f : Ω → ℝ := fun ω =>
    frobNorm (A * ((Fintype.card k : ℝ)⁻¹ • (G ω * (G ω)ᴴ)) * B - A * B) with hf
  have hvanish : μ.real {ω | ε * frobNorm A * frobNorm B ≤ f ω} ≤ δ := by
    simpa only [hf] using htail
  have hcont : Continuous fun M : Matrix n k ℝ =>
      frobNorm (A * ((Fintype.card k : ℝ)⁻¹ • (M * Mᴴ)) * B - A * B) := by
    refine continuous_frobNorm.comp ?_
    exact ((continuous_const.matrix_mul
      ((continuous_id.matrix_mul continuous_id.matrix_conjTranspose).const_smul
        (Fintype.card k : ℝ)⁻¹)).matrix_mul continuous_const).sub continuous_const
  have haes : AEStronglyMeasurable f μ := by
    simpa only [hf] using hcont.comp_aestronglyMeasurable hG.aemeasurable.aestronglyMeasurable
  have hnull : NullMeasurableSet {ω : Ω | f ω < ε * frobNorm A * frobNorm B} μ :=
    nullMeasurableSet_lt haes.aemeasurable aemeasurable_const
  have hcompl := probReal_compl_eq_one_sub₀ (μ := μ) hnull
  rw [Set.compl_ofPred] at hcompl
  have hset : {ω : Ω | ¬ f ω < ε * frobNorm A * frobNorm B} =
      {ω : Ω | ε * frobNorm A * frobNorm B ≤ f ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_lt]
  rw [hset] at hcompl
  linarith

end NLAlib
