/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticParameters

/-!
# Input-only conditions for automatic relative-error bisection

The public sufficient precision budget depends on the dimension, the requested tolerance
and failure probability, the dyadic capacity indices, and the local kernel constants.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.run_parameters`
  gives scalar solver success from the public parameter conditions.
-/
@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops MeasureTheory ProbabilityTheory Computation
open scoped Matrix MatrixOrder

/-- A sufficient precision and magnitude budget in the parameters of the public routine. -/
structure ParameterPrecision (n a b : ℕ) (δ p u bound cN : ℝ) (muM muQ : ℕ → ℝ) : Prop where
  /-- Accuracy of the Frobenius norm pass. -/
  norm : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2
  /-- Accuracy of normalization and eigenvalue rescaling. -/
  scaling : u ≤ δ / (1024 * (√(n : ℝ) + 1))
  /-- Accuracy of the bounded searches and rounded parameter selection. -/
  selection : (32 * ((n + a + b + 16 : ℕ) : ℝ) + 10) * u ≤ 1 / 64
  /-- Nonnegative matrix multiplication error coefficient at this order. -/
  multiplication_nonneg : 0 ≤ muM n
  /-- Precision required by the smallest possible stored shift probability. -/
  shift : let L : ℝ := n + a + 32
    146 * n * L * (L + 1) * (4 * muM n + 10 + 10 * √(n : ℝ)) * u ≤
      p * ((2 : ℝ) ^ (thresholdBits n a b))⁻¹
  /-- Precision required by the largest allowed iteration count. -/
  iterations : let C : ℝ := 16 * a + 32 * n + 8 * b + 512
    2048 * (n + C + 1) * (4 * muM n + 10 + 10 * √(n : ℝ)) * u ≤
      ((2 : ℝ) ^ (thresholdBits n a b))⁻¹
  /-- Accuracy of a single QR/subspace extraction step. -/
  subspace : 16 * (4 * muQ n + 4 * √(n : ℝ) * (cN + 1) + 2 * muM n + 1) * u ≤
    ((2 : ℝ) ^ (thresholdBits n a b))⁻¹
  /-- Range on which the kernel accuracy and sampling laws must hold. -/
  magnitude : let L : ℝ := n + a + 32
    16 * (2 + n + 2 * L + 2 * √2 * √(n : ℝ) + √(Real.log (96 * n * n / p))) ≤ bound

/-- Checked input precision covers every admissible internal schedule. -/
theorem ParameterPrecision.solver {n a b : ℕ} {δ p u bound cN ε β l c : ℝ}
    {muM muQ : ℕ → ℝ} (h : ParameterPrecision n a b δ p u bound cN muM muQ)
    (hn : 2 ≤ n) (hp : 0 < p) (hu : 0 ≤ u)
    (fits : LimitsFit n a b l c) (sc : ScheduleAccuracy n δ p ε β l c)
    (hβ : ((2 : ℝ) ^ (thresholdBits n a b))⁻¹ ≤ β) :
    (BisectionSchedule.mk ⌊l⌋₊ β
      (newtonSchulzSteps (p / (12 * n * (⌊l⌋₊ : ℝ) * (⌊l⌋₊ + 1))) (β / (16 * n)))).Precision
        n ε p u 0 bound cN muM muQ := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ⟨_, hdepth, _, hsteps⟩ := fits
  have L : (⌊l⌋₊ : ℝ) ≤ n + a + 32 := by exact_mod_cast hdepth
  have C : (⌊c⌋₊ : ℝ) ≤ 16 * a + 32 * n + 8 * b + 512 := by exact_mod_cast hsteps
  have hmu := h.multiplication_nonneg
  have mpos : 0 < min (n : ℝ) (⌊l⌋₊ + 1) := lt_min hn0 (by positivity)
  have logrange := Real.log_le_log
    (show 0 < 96 * (n : ℝ) * min (n : ℝ) (⌊l⌋₊ + 1) / p by positivity)
    (show 96 * (n : ℝ) * min (n : ℝ) (⌊l⌋₊ + 1) / p ≤ 96 * n * n / p by
      gcongr; exact min_le_left _ _)
  refine ⟨?_, ?_, h.subspace.trans hβ, le_rfl, ?_, ?_⟩
  · apply le_trans _ (h.shift.trans (mul_le_mul_of_nonneg_left hβ hp.le))
    dsimp only
    gcongr
  · apply le_trans _ (h.iterations.trans hβ)
    dsimp only
    gcongr
    exact sc.fuel.trans C
  · simp only [zero_mul, le_min_iff]
    exact ⟨Real.sqrt_nonneg _, sc.eps_pos.le⟩
  · apply le_trans _ h.magnitude
    dsimp only
    gcongr

/-- Dyadic input ranges and the public precision budget certify the five computed words. -/
theorem certified_parameters {n a b : ℕ} {δ p u bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (F : Arithmetic u) (hn : 2 ≤ n) (lit : IsExactNatLit id F.machine (max n 4))
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1)
    (precision : ParameterPrecision n a b δ p u bound cN muM muQ) :
    CertifiedRequest F.machine n a b δ p u bound cN muM muQ := by
  obtain ⟨w, ε, β, l, c, computed, hr, he, hb, hl, hc, fits, accuracy, low⟩ :=
    parameters F.accurate F.nonnegative lit hn hδ hp hp1 precision.selection
  exact ⟨w, ε, β, l, c, computed, hr, he, hb, hl, hc, fits, accuracy,
    precision.solver hn (lt_of_lt_of_le (by positivity) hp) F.nonnegative fits accuracy low⟩

/-- Success of the supplied-kernel public entry point in original matrix units. -/
theorem runDense_parameters {u : ℝ} (F : Arithmetic u) {n a b : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {δ p bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) (small : δ ≤ 1)
    (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1)
    (precision : ParameterPrecision n a b δ p u bound cN muM muQ)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (kernel : KernelAccuracy F.machine mm qr unif gauss u bound cN muM muQ)
    (w v : MatrixOp → List ℕ → ℕ)
    (lit : IsExactNatLit id F.machine (max n 4))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - p ≤ P.real {ω | ∃ st Q d,
      runDense F a b mm qr w v A δ p (roundTape unif gauss (ideal ω)) = some st ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (δ * specNorm A) (δ / 3)} := by
  exact runDense_certified F hn A hA (lt_of_lt_of_le (by positivity) hδ) small
    (lt_of_lt_of_le (by positivity) hp) hp1 precision.norm precision.scaling mm qr unif gauss
    kernel w v lit (fun _ => certified_parameters F hn lit hδ hp hp1 precision) tape streams

/-- Success of the scalar-linked public entry point under the stated accuracy laws for
its own classical multiplication and Givens QR implementations. -/
theorem run_parameters {u : ℝ} (F : Arithmetic u) {n a b : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {δ p bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) (small : δ ≤ 1)
    (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1)
    (precision : ParameterPrecision n a b δ p u bound cN muM muQ)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (kernel : KernelAccuracy F.machine mm qr unif gauss u bound cN muM muQ)
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm ((interp F).link SpectralSubdivision.scalarTable))
    (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr ((interp F).link SpectralSubdivision.scalarTable))
    (lit : IsExactNatLit id F.machine (max n 4))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - p ≤ P.real {ω | ∃ st Q d,
      run F a b A δ p (roundTape unif gauss (ideal ω)) = some st ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (δ * specNorm A) (δ / 3)} := by
  exact run_certified F hn A hA (lt_of_lt_of_le (by positivity) hδ) small
    (lt_of_lt_of_le (by positivity) hp) hp1 precision.norm precision.scaling mm qr unif gauss
    kernel hMM hQR lit (fun _ => certified_parameters F hn lit hδ hp hp1 precision) tape streams

/-- For every positive request, fixed capacities and nonnegative multiplication coefficient,
some positive roundoff budget satisfies the input precision tests. The range required of
the kernels and samplers is stated separately. -/
theorem exists_parameterPrecision {n a b : ℕ} {δ p bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hδ : 0 < δ) (hp : 0 < p) (hM : 0 ≤ muM n)
    (range : let L : ℝ := n + a + 32
      16 * (2 + n + 2 * L + 2 * √2 * √(n : ℝ) + √(Real.log (96 * n * n / p))) ≤ bound) :
    ∃ u₀ > 0, ∀ u, 0 ≤ u → u ≤ u₀ → ParameterPrecision n a b δ p u bound cN muM muQ := by
  let S := n + a + b + 16
  let L : ℝ := n + a + 32
  let C : ℝ := 16 * a + 32 * n + 8 * b + 512
  let g := ((2 : ℝ) ^ (thresholdBits n a b))⁻¹
  let m := 4 * muM n + 10 + 10 * √(n : ℝ)
  have hg : 0 < g := by dsimp [g]; positivity
  have small (k : ℝ) {r : ℝ} (hr : 0 < r) :
      ∃ t > 0, ∀ u, 0 ≤ u → u ≤ t → k*u ≤ r := by
    have h : 0 < |k|+1 := by positivity
    refine ⟨r / (|k|+1), div_pos hr h, fun u hu hu' => ?_⟩
    have e := (le_div_iff₀ h).mp hu'
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self k) hu]
  obtain ⟨t₁,h₁,e₁⟩ := small (2 * (n : ℝ)^2 + 2) (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨t₂,h₂,e₂⟩ := small (32 * (S:ℝ) + 10) (by norm_num : (0:ℝ) < 1/64)
  obtain ⟨t₃,h₃,e₃⟩ := small (146*n*L*(L+1)*m) (mul_pos hp hg)
  obtain ⟨t₄,h₄,e₄⟩ := small (2048*(n+C+1)*m) hg
  obtain ⟨t₅,h₅,e₅⟩ := small (16*(4*muQ n + 4*√(n:ℝ)*(cN+1) + 2*muM n + 1)) hg
  let t₀ := δ / (1024 * (√(n : ℝ) + 1))
  have h₀ : 0 < t₀ := by dsimp [t₀]; positivity
  refine ⟨min t₀ (min t₁ (min t₂ (min t₃ (min t₄ t₅)))), by positivity, ?_⟩
  intro u hu ht
  simp only [le_min_iff] at ht
  obtain ⟨b₀,b₁,b₂,b₃,b₄,b₅⟩ := ht
  exact ⟨e₁ u hu b₁,b₀,e₂ u hu b₂,hM,e₃ u hu b₃,e₄ u hu b₄,e₅ u hu b₅,range⟩

/-- The least nonnegative integer ceiling of the logarithmic precision request supplies
a sufficient capacity exponent. This is a bound for configuring the driver. -/
theorem request_dyadic_capacity {t : ℝ} (ht : 0 < t) :
    ((2 : ℝ) ^ ⌈Real.logb 2 t⁻¹⌉₊)⁻¹ ≤ t := by
  apply (inv_le_comm₀ (by positivity) ht).mpr
  rw [← Real.rpow_natCast]
  exact (Real.logb_le_iff_le_rpow one_lt_two (inv_pos.mpr ht)).mp (Nat.le_ceil _)

end NLAlib.SpectralBisection.RelativeAutomatic
