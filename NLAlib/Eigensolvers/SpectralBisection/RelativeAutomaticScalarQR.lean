/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticPublic
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticUniform
public import NLAlib.Eigensolvers.SpectralSubdivision.GivensQRVerified

/-!
# Shah diagonalization with the verified scalar Givens QR kernel

The relative scalar laws give the QR error coefficient for every rectangular call.
The remaining local numerical assumptions concern matrix products and random sampling.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.run_parameters_givensQR` discharges the QR
  hypothesis for the linked scalar program.
-/
@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops MeasureTheory ProbabilityTheory Computation RectangularGivensQR
open SpectralSubdivision
open scoped Matrix MatrixOrder

/-- Sampling assumptions shared by the scalar and supplied-kernel analyses. -/
structure SamplingAccuracy (M : Machine ℝ) (unif gauss : ℝ → ℝ)
    (u bound cN : ℝ) : Prop where
  /-- The stored uniform shift obeys its support and rounding bounds. -/
  uniform : IsUnifSampler id u 0 (M.uniformSample unif)
  /-- The stored complex Gaussian satisfies the Gaussian sampling error bound. -/
  gaussian : IsNormalSampler (decodeComplex id) u cN 0 bound (M.normalSample gauss)
  /-- Nonnegative Gaussian sampling coefficient. -/
  sample_nonneg : 0 ≤ cN
  /-- The uniform seed map is measurable. -/
  uniform_measurable : Measurable unif
  /-- The Gaussian seed map is measurable. -/
  gaussian_measurable : Measurable gauss
  /-- The uniform seed words form a countable set. -/
  uniform_countable : (Set.range unif).Countable
  /-- The Gaussian seed words form a countable set. -/
  gaussian_countable : (Set.range gauss).Countable

/-- Local matrix-product and sampling assumptions of the scalar Shah theorem. -/
structure ProductAndSamplingAccuracy (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ))
    (unif gauss : ℝ → ℝ) (u bound cN : ℝ) (muM : ℕ → ℝ) : Prop
    extends SamplingAccuracy M unif gauss u bound cN where
  /-- The implemented complex product satisfies the normwise product bound. -/
  product : IsMatMulErr (decodeComplex id) u 0 bound muM mm
  /-- The product coefficient is monotone in the call dimension. -/
  mul_mono : Monotone muM
  /-- The product coefficient at dimension zero is nonnegative. -/
  mul_zero : 0 ≤ muM 0

private theorem givens_kernel {u bound cN : ℝ} (F : Arithmetic u)
    (mm : MatMulMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ) {muM : ℕ → ℝ}
    (localLaws : ProductAndSamplingAccuracy F.machine mm unif gauss u bound cN muM)
    (one : F.machine.lit 1 = 1) (small : u ≤ 1 / 100) :
    KernelAccuracy F.machine mm (GivensQR.wordMap F.machine) unif gauss
      u bound cN muM (errorCoefficient u) where
  accuracy := {
    toIsArithAccurate := F.accurate.isArithAccurate_toFloatMachine one mm _ _ _ muM
      localLaws.product
    isQRErr := GivensQR.isQRErr F.accurate F.nonnegative small bound
    isUnifSampler := localLaws.uniform
    isNormalSampler := localLaws.gaussian }
  uniform_measurable := localLaws.uniform_measurable
  gaussian_measurable := localLaws.gaussian_measurable
  uniform_countable := localLaws.uniform_countable
  gaussian_countable := localLaws.gaussian_countable
  mul_mono := localLaws.mul_mono
  qr_mono := errorCoefficient_mono F.nonnegative
  mul_zero := localLaws.mul_zero
  qr_zero := errorCoefficient_nonneg F.nonnegative 0
  sample_nonneg := localLaws.sample_nonneg

/-- The linked scalar program calls its verified full Givens QR implementation. -/
theorem scalar_givens_call {u : ℝ} (F : Arithmetic u) (one : F.machine.lit 1 = 1) :
    IsMatrixQR (EntryCodec.pair ℝ) (GivensQR.wordMap F.machine) ((interp F).link scalarTable) := by
  have rules := scalar_link_laws F
  let inst : Has ScalarOp ScalarOperation :=
    Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance
  have scalar : IsScalar F.machine (interp F) := fun o => rules.1 o
  have cmp : IsCmp id (interp F) := rules.2.2.1
  exact FullQR.linked_isMatrixQR scalar cmp F.accurate.zero one

/-- Success of the scalar-linked relative-error routine using its verified Givens QR coefficient. -/
theorem run_parameters_givensQR {u : ℝ} (F : Arithmetic u) {n a b : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {δ p bound cN : ℝ} {muM : ℕ → ℝ}
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) (small : δ ≤ 1)
    (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1)
    (precision : ParameterPrecision n a b δ p u bound cN muM (errorCoefficient u))
    (mm : MatMulMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (localLaws : ProductAndSamplingAccuracy F.machine mm unif gauss u bound cN muM)
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm ((interp F).link scalarTable))
    (lit : IsExactNatLit id F.machine (max n 4))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - p ≤ P.real {ω | ∃ st Q d,
      run F a b A δ p (roundTape unif gauss (ideal ω)) = some st ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (δ * specNorm A) (δ / 3)} := by
  have hu := F.nonnegative
  have hm : 0 ≤ ((n + a + b + 16 : ℕ) : ℝ) * u := by positivity
  have tight : u ≤ 1 / 100 := by nlinarith [precision.selection]
  have one : F.machine.lit 1 = 1 := by simpa using lit 1 (by omega)
  have hQR := scalar_givens_call F one
  exact run_parameters F hn A hA hδ small hp hp1 precision mm _ unif gauss
    (givens_kernel F mm unif gauss localLaws one tight) hMM hQR lit tape streams

/-- The interval-admission accuracy theorem with the scalar QR law discharged. -/
theorem run_admitted_givensQR {u : ℝ} (F : Arithmetic u) {n a b : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {δ p bound cN : ℝ} {muM : ℕ → ℝ}
    (hδ : 0 < δ) (small : δ ≤ 1)
    (hp : 0 < p) (hp1 : p ≤ 1)
    (normprec : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2)
    (prec : u ≤ δ / (1024 * (√(n : ℝ) + 1)))
    (request : AdmittedRequest n a b δ p u bound cN muM (errorCoefficient u))
    (mm : MatMulMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (localLaws : ProductAndSamplingAccuracy F.machine mm unif gauss u bound cN muM)
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm ((interp F).link scalarTable))
    (lit : IsExactNatLit id F.machine (max n 4))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - p ≤ P.real {ω | ∃ st Q d,
      run F a b A δ p (roundTape unif gauss (ideal ω)) = some st ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (δ * specNorm A) (δ / 3)} := by
  have tight : u ≤ 1 / 100 := by
    have h := (le_div_iff₀ (show 0 < 1024 * (√(n : ℝ) + 1) by positivity)).mp prec
    nlinarith [mul_nonneg F.nonnegative (Real.sqrt_nonneg (n : ℝ))]
  have one : F.machine.lit 1 = 1 := by simpa using lit 1 (by omega)
  exact run_admitted F hn A hA hδ small hp hp1 normprec prec mm _ unif gauss
    (givens_kernel F mm unif gauss localLaws one tight) hMM (scalar_givens_call F one)
    lit request tape streams

end NLAlib.SpectralBisection.RelativeAutomatic
