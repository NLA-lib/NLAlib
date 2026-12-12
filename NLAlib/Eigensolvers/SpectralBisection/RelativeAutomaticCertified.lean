/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticGuarantee
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticRequestExecution

/-!
# Accuracy of the complete relative-error Shah program

The numerical request domain is checked against the five words evaluated from the
actual inputs. It is shared by the supplied-kernel and scalar-linked implementations.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.run_certified`
  gives scalar solver success for a certified request.
-/
@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops MeasureTheory ProbabilityTheory Computation
open scoped Matrix MatrixOrder

/-- A numerical request is admissible when parameter evaluation succeeds, both capacities
fit, and the computed words obey the solver's schedule and precision requirements. -/
def CertifiedRequest (M : Machine ℝ) (n a b : ℕ) (δ p u bound cN : ℝ)
    (muM muQ : ℕ → ℝ) : Prop :=
  ∃ w ε β l c, Request.compute M n a b δ p = some w ∧
    w .radius = some 1 ∧ w .eps = some ε ∧ w .beta = some β ∧
    w .depth = some l ∧ w .steps = some c ∧
    LimitsFit n a b l c ∧ ScheduleAccuracy n δ p ε β l c ∧
    (BisectionSchedule.mk ⌊l⌋₊ β
      (newtonSchulzSteps (p / (12 * n * (⌊l⌋₊ : ℝ) * (⌊l⌋₊ + 1))) (β / (16 * n)))).Precision
        n ε p u 0 bound cN muM muQ

/-- The numerical request domain discharges the schedule's execution contract. -/
theorem CertifiedRequest.valid {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    {n a b : ℕ} {δ p u bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (request : CertifiedRequest M n a b δ p u bound cN muM muQ)
    (hS : IsScalar M I) (hC : IsCmp id I) (hI : DimensionLiterals M I) :
    RequestValid I n a b δ p u bound cN muM muQ := by
  obtain ⟨w, ε, β, l, c, evaluated, hr, he, hb, hl, hc, fits, schedule, precision⟩ := request
  exact ⟨ε, β, l, c, fun _ _ len hδ hp hpar hlim =>
    Request.schedule_writes hS hC hI evaluated hr he hb hl hc len hδ hp hpar hlim,
    fits, schedule, precision⟩

/-- Success of the supplied-kernel public entry point in original matrix units. -/
theorem runDense_certified {u : ℝ} (F : Arithmetic u) {n a b : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {δ p bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hδ : 0 < δ) (small : δ ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (normprec : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2)
    (prec : u ≤ δ / (1024 * (√(n : ℝ) + 1)))
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (kernel : KernelAccuracy F.machine mm qr unif gauss u bound cN muM muQ)
    (w v : MatrixOp → List ℕ → ℕ)
    (lit : IsExactNatLit id F.machine (max n 4))
    (request : A ≠ 0 → CertifiedRequest F.machine n a b δ p u bound cN muM muQ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - p ≤ P.real {ω | ∃ st Q d,
      runDense F a b mm qr w v A δ p (roundTape unif gauss (ideal ω)) = some st ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (δ * specNorm A) (δ / 3)} := by
  let I := denseInterp F.machine id (EntryCodec.pair ℝ) mm qr
  have ⟨hS, indexLit, hMM, hQR, samp, hC, index⟩ :=
    denseInterp_contracts F.machine id (EntryCodec.pair ℝ) mm qr
  have dims : DimensionLiterals F.machine I := ⟨indexLit,
    Interp.ofFns_isFn (Tst := ScalarIndex.Queries)
      (denseFunctions F.machine (EntryCodec.pair ℝ) mm qr) .total (.index .toScalar) AnyOperands⟩
  apply runDense_success F hn A hA hδ small hp hp1 normprec prec mm qr unif gauss
    kernel w v lit _ tape streams
  exact fun hnz => (request hnz).valid hS hC dims

/-- Success of the scalar-linked public entry point under the stated accuracy laws for
its own classical multiplication and Givens QR implementations. -/
theorem run_certified {u : ℝ} (F : Arithmetic u) {n a b : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {δ p bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hδ : 0 < δ) (small : δ ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (normprec : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2)
    (prec : u ≤ δ / (1024 * (√(n : ℝ) + 1)))
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (kernel : KernelAccuracy F.machine mm qr unif gauss u bound cN muM muQ)
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm ((interp F).link SpectralSubdivision.scalarTable))
    (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr ((interp F).link SpectralSubdivision.scalarTable))
    (lit : IsExactNatLit id F.machine (max n 4))
    (request : A ≠ 0 → CertifiedRequest F.machine n a b δ p u bound cN muM muQ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - p ≤ P.real {ω | ∃ st Q d,
      run F a b A δ p (roundTape unif gauss (ideal ω)) = some st ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (δ * specNorm A) (δ / 3)} := by
  have ⟨hS, dims, hC, _, _⟩ := scalar_link_laws F
  apply run_success F hn A hA hδ small hp hp1 normprec prec mm qr unif gauss
    kernel hMM hQR lit _ tape streams
  exact fun hnz => (request hnz).valid hS hC dims

end NLAlib.SpectralBisection.RelativeAutomatic
