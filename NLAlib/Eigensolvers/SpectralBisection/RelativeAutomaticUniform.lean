/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticAdmission
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticEndpoint

/-!
# Uniform numerical requests for automatic Hermitian bisection

The admission test operates on interval endpoints determined by the public inputs and
roundoff. The same test applies to every scalar machine satisfying the model.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.run_admitted`
  gives scalar solver success under the endpoint admission test.
-/
@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops MeasureTheory ProbabilityTheory Computation
open scoped Matrix MatrixOrder

/-- Test the five endpoint registers after interval evaluation of the request. -/
def AdmittedRequest (n a b : ℕ) (δ p u bound cN : ℝ) (muM muQ : ℕ → ℝ) : Prop :=
  match Request.enclose n a b δ p u with
  | none => False
  | some out => match out .radius, out .eps, out .beta, out .depth, out .steps with
    | some r, some e, some h, some l, some c =>
      r.lo = 1 ∧ r.hi = 1 ∧ EndpointChecks n a b δ p u bound cN muM muQ
        e.lo e.hi h.lo h.hi l.lo l.hi c.lo c.hi
    | _, _, _, _, _ => False

/-- A public endpoint test certifies the same request under every admitted scalar machine. -/
theorem AdmittedRequest.certified {M : Machine ℝ} {n a b : ℕ} {δ p u bound cN : ℝ}
    {muM muQ : ℕ → ℝ} (h : AdmittedRequest n a b δ p u bound cN muM muQ)
    (hM : StdModel u id M) (hu : 0 ≤ u) (hu1 : u ≤ 1) (lit : IsExactNatLit id M (max n 4)) :
    CertifiedRequest M n a b δ p u bound cN muM muQ := by
  unfold AdmittedRequest at h
  split at h <;> try contradiction
  rename_i boxes produced
  split at h <;> try contradiction
  rename_i r e b' l c hr he hb hl hc
  obtain ⟨w,hw,env⟩ := Request.enclose_sound hM hu hu1 lit produced
  obtain ⟨R,hR,Rmem⟩ := env .radius r hr
  obtain ⟨ε,hε,emem⟩ := env .eps e he
  obtain ⟨β,hβ,bmem⟩ := env .beta b' hb
  obtain ⟨L,hL,lmem⟩ := env .depth l hl
  obtain ⟨C,hC,cmem⟩ := env .steps c hc
  have radius : R = 1 := le_antisymm (Rmem.2.trans_eq h.2.1) (h.1 ▸ Rmem.1)
  refine ⟨w,ε,β,L,C,hw,radius ▸ hR,hε,hβ,hL,hC,?_⟩
  exact h.2.2.sound emem bmem lmem cmem

/-- Success of the supplied-kernel public entry point in original matrix units. -/
theorem runDense_admitted {u : ℝ} (F : Arithmetic u) {n a b : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {δ p bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hδ : 0 < δ) (small : δ ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (normprec : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2)
    (prec : u ≤ δ / (1024 * (√(n : ℝ) + 1)))
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (kernel : KernelAccuracy F.machine mm qr unif gauss u bound cN muM muQ)
    (w v : MatrixOp → List ℕ → ℕ)
    (lit : IsExactNatLit id F.machine (max n 4))
    (request : AdmittedRequest n a b δ p u bound cN muM muQ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - p ≤ P.real {ω | ∃ st Q d,
      runDense F a b mm qr w v A δ p (roundTape unif gauss (ideal ω)) = some st ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (δ * specNorm A) (δ / 3)} := by
  have hu1 : u ≤ 1 := by
    have horder : 0 ≤ (n : ℝ) ^ 2 * u := mul_nonneg (sq_nonneg _) F.nonnegative
    nlinarith
  exact runDense_certified F hn A hA hδ small hp hp1 normprec prec mm qr unif gauss kernel w v lit
    (fun _ => request.certified F.accurate F.nonnegative hu1 lit) tape streams

/-- Success of the scalar-linked public entry point under the stated accuracy laws for
its own classical multiplication and Givens QR implementations. -/
theorem run_admitted {u : ℝ} (F : Arithmetic u) {n a b : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {δ p bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hδ : 0 < δ) (small : δ ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (normprec : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2)
    (prec : u ≤ δ / (1024 * (√(n : ℝ) + 1)))
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (kernel : KernelAccuracy F.machine mm qr unif gauss u bound cN muM muQ)
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm ((interp F).link SpectralSubdivision.scalarTable))
    (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr ((interp F).link SpectralSubdivision.scalarTable))
    (lit : IsExactNatLit id F.machine (max n 4))
    (request : AdmittedRequest n a b δ p u bound cN muM muQ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - p ≤ P.real {ω | ∃ st Q d,
      run F a b A δ p (roundTape unif gauss (ideal ω)) = some st ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (δ * specNorm A) (δ / 3)} := by
  have hu1 : u ≤ 1 := by
    have horder : 0 ≤ (n : ℝ) ^ 2 * u := mul_nonneg (sq_nonneg _) F.nonnegative
    nlinarith
  exact run_certified F hn A hA hδ small hp hp1 normprec prec mm qr unif gauss kernel hMM hQR lit
    (fun _ => request.certified F.accurate F.nonnegative hu1 lit) tape streams

end NLAlib.SpectralBisection.RelativeAutomatic
