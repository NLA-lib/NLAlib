/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryPublicAccuracy
public import NLAlib.Eigensolvers.SpectralBisection.BinaryZeroOutput

/-!
# Success guarantee from stored inputs and the format's range

The checked scalar setup is derived from the dimension, tolerance and failure request. The
maximum and normalization trace are internal to the complete counted program. Once its visited
word arithmetic is in range almost surely, the failure allowance is the supplied request.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.kernelRun_nonzero_success` is the original-unit
  probability guarantee on the returned basis and eigenvalue word blocks.
* `NLAlib.SpectralBisection.BinaryPrograms.kernelRun_success` includes the exact zero branch.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic Computation MeasureTheory ProbabilityTheory

variable (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits)
local notation "K" => BinaryFloat fmt
local notation "F" => BinaryFinite.wordFormat fmt he

/-- Largest component magnitude among the original stored matrix entries. -/
noncomputable def packedMagnitude [Inhabited K] {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) :
    ℝ := ‖fun i : Fin (2 * (n * n)) => (vec ((EntryCodec.pair K).packFinMatrix A) i.val).val‖

/-- Checks on the scalar parameters computed by the program, the exact index capacities,
and the error budget in original matrix units. Every quantity is determined by the input
words, the finite layout, and the numerical constants for the two kernels. -/
def RequestChecks (n : ℕ) (δ p : K) (a u floor bound cN : ℝ) (muM muQ : ℕ → ℝ) : Prop :=
  ∃ tr : ParameterTrace F n δ p, ParameterTrace.compute F n δ p = some tr ∧
    tr.Enclosures ∧ tr.Precision u floor bound cN muM muQ ∧ (tr.word (6, 1)).val ≤ δ.val ∧
    (tr.word (7, 0)).val = tr.dims 1 ∧ (tr.word (7, 1)).val = tr.dims 2 ∧
    (let k := SampledBinary.requestExponent F
     tr.dims 1 ≤ n + k + 20 ∧ tr.dims 2 ≤ 8 * k + 16 * n + 4 * k + 200) ∧
    (let ur := (2 : ℝ)⁻¹ ^ fmt.mantissaBits
     let f := (2 : ℝ) ^ fmt.minExponent / 2
     (6 * √(n : ℝ) * a) * (2 * n * (2 * ur + f) + 2 * (tr.word (6, 1)).val + 8 * ur) +
       2 * f ≤ δ.val * a)

/-- Range of the scalar operations used by the normalized solve, for a given stored input
and random tape. It checks the exact targets and integer literals at the visited operands. -/
def KernelInputRange [Inhabited K] {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) (δ p : K)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (τ : Tape K) : Prop :=
  ∀ (tr : ParameterTrace F n δ p), ParameterTrace.compute F n δ p = some tr →
    ∀ peak : K, peak.val = packedMagnitude fmt A →
      ∀ cert : PreparationCertificate he A peak, KernelRange fmt he A δ p peak tr cert mm qr τ

/-- On an input with a nonzero packed component, the counted supplied-kernel implementation
returns the requested relative residual and near-unitarity bounds with probability at least
one minus the stored failure request. Input precision, headroom, both numerical kernel
contracts and the domains of the checked scalar operations are explicit. -/
theorem kernelRun_nonzero_success [Inhabited K] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) (K × K)) (hA : (decodeMatrix Subtype.val A).IsHermitian)
    (δ p : K) (hp : 0 < p.val) (hp1 : p.val ≤ 1) (δmax : δ.val / 3 ≤ 1)
    (nonzero : 0 < packedMagnitude fmt A) (prep : PreparationLimits fmt n (packedMagnitude fmt A))
    (room : 24 * √(n : ℝ) * specNorm (decodeMatrix Subtype.val A) ≤ fmt.maxFinite)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (work space : MatrixOp → List ℕ → ℕ)
    (unif gauss : ℝ → K) {u floor bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hAcc : FloatMachine.IsAccurate ((F).machine.toFloatMachine (F).decode mm qr
      ((F).machine.uniformSample unif) ((F).machine.normalSample gauss))
      (F).decode u floor bound muM muQ cN)
    (hUnif : Measurable unif) (hGauss : Measurable gauss)
    (hMM : Monotone muM) (hQR : Monotone muQ) (hM0 : 0 ≤ muM 0) (hQ0 : 0 ≤ muQ 0)
    (hCN : 0 ≤ cN) (lit : IsExactNatLit (F).decode (F).machine (max n 4))
    (requests : RequestChecks fmt he n δ p (specNorm (decodeMatrix Subtype.val A))
      u floor bound cN muM muQ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {law : ℕ → Measure ℝ}
    {ideal : Ω → Tape ℝ} (hTape : IsTapeLaw law P ideal)
    (hStream : ∀ dist : Computation.Dist, law (distributionStream dist) = dist.law)
    (range : ∀ᵐ ω ∂P, KernelInputRange fmt he A δ p mm qr (roundTape unif gauss (ideal ω))) :
    1 - p.val ≤ P.real {ω | ∃ st,
      kernelRun F mm qr work space A δ p (roundTape unif gauss (ideal ω)) = some st ∧
      StoresApproxDiagonalization Subtype.val A (δ.val * specNorm (decodeMatrix Subtype.val A))
        (δ.val / 3) (3, 0) (4, 0) st.mem} := by
  obtain ⟨tr, fromInput, enclosures, prec, tol, dep, cap, capacities, budget⟩ := requests
  obtain ⟨_, _, _, _, peak, _, maximum⟩ := scan_input F (kernelInterp F mm qr) Sum.inl rfl
    A δ p (fun _ _ => (F).zero)
  change peak.val = packedMagnitude fmt A at maximum
  have nz : 0 < peak.val := maximum ▸ nonzero
  obtain ⟨cert⟩ := exists_preparation fmt he (by omega : 0 < n) A peak nz maximum (maximum ▸ prep)
  have headroom : 4 * (2 : ℝ) ^ cert.e ≤ fmt.maxFinite := by
    linarith only [room, cert.scale]
  let tape := fun ω => roundTape unif gauss (ideal ω)
  have safe : ∀ᵐ ω ∂P, KernelRange fmt he A δ p peak tr cert mm qr (tape ω) :=
    range.mono (fun _ h => h tr fromInput peak maximum cert)
  have zero : P.real {ω | ¬ KernelRange fmt he A δ p peak tr cert mm qr (tape ω)} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).2 (ae_iff.mp safe)
  have fail := kernelRun_failure_le fmt he hn A hA δ p peak hp hp1 δmax nz.ne' maximum tr
    enclosures tol cert dep cap capacities.1 capacities.2 headroom budget mm qr work space
    unif gauss hAcc hUnif hGauss hMM hQR hM0 hQ0 hCN prec lit hTape hStream
  let E := {ω | ∃ st, kernelRun F mm qr work space A δ p (tape ω) = some st ∧
    StoresApproxDiagonalization Subtype.val A (δ.val * specNorm (decodeMatrix Subtype.val A))
      (δ.val / 3) (3, 0) (4, 0) st.mem}
  change P.real Eᶜ ≤ p.val + P.real {ω | ¬ KernelRange fmt he A δ p peak tr cert mm qr (tape ω)}
    at fail
  rw [zero, add_zero] at fail
  have := hTape.isProbabilityMeasure
  have whole := measureReal_union_le (μ := P) E Eᶜ
  rw [Set.union_compl_self, probReal_univ] at whole
  change 1 - p.val ≤ P.real E
  linarith

/-- The complete checked solver meets the requested original-unit residual and unitary
bounds with probability at least one minus the stored failure request. A zero input returns
an exact decomposition on every tape and skips parameter selection and normalization. -/
theorem kernelRun_success [Inhabited K] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) (K × K)) (hA : (decodeMatrix Subtype.val A).IsHermitian)
    (δ p : K) (hp : 0 < p.val) (hp1 : p.val ≤ 1)
    (δpos : 0 ≤ δ.val) (δmax : δ.val / 3 ≤ 1)
    (prep : 0 < packedMagnitude fmt A → PreparationLimits fmt n (packedMagnitude fmt A))
    (room : 24 * √(n : ℝ) * specNorm (decodeMatrix Subtype.val A) ≤ fmt.maxFinite)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (work space : MatrixOp → List ℕ → ℕ)
    (unif gauss : ℝ → K) {u floor bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hAcc : FloatMachine.IsAccurate ((F).machine.toFloatMachine (F).decode mm qr
      ((F).machine.uniformSample unif) ((F).machine.normalSample gauss))
      (F).decode u floor bound muM muQ cN)
    (hUnif : Measurable unif) (hGauss : Measurable gauss)
    (hMM : Monotone muM) (hQR : Monotone muQ) (hM0 : 0 ≤ muM 0) (hQ0 : 0 ≤ muQ 0)
    (hCN : 0 ≤ cN) (lit : IsExactNatLit (F).decode (F).machine (max n 4))
    (requests : 0 < packedMagnitude fmt A →
      RequestChecks fmt he n δ p (specNorm (decodeMatrix Subtype.val A))
      u floor bound cN muM muQ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {law : ℕ → Measure ℝ}
    {ideal : Ω → Tape ℝ} (hTape : IsTapeLaw law P ideal)
    (hStream : ∀ dist : Computation.Dist, law (distributionStream dist) = dist.law)
    (range : ∀ᵐ ω ∂P, KernelInputRange fmt he A δ p mm qr (roundTape unif gauss (ideal ω))) :
    1 - p.val ≤ P.real {ω | ∃ st,
      kernelRun F mm qr work space A δ p (roundTape unif gauss (ideal ω)) = some st ∧
      StoresApproxDiagonalization Subtype.val A (δ.val * specNorm (decodeMatrix Subtype.val A))
        (δ.val / 3) (3, 0) (4, 0) st.mem} := by
  by_cases pos : 0 < packedMagnitude fmt A
  · exact kernelRun_nonzero_success fmt he hn A hA δ p hp hp1 δmax pos (prep pos) room
      mm qr work space unif gauss hAcc hUnif hGauss hMM hQR hM0 hQ0 hCN lit (requests pos)
      hTape hStream range
  have peak : packedMagnitude fmt A = 0 := le_antisymm (le_of_not_gt pos) (norm_nonneg _)
  have zero : decodeMatrix (F).decode A = 0 := (packed_peak_zero_iff F A).mp peak
  have one : (1 : ℝ) ∈ Set.range (F).decode := by
    refine ⟨(F).machine.lit 1, ?_⟩
    simpa only [Nat.cast_one] using lit 1 (by omega)
  have := hTape.isProbabilityMeasure
  apply le_trans (b := P.real Set.univ)
  · rw [probReal_univ]; linarith
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω _
    obtain ⟨st, run, ⟨res, stored, correct⟩, _⟩ :=
      kernelRun_zero_exact F mm qr work space A zero one δ p (roundTape unif gauss (ideal ω))
    refine ⟨st, run, res, stored, correct.mono ?_ le_rfl (by linarith) δmax⟩
    exact mul_nonneg δpos (specNorm_nonneg _)

end NLAlib.SpectralBisection.BinaryPrograms
