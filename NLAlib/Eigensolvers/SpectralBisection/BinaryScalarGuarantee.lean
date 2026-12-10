/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryPublicGuarantee
public import NLAlib.Eigensolvers.SpectralBisection.BinaryScalarReference

/-!
# Original-unit accuracy for the closed scalar Shah implementation

The counted program expands multiplication and QR into scalar arithmetic. The probability bound
requires the expanded bodies on the visited operands to agree with word kernels satisfying the
specified numerical accuracy contracts. The arithmetic domain and both body contracts are explicit.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.scalarRun_success` bounds the probability that the
  public scalar program returns a basis and eigenvalues with the requested original-unit accuracy.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic Computation MeasureTheory ProbabilityTheory

variable (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits)
local notation "K" => BinaryFloat fmt
local notation "F" => BinaryFinite.wordFormat fmt he

/-- Arithmetic range and local multiplication and QR contracts at visited operands. -/
def ScalarRange [Inhabited K] {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K))
    (δ p peak : K) (tr : ParameterTrace F n δ p) (cert : PreparationCertificate he A peak)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (τ : Tape K) : Prop :=
  PrimitiveRange.Holds (kernelReference F mm qr) τ (scalarKernelGuard F mm qr τ)
    (bisectionProgram (Op := AutomaticOp)).body
    (Env.frame [n, tr.dims 1, tr.dims 2] [(8, 0), (6, 0), (3, 0), (4, 0)])
    (solverMemory A δ p peak tr cert.prep)

/-- The stored output basis and eigenvalues of the counted public program meet the relative
request on the original Hermitian matrix, except on a set of mass at most the requested
failure probability plus the mass of violated arithmetic or expanded kernel contracts. -/
theorem scalarRun_failure_le [Inhabited K] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) (K × K)) (hA : (decodeMatrix Subtype.val A).IsHermitian)
    (δ p peak : K) (hp : 0 < p.val) (hp1 : p.val ≤ 1) (δmax : δ.val / 3 ≤ 1)
    (nz : peak.val ≠ 0) (maximum : peak.val = ‖fun i : Fin (2 * (n * n)) =>
      (vec ((EntryCodec.pair K).packFinMatrix A) i.val).val‖)
    (tr : ParameterTrace F n δ p) (hs : tr.Enclosures)
    (accuracy : (tr.word (6, 1)).val ≤ δ.val) (cert : PreparationCertificate he A peak)
    (depth : (tr.word (7, 0)).val = tr.dims 1) (steps : (tr.word (7, 1)).val = tr.dims 2)
    (capD : tr.dims 1 ≤ n + SampledBinary.requestExponent F + 20)
    (capS : let k := SampledBinary.requestExponent F; tr.dims 2 ≤ 8 * k + 16 * n + 4 * k + 200)
    (headroom : 4 * (2 : ℝ) ^ cert.e ≤ fmt.maxFinite)
    (budget : let u := (2 : ℝ)⁻¹ ^ fmt.mantissaBits
      let floor := (2 : ℝ) ^ fmt.minExponent / 2
      let a := specNorm (decodeMatrix Subtype.val A)
      (6 * √(n : ℝ) * a) * (2 * n * (2 * u + floor) + 2 * (tr.word (6, 1)).val + 8 * u) +
        2 * floor ≤ δ.val * a)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (unif gauss : ℝ → K) {u floor bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hAcc : FloatMachine.IsAccurate ((F).machine.toFloatMachine (F).decode mm qr
      ((F).machine.uniformSample unif) ((F).machine.normalSample gauss))
      (F).decode u floor bound muM muQ cN)
    (hUnif : Measurable unif) (hGauss : Measurable gauss)
    (hMM : Monotone muM) (hQR : Monotone muQ) (hM0 : 0 ≤ muM 0) (hQ0 : 0 ≤ muQ 0)
    (hCN : 0 ≤ cN) (prec : tr.Precision u floor bound cN muM muQ)
    (lit : IsExactNatLit (F).decode (F).machine (max n 4))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {law : ℕ → Measure ℝ}
    {ideal : Ω → Tape ℝ} (hTape : IsTapeLaw law P ideal)
    (hStream : ∀ dist : Computation.Dist, law (distributionStream dist) = dist.law) :
    let tape := fun ω => roundTape unif gauss (ideal ω)
    P.real {ω | ¬ ∃ st, run F A δ p (tape ω) = some st ∧
      StoresApproxDiagonalization (F).decode A (δ.val * specNorm (decodeMatrix (F).decode A))
        (δ.val / 3) (3, 0) (4, 0) st.mem} ≤
      p.val + P.real {ω | ¬ ScalarRange fmt he A δ p peak tr cert mm qr (tape ω)} := by
  apply wordResult_failure_le fmt he hn A hA δ p peak hp hp1 δmax tr hs accuracy cert headroom
    budget mm qr unif gauss hAcc hUnif hGauss hMM hQR hM0 hQ0 hCN prec
    (run F A δ p) St.mem (ScalarRange fmt he A δ p peak tr cert mm qr)
    _ hTape hStream
  intro τ safe w
  dsimp only
  intro output
  obtain ⟨len, pos, qcap, wcap, matrix, params, _⟩ := solverMemory_reads A δ p peak tr cert.prep
  rw [cert.packed] at matrix
  have solve := scalarSolve_writes F mm qr cert.B τ (L := tr.dims 1) (fuel := tr.dims 2)
    (a := (8, 0)) (par := (6, 0)) (u := (3, 0)) (dv := (4, 0))
    lit (by simp [Mem.Live]; omega) matrix params (by simp [Mem.Room, qcap, wcap])
    (by disjoint) safe
  have inner := solve.mono le_rfl (fun s _ h => And.intro h.2 h.1)
  obtain ⟨st, ran, basis, vals, _⟩ := scalarNonzeroResult F
    Subtype.val_injective A δ p peak tr cert.prep nz maximum τ depth steps capD capS
    (cert.norm_eval _ _ (normScalar_guarded F) τ) inner output
  refine ⟨st, ran, storesResult_iff_readBlocks.mpr ?_⟩
  change st.mem.store.readBlock 3 0 (2 * (n * n)) =
    some ((EntryCodec.pair K).packFinMatrix (tr.wordResult (F).machine mm qr cert.B 0 τ).1) at basis
  simp [resultOperands, resultLengths, Mem.readBlocks, basis, vals]

/-- Checked scalar arithmetic and agreement of each visited expanded matrix kernel with its
reference word map, for the parameters and normalization computed from the public inputs. -/
def ScalarInputContract [Inhabited K] {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) (δ p : K)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (τ : Tape K) : Prop :=
  ∀ (tr : ParameterTrace F n δ p), ParameterTrace.compute F n δ p = some tr →
    ∀ peak : K, peak.val = packedMagnitude fmt A →
      ∀ cert : PreparationCertificate he A peak, ScalarRange fmt he A δ p peak tr cert mm qr τ

/-- On an input with a nonzero packed component, the counted scalar implementation
returns the requested relative residual and near-unitarity bounds with probability at least
one minus the stored failure request. Input precision, headroom, both numerical kernel
contracts and the domains of the checked scalar operations are explicit. -/
theorem scalarRun_nonzero_success [Inhabited K] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) (K × K)) (hA : (decodeMatrix Subtype.val A).IsHermitian)
    (δ p : K) (hp : 0 < p.val) (hp1 : p.val ≤ 1) (δmax : δ.val / 3 ≤ 1)
    (nonzero : 0 < packedMagnitude fmt A) (prep : PreparationLimits fmt n (packedMagnitude fmt A))
    (room : 24 * √(n : ℝ) * specNorm (decodeMatrix Subtype.val A) ≤ fmt.maxFinite)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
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
    (range : ∀ᵐ ω ∂P, ScalarInputContract fmt he A δ p mm qr (roundTape unif gauss (ideal ω))) :
    1 - p.val ≤ P.real {ω | ∃ st,
      run F A δ p (roundTape unif gauss (ideal ω)) = some st ∧
      StoresApproxDiagonalization Subtype.val A (δ.val * specNorm (decodeMatrix Subtype.val A))
        (δ.val / 3) (3, 0) (4, 0) st.mem} := by
  obtain ⟨tr, fromInput, enclosures, prec, tol, dep, cap, capacities, budget⟩ := requests
  obtain ⟨_, _, _, _, peak, _, maximum⟩ := scan_input F (SampledBinary.interp F) id rfl
    A δ p (fun _ _ => (F).zero)
  change peak.val = packedMagnitude fmt A at maximum
  have nz : 0 < peak.val := maximum ▸ nonzero
  obtain ⟨cert⟩ := exists_preparation fmt he (by omega : 0 < n) A peak nz maximum (maximum ▸ prep)
  have headroom : 4 * (2 : ℝ) ^ cert.e ≤ fmt.maxFinite := by
    linarith only [room, cert.scale]
  let tape := fun ω => roundTape unif gauss (ideal ω)
  have safe : ∀ᵐ ω ∂P, ScalarRange fmt he A δ p peak tr cert mm qr (tape ω) :=
    range.mono (fun _ h => h tr fromInput peak maximum cert)
  have zero : P.real {ω | ¬ ScalarRange fmt he A δ p peak tr cert mm qr (tape ω)} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).2 (ae_iff.mp safe)
  have fail := scalarRun_failure_le fmt he hn A hA δ p peak hp hp1 δmax nz.ne' maximum tr
    enclosures tol cert dep cap capacities.1 capacities.2 headroom budget mm qr
    unif gauss hAcc hUnif hGauss hMM hQR hM0 hQ0 hCN prec lit hTape hStream
  let E := {ω | ∃ st, run F A δ p (tape ω) = some st ∧
    StoresApproxDiagonalization Subtype.val A (δ.val * specNorm (decodeMatrix Subtype.val A))
      (δ.val / 3) (3, 0) (4, 0) st.mem}
  change P.real Eᶜ ≤ p.val + P.real {ω | ¬ ScalarRange fmt he A δ p peak tr cert mm qr (tape ω)}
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
theorem scalarRun_success [Inhabited K] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) (K × K)) (hA : (decodeMatrix Subtype.val A).IsHermitian)
    (δ p : K) (hp : 0 < p.val) (hp1 : p.val ≤ 1)
    (δpos : 0 ≤ δ.val) (δmax : δ.val / 3 ≤ 1)
    (prep : 0 < packedMagnitude fmt A → PreparationLimits fmt n (packedMagnitude fmt A))
    (room : 24 * √(n : ℝ) * specNorm (decodeMatrix Subtype.val A) ≤ fmt.maxFinite)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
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
    (range : ∀ᵐ ω ∂P, ScalarInputContract fmt he A δ p mm qr (roundTape unif gauss (ideal ω))) :
    1 - p.val ≤ P.real {ω | ∃ st,
      run F A δ p (roundTape unif gauss (ideal ω)) = some st ∧
      StoresApproxDiagonalization Subtype.val A (δ.val * specNorm (decodeMatrix Subtype.val A))
        (δ.val / 3) (3, 0) (4, 0) st.mem} := by
  by_cases pos : 0 < packedMagnitude fmt A
  · exact scalarRun_nonzero_success fmt he hn A hA δ p hp hp1 δmax pos (prep pos) room
      mm qr unif gauss hAcc hUnif hGauss hMM hQR hM0 hQ0 hCN lit (requests pos)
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
      run_zero_exact F A zero one δ p (roundTape unif gauss (ideal ω))
    refine ⟨st, run, res, stored, correct.mono ?_ le_rfl (by linarith) δmax⟩
    exact mul_nonneg δpos (specNorm_nonneg _)

end NLAlib.SpectralBisection.BinaryPrograms
