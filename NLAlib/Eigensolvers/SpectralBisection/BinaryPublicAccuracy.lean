/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryKernelAccuracy
public import NLAlib.Eigensolvers.SpectralBisection.BinaryPublicExecution
public import NLAlib.Eigensolvers.SpectralBisection.BinaryPreparationAccuracy

/-!
# Original-unit accuracy of the stored Shah kernel program

The failure event includes failure to return, failure to store both output blocks, and
violation of the relative residual or the near-unitarity bound on the original input.
All three public input buffers are the stored words of the counted program.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.kernelRun_failure_le` bounds failure of the
  nonzero-input counted solver in the supplied matrix-kernel model.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic Computation MeasureTheory ProbabilityTheory

variable (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits)
local notation "K" => BinaryFloat fmt
local notation "F" => BinaryFinite.wordFormat fmt he

/-- Local range tests for the word solver reached after the checked preparation. -/
def KernelRange [Inhabited K] {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K))
    (δ p peak : K) (tr : ParameterTrace F n δ p) (cert : PreparationCertificate he A peak)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (τ : Tape K) : Prop :=
  PrimitiveRange.Holds (kernelReference F mm qr) τ (kernelGuard F)
    (bisectionProgram (Op := AutomaticOp)).body
    (Env.frame [n, tr.dims 1, tr.dims 2] [(8, 0), (6, 0), (3, 0), (4, 0)])
    (solverMemory A δ p peak tr cert.prep)

/-- Normalized eigensolver reference at the stored parameters and actual tape offset. -/
noncomputable def ParameterTrace.wordResult {V : Type} {G : WordFormat V} {n : ℕ}
    {δ p : V} (tr : ParameterTrace G n δ p) (M : Machine V) (mm : MatMulMap (V × V))
    (qr : QRMap (V × V)) (B : Matrix (Fin n) (Fin n) (V × V)) (base : ℕ) (τ : Tape V) :=
  let R := tr.word (6, 0)
  let ε := tr.word (6, 1)
  let β := tr.word (6, 2)
  let T := tapeMachine M G.decode mm qr n base τ
  eigh T (tr.dims 2) (tr.dims 1) B R ε β
    (eighSlotTree T n (tr.dims 2) R β 0 0 ⟨n, B, R, ε, tr.dims 1⟩)

/-- The checked rescaling and Shah probability argument shared by both operation tables.
Its deterministic premise identifies the actual word blocks produced by each table. -/
theorem wordResult_failure_le [Inhabited K] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) (K × K)) (hA : (decodeMatrix Subtype.val A).IsHermitian)
    (δ p peak : K) (hp : 0 < p.val) (hp1 : p.val ≤ 1) (δmax : δ.val / 3 ≤ 1)
    (tr : ParameterTrace F n δ p) (hs : tr.Enclosures)
    (accuracy : (tr.word (6, 1)).val ≤ δ.val) (cert : PreparationCertificate he A peak)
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
    {S : Type} (execute : Tape K → Option S) (mem : S → Mem K) (inRange : Tape K → Prop)
    (emit : ∀ τ, inRange τ → ∀ w : Fin n → K,
      let result := tr.wordResult (F).machine mm qr cert.B 0 τ
      (∀ i, signedScaleWord F (result.2 i) cert.prep.exponent = some (w i)) →
      ∃ st, execute τ = some st ∧ StoresResult n 0 0 (3, 0) (4, 0) (result.1, w) (mem st).store)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {law : ℕ → Measure ℝ}
    {ideal : Ω → Tape ℝ} (hTape : IsTapeLaw law P ideal)
    (hStream : ∀ dist : Computation.Dist, law (distributionStream dist) = dist.law) :
    let tape := fun ω => roundTape unif gauss (ideal ω)
    P.real {ω | ¬ ∃ st, execute (tape ω) = some st ∧
      StoresApproxDiagonalization (F).decode A (δ.val * specNorm (decodeMatrix (F).decode A))
        (δ.val / 3) (3, 0) (4, 0) (mem st)} ≤
      p.val + P.real {ω | ¬ inRange (tape ω)} := by
  let tape := fun ω => roundTape unif gauss (ideal ω)
  let R := tr.word (6, 0)
  let ε := tr.word (6, 1)
  let β := tr.word (6, 2)
  let T := fun ω => tapeMachine (F).machine (F).decode mm qr n 0 (tape ω)
  let res := fun ω => eigh (T ω) (tr.dims 2) (tr.dims 1) cert.B R ε β
    (eighSlotTree (T ω) n (tr.dims 2) R β 0 0 ⟨n, cert.B, R, ε, tr.dims 1⟩)
  let bad := {ω | ¬ IsApproxDiagonalization (decodeMatrix (F).decode cert.B)
    (decodeMatrix (F).decode (res ω).1) (fun i => (F).decode ((res ω).2 i))
    (2 * ε.val) (ε.val / 3)}
  let failedRange := {ω | ¬ inRange (tape ω)}
  have hB : (decodeMatrix (F).decode cert.B).IsHermitian := by
    change (decodeMatrix Subtype.val cert.B).IsHermitian
    rw [cert.decoded]; exact prescaled_isHermitian F hA _
  let : Finite K := (F).finite
  have prob : P.real bad ≤ p.val := tr.failure_le hs hn hp hp1 (F).machine mm qr unif gauss hAcc
    hUnif hGauss (Set.toFinite _).countable (Set.toFinite _).countable hMM hQR hM0 hQ0 hCN prec
    cert.B hB cert.radius hTape hStream 0
  apply le_trans (b := P.real (bad ∪ failedRange))
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω failure
    by_contra outside
    have good : ω ∉ bad := fun h => outside (Or.inl h)
    have safe : ω ∉ failedRange := fun h => outside (Or.inr h)
    change ¬ ¬ _ at good safe
    have hε : 0 < ε.val := hs.tolerance.1
    have small : ε.val ≤ 2⁻¹ ^ 15 := hs.tolerance.2
    norm_num at small
    obtain ⟨w, output, certified⟩ := exists_rescaled_words fmt he (res ω).2 cert.exponent_eq
      (not_not.mp good) cert.radius (by linarith) (by linarith) (by linarith) cert.input_error
      cert.scale headroom budget
    obtain ⟨st, ran, stored⟩ := emit (tape ω) (not_not.mp safe) w output
    exact failure ⟨st, ran, ((res ω).1, w), stored,
      certified.mono le_rfl (by linarith) (by linarith) δmax⟩
  · exact (measureReal_union_le bad failedRange).trans (add_le_add_left prob _)

/-- The stored output basis and eigenvalues of the counted public program meet the relative
request on the original Hermitian matrix, except on a set of mass at most the requested
failure probability plus the mass of out-of-range arithmetic in the normalized solve. -/
theorem kernelRun_failure_le [Inhabited K] {n : ℕ} (hn : 2 ≤ n)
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
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (work space : MatrixOp → List ℕ → ℕ)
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
    P.real {ω | ¬ ∃ st, kernelRun F mm qr work space A δ p (tape ω) = some st ∧
      StoresApproxDiagonalization (F).decode A (δ.val * specNorm (decodeMatrix (F).decode A))
        (δ.val / 3) (3, 0) (4, 0) st.mem} ≤
      p.val + P.real {ω | ¬ KernelRange fmt he A δ p peak tr cert mm qr (tape ω)} := by
  apply wordResult_failure_le fmt he hn A hA δ p peak hp hp1 δmax tr hs accuracy cert headroom
    budget mm qr unif gauss hAcc hUnif hGauss hMM hQR hM0 hQ0 hCN prec
    (kernelRun F mm qr work space A δ p) St.mem (KernelRange fmt he A δ p peak tr cert mm qr)
    _ hTape hStream
  intro τ safe w
  dsimp only
  intro output
  obtain ⟨len, pos, qcap, wcap, matrix, params, _⟩ := solverMemory_reads A δ p peak tr cert.prep
  rw [cert.packed] at matrix
  have solve := kernelSolve_writes F mm qr cert.B τ (L := tr.dims 1) (fuel := tr.dims 2)
    (a := (8, 0)) (par := (6, 0)) (u := (3, 0)) (dv := (4, 0))
    lit (by simp [Mem.Live]; omega) matrix params (by simp [Mem.Room, qcap, wcap])
    (by disjoint) safe
  have inner := solve.mono le_rfl (fun s _ h => And.intro h.2 h.1)
  obtain ⟨st, ran, basis, vals, _⟩ := kernelNonzeroResult F mm qr work space
    Subtype.val_injective A δ p peak tr cert.prep nz maximum τ depth steps capD capS
    (cert.norm_eval _ _ (kernelNormScalar_guarded F mm qr) τ) inner output
  refine ⟨st, ran, storesResult_iff_readBlocks.mpr ?_⟩
  change st.mem.store.readBlock 3 0 (2 * (n * n)) =
    some ((EntryCodec.pair K).packFinMatrix (tr.wordResult (F).machine mm qr cert.B 0 τ).1) at basis
  simp [resultOperands, resultLengths, Mem.readBlocks, basis, vals]

end NLAlib.SpectralBisection.BinaryPrograms
