/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticNormalize
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticSolve
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticExecution
public import NLAlib.Eigensolvers.SpectralBisection.Schedule
public import NLAlib.Eigensolvers.SpectralBisection.Probability

/-!
# Relative-error guarantee for automatic spectral bisection

The numerical preconditions concern the five numbers selected by the actual parameter
program and local scalar, kernel and sampler contracts.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops MeasureTheory ProbabilityTheory Computation
open scoped Matrix MatrixOrder

/-- Numerical conditions on the stored inner tolerance, threshold and the two floored caps. -/
structure ScheduleAccuracy (n : ℕ) (δ p ε β l c : ℝ) : Prop where
  /-- The solver's unit-radius accuracy parameter must be positive. -/
  eps_pos : 0 < ε
  /-- Inner tolerance fits the spectral bisection analysis. -/
  eps_max : ε ≤ 2⁻¹ ^ 15
  /-- Room for the inner residual in original units. -/
  eps_request : 2 * ε ≤ δ / (20 * (√(n : ℝ) + 1))
  /-- The stored cap has enough bisection levels. -/
  depth : bisectionDepth ε ≤ ⌊l⌋₊
  /-- Positive Newton–Schulz stopping threshold. -/
  beta_pos : 0 < β
  /-- Accepted threshold for this dimension, probability and depth. -/
  beta_max : β ≤ signThresholdBound n ⌊l⌋₊ ε p
  /-- The stored Newton–Schulz cap covers the required iterations. -/
  fuel : newtonSchulzSteps (p / (12 * n * (⌊l⌋₊ : ℝ) * (⌊l⌋₊ + 1)))
    (β / (16 * n)) ≤ (⌊c⌋₊ : ℝ)

/-- Local numerical and sampler laws of the dense kernels used on the same tape. -/
structure KernelAccuracy (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (unif gauss : ℝ → ℝ) (u bound cN : ℝ) (muM muQ : ℕ → ℝ) : Prop where
  /-- Scalar, matrix and subspace laws of Shah's inner solver with absolute floor zero. -/
  accuracy : FloatMachine.IsAccurate (M.toFloatMachine id mm qr (M.uniformSample unif)
    (M.normalSample gauss)) id u 0 bound muM muQ cN
  /-- The uniform seed map is measurable. -/
  uniform_measurable : Measurable unif
  /-- The Gaussian seed map is measurable. -/
  gaussian_measurable : Measurable gauss
  /-- The possible uniform seed words form a countable set. -/
  uniform_countable : (Set.range unif).Countable
  /-- The possible Gaussian seed words form a countable set. -/
  gaussian_countable : (Set.range gauss).Countable
  /-- The multiplication error factor grows monotonically with dimension. -/
  mul_mono : Monotone muM
  /-- The QR error factor grows monotonically with dimension. -/
  qr_mono : Monotone muQ
  /-- Multiplication error factors are nonnegative. -/
  mul_zero : 0 ≤ muM 0
  /-- QR error factors are nonnegative. -/
  qr_zero : 0 ≤ muQ 0
  /-- The normal sample error constant is nonnegative. -/
  sample_nonneg : 0 ≤ cN

/-- The sample-dependent exact word reference at the two selected integer caps. -/
noncomputable def innerResult {n : ℕ} (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ))
    (qr : QRMap (ℝ × ℝ)) (B : Matrix (Fin n) (Fin n) ℂ) (ε β l c : ℝ) (τ : Tape ℝ) :=
  let X := B.map (fun z => (z.re, z.im))
  let H := tapeMachine M id mm qr n 0 τ
  eigh H ⌊c⌋₊ ⌊l⌋₊ X 1 ε β (eighSlotTree H n ⌊c⌋₊ 1 β 0 0 ⟨n, X, 1, ε, ⌊l⌋₊⟩)

/-- The nonzero branch's reference outputs satisfy the original-unit residual and basis
distortion bounds with probability at least one minus the requested failure probability. -/
theorem innerResult_success {n : ℕ} (hn : 2 ≤ n) {δ p ε β l c u z bound cN : ℝ}
    {muM muQ : ℕ → ℝ} (F : Arithmetic u) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (nonzero : A ≠ 0) (hδ : 0 < δ) (small : δ ≤ 1)
    (hp : 0 < p) (hp1 : p ≤ 1) (hu : u ≤ 1 / 8)
    (prec : u ≤ δ / (1024 * (√(n : ℝ) + 1)))
    (low : frobNorm A / 2 ≤ z) (high : z ≤ 2 * frobNorm A)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (kernel : KernelAccuracy F.machine mm qr unif gauss u bound cN muM muQ)
    (sc : ScheduleAccuracy n δ p ε β l c)
    (precision : (BisectionSchedule.mk ⌊l⌋₊ β
      (newtonSchulzSteps (p / (12 * n * (⌊l⌋₊ : ℝ) * (⌊l⌋₊ + 1))) (β / (16 * n)))).Precision
        n ε p u 0 bound cN muM muQ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    let s := F.machine.add (F.machine.add z z) (F.machine.add z z)
    let B := normalizedMatrix F.machine s A
    1 - p ≤ P.real {ω |
      let out := innerResult F.machine mm qr B ε β l c (roundTape unif gauss (ideal ω))
      IsApproxDiagonalization A (decodeMatrix id out.1) (fun i => F.machine.mul (out.2 i) s)
        (δ * specNorm A) (δ / 3)} := by
  let s := F.machine.add (F.machine.add z z) (F.machine.add z z)
  let B := normalizedMatrix F.machine s A
  let X := B.map (fun z => (z.re, z.im))
  have hX : decodeMatrix id X = B := by ext i j : 1; rfl
  have hf : 0 < frobNorm A := lt_of_lt_of_le
    (lt_of_le_of_ne (specNorm_nonneg A) (Ne.symm fun hz => nonzero (specNorm_eq_zero_iff.mp hz)))
    (specNorm_le_frobNorm A)
  have hl : 9 * frobNorm A / 8 ≤ s := radius_lower F (by linarith) hf.le low
  have hs : 0 < s := by linarith
  have hB : B.IsHermitian := normalizedMatrix_hermitian F hs hA
  have rad : specNorm B ≤ 1 := normalizedMatrix_radius F hs hu A hl
  obtain ⟨sign, stop, deflate, floor0, floor, range⟩ := precision
  let out := fun ω => innerResult F.machine mm qr B ε β l c (roundTape unif gauss (ideal ω))
  let good := {ω | IsApproxDiagonalization B (decodeMatrix id (out ω).1) (out ω).2 (2*ε) (ε/3)}
  have fail : P.real goodᶜ ≤ p := by
    have h := measureReal_not_isApproxDiagonalization_tapeMachine_le F.machine id mm qr unif gauss
      kernel.accuracy kernel.uniform_measurable kernel.gaussian_measurable kernel.uniform_countable
      kernel.gaussian_countable kernel.mul_mono kernel.qr_mono kernel.mul_zero kernel.qr_zero
      kernel.sample_nonneg (by omega : 1 ≤ n) X (hX ▸ hB) 1 ε β
      (by simpa only [hX, id_eq] using rad) (by norm_num) sc.eps_pos sc.eps_max hp hp1 ⌊l⌋₊
      sc.depth sc.beta_pos sc.beta_max rfl sign stop deflate ⌊c⌋₊ sc.fuel floor0
      (by simpa using floor) (by simpa using range) tape streams 0
    change P.real {ω | ¬ IsApproxDiagonalization B (decodeMatrix id (out ω).1)
      (out ω).2 (2*ε) (ε/3)} ≤ p
    simp only [hX, id_eq, mul_one] at h
    dsimp only [out, innerResult]
    exact h
  have : IsProbabilityMeasure P := tape.isProbabilityMeasure
  have prob := measureReal_union_le (μ := P) good goodᶜ
  rw [Set.union_compl_self, probReal_univ] at prob
  apply le_trans (show 1 - p ≤ P.real good by linarith)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hw
  change IsApproxDiagonalization B (decodeMatrix id (out ω).1) (out ω).2 (2 * ε) (ε / 3) at hw
  have hε := sc.eps_pos
  have hsmall := sc.eps_max
  norm_num at hsmall
  have htol := (le_div_iff₀ (show 0 < 20 * (√(n : ℝ) + 1) by positivity)).mp sc.eps_request
  exact transfer_relative F nonzero hu hδ small low high prec sc.eps_request (by linarith)
    (by positivity) (by nlinarith [mul_nonneg hε.le (Real.sqrt_nonneg (n : ℝ))]) hw

/-- The five deterministic schedule words produced by the actual parameter instructions.
The statement applies to every tape and all operand stores in the driver's schedule frame. -/
def ScheduleWrites (I : Interp DenseOp ScalarIndex.Queries ℝ) (n a b : ℕ)
    (δ p ε β l c : ℝ) : Prop :=
  ∀ (τ : Tape ℝ) (t : Mem ℝ), t.store.length = 10 → t.store.get 1 0 = some δ →
    t.store.get 2 0 = some p → 3 ≤ t.store.len 8 → 2 ≤ t.store.len 9 →
    Writes .total I τ schedule
      (Env.frame [n, 32 * (n + a + b + 16)] [(1, 0), (2, 0), (8, 0), (9, 0), (9, 1)])
      (Store.inBlock 8 0 3 ⊔ Store.inBlock 9 0 2)
      (fun v => v.store.readBlock 8 0 3 = some [1, ε, β] ∧
        v.store.readBlock 9 0 2 = some [l, c] ∧ v.pos = t.pos) t

/-- Full nonzero execution returns the reference eigenvectors and the rounded scaled
eigenvalues on the same tape, provided the deterministic schedule fits its index budgets. -/
theorem exec_reference {u : ℝ} (F : Arithmetic u) {a b n : ℕ} {δ p ε β l c : ℝ}
    (A : Matrix (Fin n) (Fin n) ℂ) (τ : Tape ℝ)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    {I : Interp DenseOp ScalarIndex.Queries ℝ} {R : ResourceModel DenseOp ScalarIndex.Queries}
    (ht : dense.wellTyped R (fun _ => .cell) = true)
    (hS : IsScalar F.machine I) (hC : IsCmp id I) (hL : DimensionLiterals F.machine I)
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm I) (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr I)
    (hQ : IndexQueries id I) (hSample : IsSample I)
    (lit : IsExactNatLit id F.machine (max n 4))
    (nz : FrobeniusScaling.normWord F.machine A ≠ 0)
    (par : ScheduleWrites I n a b δ p ε β l c) (fits : LimitsFit n a b l c) :
    let z := FrobeniusScaling.normWord F.machine A
    let s := F.machine.add (F.machine.add z z) (F.machine.add z z)
    let B := normalizedMatrix F.machine s A
    let out := innerResult F.machine mm qr B ε β l c τ
    ∃ st, exec dense I R (fun _ => .cell) τ ![n, a, b] (memory A δ p) = some st ∧
      automaticResult n st.mem =
        some (decodeMatrix id out.1, fun i => F.machine.mul (out.2 i) s) := by
  let z := FrobeniusScaling.normWord F.machine A
  let s := F.machine.add (F.machine.add z z) (F.machine.add z z)
  let B := normalizedMatrix F.machine s A
  let X := B.map fun y => (y.re, y.im)
  let out := innerResult F.machine mm qr B ε β l c τ
  apply exec_of_nonzero hS hC ht A (decodeMatrix id out.1) (fun i => F.machine.mul (out.2 i) s) τ nz
  intro t len hA hδ hp hz qroom eroom sroom broom proom lroom pos
  refine nonzeroBody_writes (B := B) hS len hA hδ hp hz qroom eroom sroom broom proom lroom pos
    ?_ (par τ) ?_
  · intro t' hA' hs' room
    simpa only [Nat.mul_assoc, Nat.zero_add] using
      normalize_writes (τ := τ) hS hC (k := (6,0)) (y := (7,0)) hA' hs'
        (by simpa only [Nat.mul_assoc, Nat.zero_add] using room) (by decide) (by decide)
  · intro t' len' pos' mat scale pars lims qroom' eroom'
    have lread := (Store.readBlock_eq_some_iff.mp lims).2 0 (by decide)
    have cread := (Store.readBlock_eq_some_iff.mp lims).2 1 (by decide)
    have solved := solveTail_writes F.machine mm qr hS hL hC hMM hQR hQ hSample
      (τ := τ) X lit (by omega) mat pars lread cread fits scale qroom' eroom'
    apply solved.mono le_rfl
    intro t'' _ ⟨report, _⟩
    simpa only [pos', X, out, innerResult] using report

/-- The parameters actually selected on a nonzero input fit the declared capacities and
the inner solver's numerical precision budget. -/
def RequestValid (I : Interp DenseOp ScalarIndex.Queries ℝ) (n a b : ℕ)
    (δ p u bound cN : ℝ) (muM muQ : ℕ → ℝ) : Prop :=
  ∃ ε β l c, ScheduleWrites I n a b δ p ε β l c ∧
    LimitsFit n a b l c ∧ ScheduleAccuracy n δ p ε β l c ∧
    (BisectionSchedule.mk ⌊l⌋₊ β
      (newtonSchulzSteps (p / (12 * n * (⌊l⌋₊ : ℝ) * (⌊l⌋₊ + 1))) (β / (16 * n)))).Precision
        n ε p u 0 bound cN muM muQ

/-- The whole counted program succeeds with probability at least one minus the requested
failure probability. The zero case bypasses parameter selection. For a nonzero input all
additional hypotheses concern deterministic schedule arithmetic and the selected kernels. -/
theorem exec_success {u : ℝ} (F : Arithmetic u) {n a b : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {δ p bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hδ : 0 < δ) (small : δ ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (normprec : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2)
    (prec : u ≤ δ / (1024 * (√(n : ℝ) + 1)))
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (kernel : KernelAccuracy F.machine mm qr unif gauss u bound cN muM muQ)
    {I : Interp DenseOp ScalarIndex.Queries ℝ} {R : ResourceModel DenseOp ScalarIndex.Queries}
    (ht : dense.wellTyped R (fun _ => .cell) = true)
    (hS : IsScalar F.machine I) (hC : IsCmp id I) (hL : DimensionLiterals F.machine I)
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm I) (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr I)
    (hQ : IndexQueries id I) (hSample : IsSample I)
    (lit : IsExactNatLit id F.machine (max n 4))
    (request : A ≠ 0 → RequestValid I n a b δ p u bound cN muM muQ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - p ≤ P.real {ω | ∃ st Q v,
      exec dense I R (fun _ => .cell) (roundTape unif gauss (ideal ω)) ![n, a, b] (memory A δ p)
        = some st ∧ automaticResult n st.mem = some (Q, v) ∧
          IsApproxDiagonalization A Q v (δ * specNorm A) (δ / 3)} := by
  classical
  by_cases zero : A = 0
  · subst A
    have one : F.machine.lit 1 = 1 := by simpa using lit 1 (by omega)
    have : IsProbabilityMeasure P := tape.isProbabilityMeasure
    apply le_trans (b := P.real Set.univ)
    · rw [probReal_univ]; linarith
    · refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω _
      obtain ⟨st, run, report, _⟩ := zero_exec F (a := a) (b := b) δ p
        (roundTape unif gauss (ideal ω)) I R ht hS hC one normprec
      refine ⟨st, 1, 0, run, report, ?_⟩
      have exactZero : IsApproxDiagonalization (0 : Matrix (Fin n) (Fin n) ℂ) 1 0 0 0 := by
        constructor <;> simp
      exact exactZero.mono (by simp) le_rfl (by linarith) (by linarith)
  · obtain ⟨ε, β, l, c, par, fits, sc, precision⟩ := request zero
    have boundZ := normWord_bounds F hS A normprec
    have hf := lt_of_lt_of_le
      (lt_of_le_of_ne (specNorm_nonneg A) (Ne.symm fun hz => zero (specNorm_eq_zero_iff.mp hz)))
      (specNorm_le_frobNorm A)
    have nz : FrobeniusScaling.normWord F.machine A ≠ 0 := by linarith [boundZ.1]
    have hu : u ≤ 1 / 8 := by
      have h := (le_div_iff₀ (show 0 < 1024 * (√(n : ℝ) + 1) by positivity)).mp prec
      nlinarith [mul_nonneg F.nonnegative (Real.sqrt_nonneg (n : ℝ))]
    have ref := innerResult_success hn F A hA zero hδ small hp hp1 hu prec boundZ.1 boundZ.2
      mm qr unif gauss kernel sc precision tape streams
    apply ref.trans (measureReal_mono ?_ (measure_ne_top _ _))
    intro ω hw
    obtain ⟨st, run, report⟩ := exec_reference F A (roundTape unif gauss (ideal ω))
      mm qr ht hS hC hL hMM hQR hQ hSample lit nz par fits
    exact ⟨st, _, _, run, report, hw⟩

/-- Success of the supplied-kernel public entry point in original matrix units. -/
theorem runDense_success {u : ℝ} (F : Arithmetic u) {n a b : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {δ p bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hδ : 0 < δ) (small : δ ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (normprec : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2)
    (prec : u ≤ δ / (1024 * (√(n : ℝ) + 1)))
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (kernel : KernelAccuracy F.machine mm qr unif gauss u bound cN muM muQ)
    (w v : MatrixOp → List ℕ → ℕ)
    (lit : IsExactNatLit id F.machine (max n 4))
    (request : A ≠ 0 → RequestValid (denseInterp F.machine id (EntryCodec.pair ℝ) mm qr)
      n a b δ p u bound cN muM muQ)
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
  have queries : IndexQueries id I := ⟨index, index⟩
  exact exec_success F hn A hA hδ small hp hp1 normprec prec mm qr unif gauss kernel
    (dense_wellTyped w v) hS hC dims hMM hQR queries samp lit request tape streams

/-- Success of the scalar-linked public entry point under the stated accuracy laws for
its own classical multiplication and Givens QR implementations. -/
theorem run_success {u : ℝ} (F : Arithmetic u) {n a b : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {δ p bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hδ : 0 < δ) (small : δ ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (normprec : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2)
    (prec : u ≤ δ / (1024 * (√(n : ℝ) + 1)))
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (kernel : KernelAccuracy F.machine mm qr unif gauss u bound cN muM muQ)
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm ((interp F).link SpectralSubdivision.scalarTable))
    (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr ((interp F).link SpectralSubdivision.scalarTable))
    (lit : IsExactNatLit id F.machine (max n 4))
    (request : A ≠ 0 → RequestValid ((interp F).link SpectralSubdivision.scalarTable)
      n a b δ p u bound cN muM muQ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - p ≤ P.real {ω | ∃ st Q d,
      run F a b A δ p (roundTape unif gauss (ideal ω)) = some st ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (δ * specNorm A) (δ / 3)} := by
  have ⟨hS, dims, hC, queries, samp⟩ := scalar_link_laws F
  let w : MatrixOp → List ℕ → ℕ := fun _ _ => 1
  let v : MatrixOp → List ℕ → ℕ := fun _ _ => 0
  have full := exec_success F hn A hA hδ small hp hp1 normprec prec mm qr unif gauss kernel
    (dense_wellTyped w v) hS hC dims hMM hQR queries samp lit request tape streams
  apply full.trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ω ⟨st, Q, d, hr, read, good⟩
  have eq := scalar_map_mem F a b A δ p (roundTape unif gauss (ideal ω)) w v
  rw [hr, Option.map_some] at eq
  obtain ⟨out, run, state⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨out, Q, d, run, state ▸ read, good⟩

end NLAlib.SpectralBisection.RelativeAutomatic
