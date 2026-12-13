/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAdaptive
public import NLAlib.Matrix.FinitePrecision.HermitianGram
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticScalarQR
public import NLAlib.Eigensolvers.SpectralSubdivision.PackedMultiplyVerified

/-!
# Accuracy of diagonalization with two internal request searches

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.adaptiveScalar_parameters` and
  `NLAlib.SpectralBisection.RelativeAutomatic.adaptiveDense_parameters` bound the probability
  of a successful return with the requested residual and basis distortion.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops MeasureTheory ProbabilityTheory Computation RectangularGivensQR
open SpectralSubdivision
open scoped Matrix MatrixOrder

/-- For a stored Hermitian matrix and two positive requests at most one, the scalar driver
computes its own capacities and returns the requested diagonalization with probability at least
$1-δ$ under its arithmetic, sampling and input-dependent precision hypotheses. -/
theorem adaptiveScalar_parameters {u : ℝ} (F : Arithmetic u) {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {ε δ bound cN : ℝ} {muM : ℕ → ℝ}
    (hε : 0 < ε) (small : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (precision : ParameterPrecision n (4 * ⌈Real.logb 2 ε⁻¹⌉₊) (4 * ⌈Real.logb 2 δ⁻¹⌉₊)
      ε δ u bound cN muM (errorCoefficient u))
    (unif gauss : ℝ → ℝ)
    (localLaws : ProductAndSamplingAccuracy F.machine (packedProductMap F.machine)
      unif gauss u bound cN muM)
    (lit : IsExactNatLit id F.machine (max n 4))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - δ ≤ P.real {ω | ∃ st Q d,
      adaptiveScalar.Executes (interp F) resources (fun _ => .cell)
        (roundTape unif gauss (ideal ω)) ![n] (memory A ε δ) (some st) ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (ε * specNorm A) (ε / 3)} := by
  obtain ⟨i, j, hi, hj, hprec⟩ := ParameterPrecision.crossings F precision hε hδ
  let inst : Has ScalarOp ScalarOperation :=
    Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance
  have scalar : IsScalar F.machine (interp F) := fun op => (scalar_link_laws F).1 op
  have hMM := linked_isMatrixMul scalar
  have good := run_parameters_givensQR F hn A hA hi.admits small hj.admits hδ1 hprec
    (packedProductMap F.machine)
    unif gauss localLaws hMM lit tape streams
  refine good.trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ω ⟨st, Q, d, hrun, decoded, accurate⟩
  have h1 : F.machine.lit 1 = 1 := by simpa using lit 1 (by omega)
  have done := adaptiveScalar_result F A hi hj h1 (roundTape unif gauss (ideal ω))
  rw [hrun, Option.map_some] at done
  exact ⟨_, Q, d, done, decoded, accurate⟩

/-- For a stored Hermitian matrix and two positive requests at most one, the supplied-kernel driver
computes its own capacities and returns the requested diagonalization with probability at least
$1-δ$ under its arithmetic, sampling and input-dependent precision hypotheses. -/
theorem adaptiveDense_parameters {u : ℝ} (F : Arithmetic u) {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {ε δ bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hε : 0 < ε) (small : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (precision : ParameterPrecision n (4 * ⌈Real.logb 2 ε⁻¹⌉₊) (4 * ⌈Real.logb 2 δ⁻¹⌉₊)
      ε δ u bound cN muM muQ)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (kernel : KernelAccuracy F.machine mm qr unif gauss u bound cN muM muQ)
    (w v : MatrixOp → List ℕ → ℕ)
    (lit : IsExactNatLit id F.machine (max n 4))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - δ ≤ P.real {ω | ∃ st Q d,
      adaptiveDense.Executes (denseInterp F.machine id (EntryCodec.pair ℝ) mm qr)
        (Dense.resources w v) (fun _ => .cell)
        (roundTape unif gauss (ideal ω)) ![n] (memory A ε δ) (some st) ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (ε * specNorm A) (ε / 3)} := by
  obtain ⟨i, j, hi, hj, hprec⟩ := ParameterPrecision.crossings F precision hε hδ
  have good := runDense_parameters F hn A hA hi.admits small hj.admits hδ1 hprec mm qr
    unif gauss kernel w v lit tape streams
  refine good.trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ω ⟨st, Q, d, hrun, decoded, accurate⟩
  have h1 : F.machine.lit 1 = 1 := by simpa using lit 1 (by omega)
  have done := adaptiveDense_result F A hi hj h1 mm qr w v (roundTape unif gauss (ideal ω))
  rw [hrun, Option.map_some] at done
  exact ⟨_, Q, d, done, decoded, accurate⟩

/-- The elementary precision bound covers both linked kernels at every admitted size. -/
private theorem scalar_kernel_budget {u : ℝ} (F : Arithmetic u) {n : ℕ} {ε δ bound cN : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hcN : 0 ≤ cN)
    (bits : 0 < u → precisionBits n ε δ (24 * ((n : ℝ) + 1) ^ 2) (48 * (n : ℝ) ^ 2) cN ≤
      Real.logb 2 u⁻¹) (range : requiredRange n ε δ ≤ bound) :
    u ≤ 1/8 ∧ ParameterPrecision n (4 * ⌈Real.logb 2 ε⁻¹⌉₊) (4 * ⌈Real.logb 2 δ⁻¹⌉₊)
      ε δ u bound cN (classicalProductCoefficient u) (errorCoefficient u) := by
  let m (k : ℕ) := 24 * ((k : ℝ) + 1)^2
  let q (k : ℕ) := 48 * (k : ℝ)^2
  have budget := ParameterPrecision.of_logRoundoff (muM := m) (muQ := q) F.nonnegative hε hδ hδ1
    (show 0 ≤ m n by dsimp [m]; positivity)
    (show 0 ≤ q n by dsimp [q]; positivity) hcN bits range
  have cap := budget.subspace
  have sub : 4 * q n * u ≤ 1 := by
    refine le_trans ?_ (cap.trans (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))
    apply mul_le_mul_of_nonneg_right _ F.nonnegative
    have hm := budget.multiplication_nonneg
    have hc := hcN
    have hq : 0 ≤ q n := by dsimp [q]; positivity
    have hr : 0 ≤ √(n : ℝ) * (cN + 1) := by positivity
    linarith
  have smallQR : (n : ℝ)^2 * (24*u) ≤ 1/2 := by dsimp [q] at sub; linarith
  have hq := errorCoefficient_le F.nonnegative smallQR
  have smallM : 32 * ((n : ℝ) + 1) * u ≤ 1 := by
    have h := budget.selection
    let S := n + 4 * ⌈Real.logb 2 ε⁻¹⌉₊ + 4 * ⌈Real.logb 2 δ⁻¹⌉₊ + 16
    have ord : (n : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast (by dsimp [S]; omega : n + 1 ≤ S)
    have leS : 32 * ((n : ℝ) + 1) ≤ 32 * (S : ℝ) + 10 := by linarith only [ord]
    exact (mul_le_mul_of_nonneg_right leS F.nonnegative).trans (h.trans (by norm_num))
  have h8 : u ≤ 1/8 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) F.nonnegative]
  have hm := classicalProductCoefficient_le F.nonnegative smallM
  let muM := classicalProductCoefficient u
  have hm' : muM n ≤ m n := hm
  have hq' : errorCoefficient u n ≤ q n := hq
  have hu : 0 ≤ u := F.nonnegative
  have precision : ParameterPrecision n _ _ ε δ u bound cN muM (errorCoefficient u) := {
    budget with
    multiplication_nonneg := classicalProductCoefficient_nonneg F.nonnegative n
    shift := by
      apply le_trans _ budget.shift
      gcongr
    iterations := by
      apply le_trans _ budget.iterations
      gcongr
    subspace := by
      apply le_trans _ budget.subspace
      gcongr }
  exact ⟨h8, precision⟩

/-- Automatic diagonalization with scalar kernels under a single log-roundoff bound. -/
theorem adaptiveScalar_logRoundoff {u : ℝ} (F : Arithmetic u) {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {ε δ bound cN : ℝ}
    (hε : 0 < ε) (small : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (unif gauss : ℝ → ℝ)
    (samples : SamplingAccuracy F.machine unif gauss u bound cN)
    (bits : 0 < u → precisionBits n ε δ (24 * ((n : ℝ) + 1) ^ 2) (48 * (n : ℝ) ^ 2) cN ≤
      Real.logb 2 u⁻¹)
    (range : requiredRange n ε δ ≤ bound)
    (lit : IsExactNatLit id F.machine (max n 4))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - δ ≤ P.real {ω | ∃ st Q d,
      adaptiveScalar.Executes (interp F) resources (fun _ => .cell)
        (roundTape unif gauss (ideal ω)) ![n] (memory A ε δ) (some st) ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (ε * specNorm A) (ε / 3)} := by
  let muM := classicalProductCoefficient u
  obtain ⟨h8, precision⟩ := scalar_kernel_budget F hε hδ hδ1 samples.sample_nonneg bits range
  have localLaws : ProductAndSamplingAccuracy F.machine (packedProductMap F.machine)
      unif gauss u bound cN muM := {
    samples with
    product := F.accurate.isMatMulErr_classical h8 bound _ _ (by
      intro l m n X Y
      apply Matrix.ext
      intro i j
      rfl)
    mul_mono := classicalProductCoefficient_mono F.nonnegative
    mul_zero := classicalProductCoefficient_nonneg F.nonnegative 0 }
  exact adaptiveScalar_parameters F hn A hA hε small hδ hδ1 precision
    unif gauss localLaws lit tape streams

/-- Automatic diagonalization with supplied kernels under a single log-roundoff bound. -/
theorem adaptiveDense_logRoundoff {u : ℝ} (F : Arithmetic u) {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {ε δ bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hε : 0 < ε) (small : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (unif gauss : ℝ → ℝ)
    (kernel : KernelAccuracy F.machine mm qr unif gauss u bound cN muM muQ)
    (w v : MatrixOp → List ℕ → ℕ)
    (bits : 0 < u → precisionBits n ε δ (muM n) (muQ n) cN ≤ Real.logb 2 u⁻¹)
    (range : requiredRange n ε δ ≤ bound)
    (lit : IsExactNatLit id F.machine (max n 4))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (tape : IsTapeLaw law P ideal)
    (streams : ∀ d : Computation.Dist, law (distributionStream d) = d.law) :
    1 - δ ≤ P.real {ω | ∃ st Q d,
      adaptiveDense.Executes (denseInterp F.machine id (EntryCodec.pair ℝ) mm qr)
        (Dense.resources w v) (fun _ => .cell)
        (roundTape unif gauss (ideal ω)) ![n] (memory A ε δ) (some st) ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (ε * specNorm A) (ε / 3)} := by
  have precision := ParameterPrecision.of_logRoundoff F.nonnegative hε hδ hδ1
    (kernel.mul_zero.trans (kernel.mul_mono (Nat.zero_le n)))
    (kernel.qr_zero.trans (kernel.qr_mono (Nat.zero_le n))) kernel.sample_nonneg bits range
  exact adaptiveDense_parameters F hn A hA hε small hδ hδ1 precision
    mm qr unif gauss kernel w v lit tape streams

/-- Automatic diagonalization with supplied matrix kernels and a coupled stored tape. -/
theorem adaptiveDense_sketchTape {u : ℝ} (F : Arithmetic u) {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {ε δ bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hε : 0 < ε) (small : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (rU : ℝ → ℝ) (hcN : 0 ≤ cN)
    (uniform : UniformSamplingAccuracy F.machine rU u)
    (kernel : SketchKernelAccuracy mm qr u bound muM muQ)
    (w v : MatrixOp → List ℕ → ℕ)
    (bits : 0 < u → precisionBits n ε δ (muM n) (muQ n) cN ≤ Real.logb 2 u⁻¹)
    (range : requiredRange n ε δ ≤ bound)
    (lit : IsExactNatLit id F.machine (max n 4))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (word : Ω → Tape ℝ)
    (law : HasSketchTapeLaw P word F.machine mm qr n rU u cN) :
    1 - δ ≤ P.real {ω | ∃ st Q d,
      adaptiveDense.Executes (denseInterp F.machine id (EntryCodec.pair ℝ) mm qr)
        (Dense.resources w v) (fun _ => .cell)
        (word ω) ![n] (memory A ε δ) (some st) ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (ε * specNorm A) (ε / 3)} := by
  have precision := ParameterPrecision.of_logRoundoff F.nonnegative hε hδ hδ1
    (kernel.mul_zero.trans (kernel.mul_mono (Nat.zero_le n)))
    (kernel.qr_zero.trans (kernel.qr_mono (Nat.zero_le n))) hcN bits range
  obtain ⟨i, j, hi, hj, hprec⟩ := ParameterPrecision.crossings F precision hε hδ
  have cert := certified_parameters F hn lit hi.admits hj.admits hδ1 hprec
  have one : F.machine.lit 1 = 1 := by simpa using lit 1 (by omega)
  let I := denseInterp F.machine id (EntryCodec.pair ℝ) mm qr
  obtain ⟨hS, indexLit, hMM, hQR, samp, hC, index⟩ :=
    denseInterp_contracts F.machine id (EntryCodec.pair ℝ) mm qr
  have dims : DimensionLiterals F.machine I := ⟨indexLit,
    Interp.ofFns_isFn (Tst := ScalarIndex.Queries)
      (denseFunctions F.machine (EntryCodec.pair ℝ) mm qr) .total (.index .toScalar) AnyOperands⟩
  have queries : IndexQueries id I := ⟨index, index⟩
  have full := exec_success_of_unitRadius F A hA hε small hδ hprec.norm hprec.scaling mm qr
    (dense_wellTyped w v) hS hC dims hMM hQR queries samp lit (fun _ => cert.valid hS hC dims)
    probReal_univ word (fun B hB rad e beta l c sc prec =>
      unitRadiusAccuracy_of_sketchTape F (by omega) B hB rad hδ hδ1 mm qr rU one hcN uniform kernel
        sc prec word law)
  refine full.trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ω ⟨st, Q, d, hr, read, good⟩
  have done := adaptiveDense_result F A hi hj one mm qr w v (word ω)
  change runDense F _ _ mm qr w v A ε δ _ = some st at hr
  rw [hr, Option.map_some] at done
  exact ⟨_, Q, d, done, read, good⟩

/-- Automatic diagonalization with linked scalar kernels and correlated errors within sketches. -/
theorem adaptiveScalar_sketchTape {u : ℝ} (F : Arithmetic u) {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) {ε δ cN : ℝ}
    (hε : 0 < ε) (small : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (rU : ℝ → ℝ) (hcN : 0 ≤ cN)
    (uniform : UniformSamplingAccuracy F.machine rU u)
    (bits : 0 < u → precisionBits n ε δ (24 * ((n : ℝ) + 1) ^ 2) (48 * (n : ℝ) ^ 2) cN ≤
      Real.logb 2 u⁻¹)
    (lit : IsExactNatLit id F.machine (max n 4))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (word : Ω → Tape ℝ)
    (law : HasSketchTapeLaw P word F.machine (packedProductMap F.machine)
      (GivensQR.wordMap F.machine) n rU u cN) :
    1 - δ ≤ P.real {ω | ∃ st Q d,
      adaptiveScalar.Executes (interp F) resources (fun _ => .cell)
        (word ω) ![n] (memory A ε δ) (some st) ∧
        automaticResult n st.mem = some (Q, d) ∧
        IsApproxDiagonalization A Q d (ε * specNorm A) (ε / 3)} := by
  let bound := requiredRange n ε δ
  obtain ⟨h8, precision⟩ := scalar_kernel_budget F (bound := bound) hε hδ hδ1 hcN bits le_rfl
  obtain ⟨i, j, hi, hj, hprec⟩ := ParameterPrecision.crossings F precision hε hδ
  have cert := certified_parameters F hn lit hi.admits hj.admits hδ1 hprec
  have one : F.machine.lit 1 = 1 := by simpa using lit 1 (by omega)
  let mm : MatMulMap (ℝ × ℝ) := packedProductMap F.machine
  let qr : QRMap (ℝ × ℝ) := GivensQR.wordMap F.machine
  have tight : u ≤ 1 / 100 := by
    have hu := F.nonnegative
    have : 0 ≤ ((n + 2*i + 2*j + 16 : ℕ) : ℝ) * u := by positivity
    nlinarith [hprec.selection]
  have kernel : SketchKernelAccuracy mm qr u bound (classicalProductCoefficient u)
      (errorCoefficient u) := {
    product := F.accurate.isMatMulErr_classical h8 bound _ _ (by intro l m n X Y; ext i j : 1; rfl)
    fullQR := GivensQR.isQRErr F.accurate F.nonnegative tight bound
    mul_mono := classicalProductCoefficient_mono F.nonnegative
    qr_mono := errorCoefficient_mono F.nonnegative
    mul_zero := classicalProductCoefficient_nonneg F.nonnegative 0
    qr_zero := errorCoefficient_nonneg F.nonnegative 0 }
  obtain ⟨hS, dims, hC, queries, samp⟩ := scalar_link_laws F
  let inst : Has ScalarOp ScalarOperation :=
    Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance
  have scalar : IsScalar F.machine (interp F) := fun op => hS op
  have hMM := linked_isMatrixMul scalar
  have hQR := scalar_givens_call F one
  let _ := linked_hasCachedSquare_of_isMatrixMul scalar F.accurate hMM
  let w : MatrixOp → List ℕ → ℕ := fun _ _ => 1
  let v : MatrixOp → List ℕ → ℕ := fun _ _ => 0
  have full := exec_success_of_unitRadius F A hA hε small hδ hprec.norm hprec.scaling mm qr
    (dense_wellTyped w v) hS hC dims hMM hQR queries samp lit (fun _ => cert.valid hS hC dims)
    probReal_univ word (fun B hB rad e beta l c sc prec =>
      unitRadiusAccuracy_of_sketchTape F (by omega) B hB rad hδ hδ1 mm qr rU one hcN uniform kernel
        sc prec word law)
  refine full.trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ω ⟨st, Q, d, hr, read, good⟩
  have eq := scalar_map_mem F (2*i) (2*j) A ε δ (word ω) w v
  rw [hr, Option.map_some] at eq
  obtain ⟨out, run, state⟩ := Option.map_eq_some_iff.mp eq
  have done := adaptiveScalar_result F A hi hj one (word ω)
  rw [run, Option.map_some] at done
  exact ⟨_, Q, d, done, state ▸ read, good⟩

end NLAlib.SpectralBisection.RelativeAutomatic
