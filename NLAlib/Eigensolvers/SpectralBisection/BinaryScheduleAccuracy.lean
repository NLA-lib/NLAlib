/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryScheduleExecution
public import NLAlib.Eigensolvers.SpectralBisection.BinaryScheduleBounds
public import NLAlib.Eigensolvers.SpectralBisection.Probability

/-!
# Accuracy of the normalized word solver at the computed binary parameters

The input to the numerical theorem is the stored matrix and the checked parameter trace.
Its local scalar inequalities inspect the deterministic setup independently of the random tape.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.ParameterTrace.failure_le` bounds the probability
  of an inaccurate normalized word result at the emitted depth, threshold and iteration cap.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms.ParameterTrace

open Ops ScalarArithmetic MeasureTheory ProbabilityTheory

variable {K : Type} {F : WordFormat K} {n : ℕ} {δ p : K}

/-- The integer dimensions read by the solve call. -/
noncomputable def dims (s : ParameterTrace F n δ p) : Fin 3 → ℕ :=
  ![n, ⌊F.decode (s.word (7, 0))⌋₊, ⌊F.decode (s.word (7, 1))⌋₊]

/-- Local enclosures on the deterministic binary setup. Scratch cells 18, 55 and 59
store the three reciprocals entering the exponent instructions. -/
structure Enclosures (s : ParameterTrace F n δ p) : Prop where
  /-- The unit radius is representable in the format. -/
  unit : F.decode (s.word (6, 0)) = 1
  /-- The stored tolerance is positive and below the theorem's smallness cutoff. -/
  tolerance : 0 < F.decode (s.word (6, 1)) ∧ F.decode (s.word (6, 1)) ≤ 2⁻¹ ^ 15
  /-- The depth reciprocal loses at most one binary exponent on rounding. -/
  depthOperand : (F.decode (s.word (6, 1)))⁻¹ ≤ 2 * F.decode (s.word (10, 18))
  /-- Converting the depth to a natural retains the five safety levels. -/
  depth : ⌈binaryLogUpper (F.decode (s.word (10, 18)))⌉₊ + 5 ≤ s.dims 1
  /-- The accumulated error in the threshold stays within its quarter-width margin. -/
  threshold : let b := binaryThreshold n (s.dims 1) (F.decode (s.word (6, 1))) (F.decode p)
    |F.decode (s.word (6, 2)) - 3 * b / 4| ≤ b / 4
  /-- The inner sign tolerance is less than one. -/
  target : F.decode (s.word (6, 2)) < 16 * n
  /-- The starting reciprocal loses at most one binary exponent. -/
  startOperand : (F.decode p / (12 * n * s.dims 1 * (s.dims 1 + 1)))⁻¹ ≤
    2 * F.decode (s.word (10, 55))
  /-- The sign tolerance reciprocal loses at most one binary exponent. -/
  targetOperand : (F.decode (s.word (6, 2)) / (16 * n))⁻¹ ≤ 2 * F.decode (s.word (10, 59))
  /-- Conversion of the final iteration cap covers the stored exponent budgets. -/
  fuel : 5 / 2 + 2 * binaryLogUpper (F.decode (s.word (10, 55))) +
    binaryLogUpper (binaryLogUpper (F.decode (s.word (10, 59)))) ≤ s.dims 2

/-- The precision requirement for Shah's normalized solve at the emitted parameters. -/
def Precision (s : ParameterTrace F n δ p) (u floor bound cN : ℝ) (muM muQ : ℕ → ℝ) : Prop :=
  let L := s.dims 1
  let β := F.decode (s.word (6, 2))
  (BisectionSchedule.mk L β (newtonSchulzSteps (F.decode p / (12 * n * L * (L + 1)))
    (β / (16 * n)))).Precision n (F.decode (s.word (6, 1))) (F.decode p) u floor bound cN muM muQ

/-- At the exact depth and cap read from the binary setup, the normalized word solver's
backward error exceeds twice the stored tolerance or its unitarity error exceeds a third
of it with probability at most the stored failure request. -/
theorem failure_le [MeasurableSpace K] [MeasurableSingletonClass K]
    (s : ParameterTrace F n δ p) (hs : s.Enclosures) (hn : 2 ≤ n)
    (hp : 0 < F.decode p) (hp1 : F.decode p ≤ 1)
    (M : Machine K) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (unif gauss : ℝ → K) {u floor bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hAcc : FloatMachine.IsAccurate (M.toFloatMachine F.decode mm qr (M.uniformSample unif)
      (M.normalSample gauss)) F.decode u floor bound muM muQ cN)
    (hUnif : Measurable unif) (hGauss : Measurable gauss)
    (hUR : (Set.range unif).Countable) (hGR : (Set.range gauss).Countable)
    (hMM : Monotone muM) (hQR : Monotone muQ) (hM0 : 0 ≤ muM 0) (hQ0 : 0 ≤ muQ 0)
    (hCN : 0 ≤ cN) (prec : s.Precision u floor bound cN muM muQ)
    (B : Matrix (Fin n) (Fin n) (K × K)) (hB : (decodeMatrix F.decode B).IsHermitian)
    (radius : specNorm (decodeMatrix F.decode B) ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {law : ℕ → Measure ℝ}
    {ideal : Ω → Tape ℝ} (hTape : IsTapeLaw law P ideal)
    (hStream : ∀ dist : Computation.Dist, law (distributionStream dist) = dist.law) (base : ℕ) :
    P.real {ω |
      let T := tapeMachine M F.decode mm qr n base (roundTape unif gauss (ideal ω))
      let R := s.word (6, 0); let ε := s.word (6, 1); let β := s.word (6, 2)
      let res := eigh T (s.dims 2) (s.dims 1) B R ε β
        (eighSlotTree T n (s.dims 2) R β 0 0 ⟨n, B, R, ε, s.dims 1⟩)
      ¬ IsApproxDiagonalization (decodeMatrix F.decode B) (decodeMatrix F.decode res.1)
        (fun i => F.decode (res.2 i)) (2 * F.decode ε) (F.decode ε / 3)} ≤ F.decode p := by
  let e : BinaryScheduleEvaluation s.dims (F.decode (s.word (6, 1))) (F.decode p)
      (F.decode (s.word (6, 2))) :=
    ⟨_, _, _, hs.depthOperand, hs.depth, hs.threshold, hs.target, hs.startOperand,
      hs.targetOperand, hs.fuel⟩
  obtain ⟨hL, hβ, hMax, hFuel⟩ := e.admissible hn hs.tolerance.1 hp hp1
  obtain ⟨hSign, hStop, hDeflate, hFloor0, hFloor, hBound⟩ := prec
  simpa only [hs.unit, mul_one] using
    measureReal_not_isApproxDiagonalization_tapeMachine_le M F.decode mm qr unif gauss
      hAcc hUnif hGauss hUR hGR hMM hQR hM0 hQ0 hCN (by omega : 1 ≤ n) B hB
      (s.word (6, 0)) (s.word (6, 1)) (s.word (6, 2)) (by rwa [hs.unit])
      (by rw [hs.unit]; exact zero_lt_one) hs.tolerance.1 hs.tolerance.2 hp hp1 (s.dims 1)
      hL hβ hMax rfl hSign hStop hDeflate (s.dims 2) hFuel hFloor0
      (by simpa [hs.unit] using hFloor) (by simpa [hs.unit] using hBound) hTape hStream base

end NLAlib.SpectralBisection.BinaryPrograms.ParameterTrace
