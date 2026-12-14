/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.Schedule

/-!
# Conservative exponent bounds for the binary bisection schedule

The binary schedule replaces a logarithm by the exponent of its positive operand plus two.
The inequalities below concern the exact values of these expressions. To transfer them to a
rounded implementation one must also bound the rounding of the operands.

## Main results

* `NLAlib.SpectralBisection.bisectionWithRadius_success_of_binarySchedule` applies the schedule
  bounds to the normalized stored-input solver.
* `NLAlib.SpectralBisection.binaryDepth_bounds` bounds the selected depth within two levels.
* `NLAlib.SpectralBisection.binaryThreshold_le` gives a safe upper bound for the sign threshold.
* `NLAlib.SpectralBisection.newtonSchulzSteps_le_binary` gives sufficient inner iteration fuel.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

/-- Binary exponent plus two, acting on the positive scalar word used by the schedule. -/
noncomputable def binaryLogUpper (x : ℝ) : ℝ := (Int.log 2 x : ℝ) + 2

private theorem log_bounds {x : ℝ} (hx : 0 < x) :
    Real.logb 2 x + 1 ≤ binaryLogUpper x ∧ binaryLogUpper x ≤ Real.logb 2 x + 2 := by
  have he : ⌊Real.logb 2 x⌋ = Int.log 2 x := Real.floor_logb_natCast (b := 2) hx.le
  unfold binaryLogUpper
  rw [← he]
  constructor
  · linarith [Int.lt_floor_add_one (Real.logb 2 x)]
  · linarith [Int.floor_le (Real.logb 2 x)]

private theorem logb_le_binary {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ binaryLogUpper x := by
  linarith [(log_bounds hx).1]

/-- Exponent plus two remains a safe logarithmic upper bound when a positive intermediate
is underestimated by up to a factor of two before exponent extraction. -/
theorem logb_le_binary_of_le_twice {x y : ℝ} (hx : 0 < x) (hxy : x ≤ 2 * y) :
    Real.logb 2 x ≤ binaryLogUpper y := by
  have hy : 0 < y := by linarith
  have h := Real.logb_le_logb_of_le one_lt_two hx hxy
  rw [Real.logb_mul (by norm_num) hy.ne', Real.logb_self_eq_one one_lt_two] at h
  linarith [(log_bounds hy).1]

private theorem ln_le_binary {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ binaryLogUpper x := by
  apply le_trans _ (logb_le_binary (zero_lt_one.trans_le hx))
  unfold Real.logb
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  simpa using mul_le_mul_of_nonneg_left
    (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)])
    (Real.log_nonneg hx)

/-- The exponent-based replacement for the root depth is sufficient and overshoots by at most
two levels, including when the reciprocal tolerance is exactly a power of two. -/
theorem binaryDepth_bounds {ε : ℝ} (hε : 0 < ε) :
    bisectionDepth ε ≤ ⌈binaryLogUpper ε⁻¹⌉₊ + 5 ∧
      ⌈binaryLogUpper ε⁻¹⌉₊ + 5 ≤ bisectionDepth ε + 2 := by
  have h := log_bounds (inv_pos.mpr hε)
  have h' : binaryLogUpper ε⁻¹ ≤ (⌈Real.logb 2 ε⁻¹⌉₊ : ℝ) + 2 :=
    h.2.trans (add_le_add (Nat.le_ceil _) le_rfl)
  have h'' : ⌈binaryLogUpper ε⁻¹⌉₊ ≤ ⌈Real.logb 2 ε⁻¹⌉₊ + 2 :=
    Nat.ceil_le.mpr (by exact_mod_cast h')
  unfold bisectionDepth
  exact ⟨Nat.add_le_add_right (Nat.ceil_mono (logb_le_binary (inv_pos.mpr hε))) _, by omega⟩

/-- Threshold before the three-quarter safety factor, using the constant three and an upper
binary exponent bound in place of the exponential and natural logarithm. -/
noncomputable def binaryThreshold (n L : ℕ) (ε p : ℝ) : ℝ :=
  ((L : ℝ) - 1) ^ 2 * ε * √p /
    (52 * (L : ℝ) ^ 2 * (2 * L - 1) *
      √(n * min (n : ℝ) (L + 1) * min (n : ℝ) 3) *
      (2 * √2 * √(n : ℝ) + √(binaryLogUpper (96 * n * min (n : ℝ) (L + 1) / p))))

/-- Inflating the two denominator factors produces a strictly positive threshold no greater
than the threshold allowed by Shah's theorem at the same depth. -/
theorem binaryThreshold_le {n L : ℕ} {ε p : ℝ} (hn : 0 < n) (hL : 2 ≤ L)
    (hε : 0 < ε) (hp : 0 < p) (hp1 : p ≤ 1) :
    0 < binaryThreshold n L ε p ∧ binaryThreshold n L ε p ≤ signThresholdBound n L ε p := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hD : 0 < 2 * (L : ℝ) - 1 := by linarith
  have hsub : 0 < (L : ℝ) - 1 := by linarith
  have hm : 1 ≤ min (n : ℝ) (L + 1) := le_min hn' (by linarith)
  have hX : 1 ≤ 96 * (n : ℝ) * min (n : ℝ) (L + 1) / p := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [mul_le_mul hn' hm zero_le_one (by positivity : 0 ≤ (n : ℝ))]
  have he : 0 < min (n : ℝ) (Real.exp 1) := lt_min (by positivity) (Real.exp_pos _)
  have h3 : 0 < min (n : ℝ) 3 := lt_min (by positivity) (by norm_num)
  have hm0 := zero_lt_one.trans_le hm
  unfold binaryThreshold signThresholdBound
  constructor
  · positivity
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
    · exact Real.exp_one_lt_three.le
    · exact ln_le_binary hX

/-- The stored threshold can tolerate a cumulative relative error of one third with
respect to the exact three-quarter target. This bounds the full computed result, including
errors in the arithmetic used to form the target. -/
theorem binaryThreshold_stored_mem {n L : ℕ} {ε p β : ℝ} (hn : 0 < n) (hL : 2 ≤ L)
    (hε : 0 < ε) (hp : 0 < p) (hp1 : p ≤ 1)
    (hβ : |β - 3 * binaryThreshold n L ε p / 4| ≤ binaryThreshold n L ε p / 4) :
    binaryThreshold n L ε p / 2 ≤ β ∧ β ≤ signThresholdBound n L ε p := by
  obtain ⟨_, hi⟩ := binaryThreshold_le hn hL hε hp hp1
  obtain ⟨lo, up⟩ := abs_le.mp hβ
  constructor <;> linarith

/-- Sufficient real inner iteration budget obtained by replacing the three base-two logs by
upper binary exponents. The initialization is at most a half and the target is below one. -/
theorem newtonSchulzSteps_le_binary {x ε : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 2)
    (hε : 0 < ε) (hε' : ε < 1) :
    newtonSchulzSteps x ε ≤ 5 / 2 + 2 * binaryLogUpper x⁻¹ +
      binaryLogUpper (binaryLogUpper ε⁻¹) := by
  have he : 0 < Real.logb 2 ε⁻¹ := Real.logb_pos one_lt_two ((one_lt_inv₀ hε).mpr hε')
  have h := logb_le_binary (inv_pos.mpr hε)
  unfold newtonSchulzSteps
  rw [abs_of_pos hx, min_eq_left hx']
  gcongr
  · exact logb_le_binary (inv_pos.mpr hx)
  · exact (Real.logb_le_logb_of_le one_lt_two he h).trans (logb_le_binary (he.trans_le h))

/-- Local error and range conditions on the binary parameter calculation. The three
logarithm operands are decoded working words. The last two inequalities allow errors in
forming the reciprocals, and the stored cap must cover the final additions and ceiling. -/
structure BinaryScheduleEvaluation (d : Fin 3 → ℕ) (ε p β : ℝ) where
  /-- Operand used to select the depth. -/
  inverseTolerance : ℝ
  /-- Operand used for the first Newton–Schulz logarithm. -/
  inverseStart : ℝ
  /-- Operand used for the inner logarithm of the double logarithm. -/
  inverseTarget : ℝ
  /-- The stored reciprocal covers at least half the exact reciprocal tolerance. -/
  depthOperand : ε⁻¹ ≤ 2 * inverseTolerance
  /-- The extracted depth includes the five extra bisection levels. -/
  depth : ⌈binaryLogUpper inverseTolerance⌉₊ + 5 ≤ d 1
  /-- Cumulative absolute error in the stored threshold relative to its exact binary formula. -/
  threshold : |β - 3 * binaryThreshold (d 0) (d 1) ε p / 4| ≤ binaryThreshold (d 0) (d 1) ε p / 4
  /-- The stored threshold is in the working range of the inner sign iteration. -/
  target : β < 16 * d 0
  /-- Reciprocal of the exact small starting argument is at most twice the stored operand. -/
  startOperand : (p / (12 * d 0 * d 1 * (d 1 + 1)))⁻¹ ≤ 2 * inverseStart
  /-- Reciprocal of the exact inner sign tolerance is at most twice its stored operand. -/
  targetOperand : (β / (16 * d 0))⁻¹ ≤ 2 * inverseTarget
  /-- The stored iteration cap covers the exponent instruction results and final additions. -/
  fuel : 5 / 2 + 2 * binaryLogUpper inverseStart +
    binaryLogUpper (binaryLogUpper inverseTarget) ≤ d 2

/-- The local operand conditions give sufficient depth, a positive admissible threshold
and enough Newton–Schulz iterations, all evaluated at the actual stored schedule. -/
theorem BinaryScheduleEvaluation.admissible {d : Fin 3 → ℕ} {ε p β : ℝ}
    (h : BinaryScheduleEvaluation d ε p β) (hn : 2 ≤ d 0)
    (hε : 0 < ε) (hp : 0 < p) (hp1 : p ≤ 1) :
    bisectionDepth ε ≤ d 1 ∧ 0 < β ∧ β ≤ signThresholdBound (d 0) (d 1) ε p ∧
    newtonSchulzSteps (p / (12 * d 0 * d 1 * (d 1 + 1))) (β / (16 * d 0)) ≤ d 2 := by
  have hL : 2 ≤ d 1 := by have := h.depth; omega
  have hb := binaryThreshold_stored_mem (by omega : 0 < d 0) hL hε hp hp1 h.threshold
  have hβ := (half_pos (binaryThreshold_le (by omega : 0 < d 0) hL hε hp hp1).1).trans_le hb.1
  refine ⟨(Nat.add_le_add_right (Nat.ceil_mono (logb_le_binary_of_le_twice
    (inv_pos.mpr hε) h.depthOperand)) _).trans h.depth, hβ, hb.2, ?_⟩
  have hn' : (2 : ℝ) ≤ d 0 := by exact_mod_cast hn
  have hL' : (2 : ℝ) ≤ d 1 := by exact_mod_cast hL
  have hn0 : 0 < (d 0 : ℝ) := by linarith
  have hL0 : 0 < (d 1 : ℝ) := by linarith
  let x : ℝ := p / (12 * d 0 * d 1 * (d 1 + 1))
  let t : ℝ := β / (16 * d 0)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : x ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 12 * d 0 * d 1 * (d 1 + 1))).mpr
    have hprod : (2 : ℝ) * 2 * 3 ≤ (d 0 : ℝ) * d 1 * (d 1 + 1) := by
      gcongr
      linarith
    linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t < 1 := (div_lt_one (by positivity)).mpr h.target
  have hlog : 0 < Real.logb 2 t⁻¹ := Real.logb_pos one_lt_two ((one_lt_inv₀ ht).mpr ht')
  have hinner := logb_le_binary_of_le_twice (inv_pos.mpr ht) h.targetOperand
  change newtonSchulzSteps x t ≤ _
  unfold newtonSchulzSteps
  rw [abs_of_pos hx, min_eq_left hx']
  apply le_trans _ h.fuel
  gcongr
  · exact logb_le_binary_of_le_twice (inv_pos.mpr hx) h.startOperand
  · exact (Real.logb_le_logb_of_le one_lt_two hlog hinner).trans
      (logb_le_binary (hlog.trans_le hinner))

/-- On the normalized stored matrix, the supplied-radius solver called with the decoded
binary schedule words satisfies Shah's backward-error and near-unitarity guarantees when the
finite schedule operand conditions and the stated precision bounds hold. -/
theorem bisectionWithRadius_success_of_binarySchedule
    (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (matrixWork matrixWorkspace : MatrixOp → List ℕ → ℕ) (T : ℕ → ℕ)
    (d : Fin 3 → ℕ) (hLit : IsExactNatLit id M (max (d 0) 4)) (hN : 2 ≤ d 0)
    (hT : Monotone T) (hadd : ∀ i j, T i + T j ≤ T (i + j))
    (hMatrix : ∀ o ds, matrixWork o ds ≤ T (ds.foldr max 0))
    (roundUnif roundGaussian : ℝ → ℝ)
    {u floor bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hAcc : FloatMachine.IsAccurate (M.toFloatMachine id mm qr (M.uniformSample roundUnif)
      (M.normalSample roundGaussian)) id u floor bound muM muQ cN)
    (hUnif : Measurable roundUnif) (hGaussian : Measurable roundGaussian)
    (hUnifRange : (Set.range roundUnif).Countable)
    (hGaussianRange : (Set.range roundGaussian).Countable)
    (hMuM : Monotone muM) (hMuQ : Monotone muQ)
    (hMuM0 : 0 ≤ muM 0) (hMuQ0 : 0 ≤ muQ 0) (hCN : 0 ≤ cN)
    (A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) (hA : A.IsHermitian)
    (radius : specNorm A ≤ 1) {ε : ℝ} (hε : 0 < ε) (small : ε ≤ 2⁻¹ ^ 15)
    {p β : ℝ} (hp : 0 < p) (hpMax : p ≤ 1)
    (schedule : BinaryScheduleEvaluation d ε p β)
    (precision : (BisectionSchedule.mk (d 1) β
      (newtonSchulzSteps (p / (12 * d 0 * d 1 * (d 1 + 1))) (β / (16 * d 0)))).Precision
      (d 0) ε p u floor bound cN muM muQ)
    (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (hI : (Dense.functionalModel (problem (K := ℝ) (· = d) ⟨d, rfl⟩) M id (EntryCodec.pair ℝ)
      mm qr (Dense.resources matrixWork matrixWorkspace)).contracts d (radiusInput d A 1 ε β) I)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (hTape : IsTapeLaw law P ideal)
    (hStream : ∀ dist : Computation.Dist, law (distributionStream dist) = dist.law) :
    1 - p ≤ P.real {ω | ∃ Q v, bisectionWithRadius d I (Dense.resources matrixWork matrixWorkspace)
      (roundTape roundUnif roundGaussian (ideal ω)) A 1 ε β = some (Q,v) ∧
      IsApproxDiagonalization A Q v (2 * ε) (ε / 3)} := by
  obtain ⟨hDepth, hβ, hMax, hFuel⟩ := schedule.admissible hN hε hp hpMax
  obtain ⟨hSign, hStop, hDeflate, hFloor0, hFloor, hBound⟩ := precision
  simpa only [mul_one] using bisectionWithRadius_success M mm qr matrixWork matrixWorkspace T
    d hLit (Nat.le_trans (Nat.le_succ 1) hN) hT hadd hMatrix roundUnif roundGaussian
    hAcc hUnif hGaussian hUnifRange
    hGaussianRange hMuM hMuQ hMuM0 hMuQ0 hCN A hA 1 zero_lt_one radius hε small hp hpMax
    hDepth hβ hMax rfl hSign hStop hDeflate hFuel hFloor0 (by simpa using hFloor)
    (by simpa using hBound) I hI hTape hStream

end NLAlib.SpectralBisection
