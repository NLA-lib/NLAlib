/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.Relative

/-!
# Automatic parameter selection for relative-error Hermitian bisection

The host driver chooses the depth, stored sign threshold and inner iteration budget before
calling `relativeBisection`. Its precomputation uses real logarithms, square roots and ceilings.
The native bisection program receives the two natural caps and the rounded threshold.

## Main results

* `NLAlib.SpectralBisection.scheduledRelativeBisection_success` gives the relative backward
  error and near-unitarity guarantees with the schedule selected by the driver.
-/

@[expose] public section
namespace NLAlib.SpectralBisection
open Ops MeasureTheory ProbabilityTheory FrobeniusScaling
open scoped Matrix MatrixOrder

/-- Admissible upper bound on the stored sign threshold at order `n`, depth `L`, tolerance
`ε` and failure probability `p` in `bisectionWithRadius_success`.
Its value is <!-- value SpectralBisection.signThresholdBound n L \varepsilon p -->
$$
(L-1)^2\varepsilon\sqrt{p}/(52L^2(2L-1)\sqrt{n\min(n,L+1)\min(n,\mathrm{e})}
(2\sqrt{2}\sqrt{n}+\sqrt{\log(96n\min(n,L+1)/p)}))
$$
[Shah2024, Section 4] -/
noncomputable def signThresholdBound (n L : ℕ) (ε p : ℝ) : ℝ :=
  ((L : ℝ) - 1) ^ 2 * ε * √p /
    (52 * (L : ℝ) ^ 2 * (2 * L - 1) *
      √(n * min (n : ℝ) (L + 1) * min (n : ℝ) (Real.exp 1)) *
      (2 * √2 * √(n : ℝ) + √(Real.log (96 * n * min (n : ℝ) (L + 1) / p))))

/-- Parameters selected by the automatic relative-error driver. [Shah2024, Section 4] -/
structure BisectionSchedule where
  /-- Number of bisection levels allowed at the root. -/
  depth : ℕ
  /-- Stored sign convergence threshold. -/
  beta : ℝ
  /-- Real Newton–Schulz budget whose natural ceiling is passed to the program. -/
  steps : ℝ

/-- Order and two natural caps passed to the native bisection program. -/
noncomputable def BisectionSchedule.dims (s : BisectionSchedule) (n : ℕ) : Fin 3 → ℕ :=
  ![n, s.depth, ⌈s.steps⌉₊]

/-- Choose the minimum admissible depth and round three quarters of the sign threshold bound.
The inner update cap is the ceiling of the Newton–Schulz budget at this stored threshold.
[Shah2024, Section 4] -/
noncomputable def relativeBisectionSchedule (n : ℕ) (δ : ℚ) (p : ℝ) (round : ℝ → ℝ) :
    BisectionSchedule :=
  let ε := bisectionTolerance n δ
  let L := bisectionDepth ε
  let β := round (3 * signThresholdBound n L ε p / 4)
  ⟨L, β, newtonSchulzSteps (p / (12 * n * L * (L + 1))) (β / (16 * n))⟩

/-- Arithmetic precision, underflow and overflow conditions of Shah's unit-radius theorem,
evaluated at the driver-selected parameters. [Shah2024, Section 4] -/
def BisectionSchedule.Precision (s : BisectionSchedule) (n : ℕ) (ε p u floor bound cN : ℝ)
    (muM muQ : ℕ → ℝ) : Prop :=
  let L : ℝ := s.depth
  let m := min (n : ℝ) (L + 1)
  let a := 4 * muM n + 10 + 10 * √(n : ℝ)
  146 * n * L * (L + 1) * a * u ≤ p * s.beta ∧
    2048 * (n + s.steps + 1) * a * u ≤ s.beta ∧
    16 * (4 * muQ n + 4 * √(n : ℝ) * (cN + 1) + 2 * muM n + 1) * u ≤ s.beta ∧
    0 ≤ floor ∧ floor * (100 * n * √(n : ℝ)) ≤ min (√(p / (8 * n * m))) ε ∧
    16 * ((2 : ℝ) + n + 2 * L + 2 * √2 * √(n : ℝ) + √(Real.log (96 * n * m / p))) ≤ bound

/-- Frobenius-scaled Hermitian bisection with internal parameter selection from the accuracy
and failure requests. The supplied rounding map stores the sign threshold and loads the input.
[Shah2024, Section 4] -/
noncomputable def scheduledRelativeBisection {n : ℕ} (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) (τ : Tape ℝ) (round : ℝ → ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) (δ : ℚ) (p : ℝ) :=
  let s := relativeBisectionSchedule n δ p round
  relativeBisection (s.dims n) I resources τ round A δ s.beta

private theorem signThresholdBound_pos {n L : ℕ} {ε p : ℝ} (hn : 0 < n) (hL : 5 ≤ L)
    (hε : 0 < ε) (hp : 0 < p) : 0 < signThresholdBound n L ε p := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL' : (5 : ℝ) ≤ L := by exact_mod_cast hL
  have hdiff : 0 < (L : ℝ) - 1 := by linarith
  have hscale : 0 < 2 * (L : ℝ) - 1 := by linarith
  have hm : 0 < min (n : ℝ) (L + 1) := lt_min hn' (by positivity)
  have hexp : 0 < min (n : ℝ) (Real.exp 1) := lt_min hn' (Real.exp_pos 1)
  unfold signThresholdBound
  positivity

/-- With relative rounding error at most one quarter, the sign threshold chosen by the
driver belongs to the upper half of the admissible interval. -/
theorem relativeBisectionSchedule_beta_mem {n : ℕ} {δ : ℚ} {p u : ℝ} {round : ℝ → ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hp : 0 < p) (hu : u ≤ 1 / 4)
    (err : ∀ y, |round y - y| ≤ u * |y|) :
    let ε := bisectionTolerance n δ
    let B := signThresholdBound n (bisectionDepth ε) ε p
    (relativeBisectionSchedule n δ p round).beta ∈ Set.Ioc (B / 2) B := by
  dsimp only
  let ε := bisectionTolerance n δ
  let B := signThresholdBound n (bisectionDepth ε) ε p
  have hε : 0 < ε := lt_min (by exact_mod_cast tolerance_pos n hδ) (by norm_num)
  have hB : 0 < B := signThresholdBound_pos hn (Nat.le_add_left 5 _) hε hp
  have he := err (3 * B / 4)
  rw [abs_of_pos (by positivity : 0 < 3 * B / 4)] at he
  have h := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right hu (by positivity)))
  change B / 2 < round (3 * B / 4) ∧ round (3 * B / 4) ≤ B
  constructor <;> linarith [h.1, h.2]

/-- For a Hermitian input of order at least two and admissible machine precision, the
automatic driver returns a relative backward error at most the requested accuracy and
singular values of its basis within one third of that accuracy of one, with probability at
least $1-p$. All bisection and sign-iteration parameters are chosen internally.
[Shah2024, Theorem 1.1] -/
theorem scheduledRelativeBisection_success
    (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (matrixWork matrixWorkspace : MatrixOp → List ℕ → ℕ) (T : ℕ → ℕ)
    {n : ℕ} (hLit : IsExactNatLit id M (max n 4)) (hn : 2 ≤ n)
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
    (round : ℝ → ℝ)
    (hm : StdModel u id M) (hu : 0 ≤ u) (err : ∀ y, |round y - y| ≤ u * |y|)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    {δ : ℚ} (hδ : 0 < δ) (small : δ ≤ 1)
    (normPrec : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2)
    (input : load round A = A ∨ ((∀ y, round (-y) = -round y) ∧ 2 * n * u ≤ (δ : ℝ) / 2))
    {p : ℝ} (hp : 0 < p) (hpMax : p ≤ 1)
    (precision : (relativeBisectionSchedule n δ p round).Precision n (bisectionTolerance n δ)
      p u floor bound cN muM muQ)
    (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (hI : let d := (relativeBisectionSchedule n δ p round).dims n
      ∀ x, (Dense.functionalModel (problem (K := ℝ) (· = d) ⟨d, rfl⟩) M id
        (EntryCodec.pair ℝ) mm qr (Dense.resources matrixWork matrixWorkspace)).contracts d x I)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (hTape : IsTapeLaw law P ideal)
    (hStream : ∀ dist : Computation.Dist, law (distributionStream dist) = dist.law) :
    1 - p ≤ P.real {ω | ∃ Q v, scheduledRelativeBisection I
      (Dense.resources matrixWork matrixWorkspace) (roundTape roundUnif roundGaussian (ideal ω))
      round A δ p = some (Q,v) ∧
      IsApproxDiagonalization A Q v ((δ : ℝ) * specNorm A) ((δ : ℝ) / 3)} := by
  let s := relativeBisectionSchedule n δ p round
  let d := s.dims n
  have hε : 0 < bisectionTolerance n δ :=
    lt_min (by exact_mod_cast tolerance_pos n hδ) (by norm_num)
  have hL : 5 ≤ s.depth := Nat.le_add_left 5 _
  have hB := signThresholdBound_pos (n := n) (by omega) hL hε hp
  have hu' : u ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) hu]
  obtain ⟨hlo, hhi⟩ := relativeBisectionSchedule_beta_mem (n := n) (by omega) hδ hp hu' err
  have hβ : 0 < s.beta := (half_pos hB).trans hlo
  obtain ⟨hSign, hStop, hDeflate, hFloorNonneg, hFloor, hBound⟩ := precision
  exact relativeBisection_success M mm qr matrixWork matrixWorkspace T d hLit
    (Nat.le_trans (Nat.le_succ 1) hn) hT hadd
    hMatrix roundUnif roundGaussian hAcc hUnif hGaussian hUnifRange hGaussianRange hMuM hMuQ
    hMuM0 hMuQ0 hCN round hm hu err A hA hδ small normPrec input hp hpMax le_rfl
    hβ hhi (steps := s.steps) rfl hSign hStop hDeflate (Nat.le_ceil _) hFloorNonneg hFloor hBound
    I hI hTape hStream

end NLAlib.SpectralBisection
