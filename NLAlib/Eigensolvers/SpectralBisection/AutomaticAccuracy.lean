/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.AutomaticCorrectness
public import NLAlib.Eigensolvers.SpectralBisection.ScheduleCapacity

/-!
# Accuracy of counted Hermitian diagonalization with automatic scaling

## Main results

* `NLAlib.SpectralBisection.AutomaticProfile.run_success` gives the relative error and
  success probability of the automatic Ops execution.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

/-- Under the arithmetic and sampling contracts, an automatic call with a Hermitian input,
positive relative accuracy and failure requests at most one within the model's exponent
limits, and the stated precision and range conditions, succeeds with probability at least
$1-p$. The returned basis and eigenvalues have relative residual at most $\delta$ and
basis singular values within $\delta/3$ of one. [Shah2024, Theorem 1.1] -/
theorem AutomaticProfile.run_success
    (F : AutomaticProfile)
    (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (T : ℕ → ℕ)
    {n : ℕ} (hLit : IsExactNatLit id M (max n 4)) (hn : 2 ≤ n)
    (hT : Monotone T) (hadd : ∀ i j, T i + T j ≤ T (i + j))
    (hMatrix : ∀ o ds, F.matrixWork o ds ≤ T (ds.foldr max 0))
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
    (A : StoredMatrix round n) (hA : A.decode.IsHermitian)
    {δ : ℚ} (hδ : 0 < δ) (small : δ ≤ 1)
    (normPrec : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2)
    {p : ℝ} (hp : 0 < p) (hpMax : p ≤ 1)
    (accuracyRange : ((2 : ℝ) ^ F.accuracyExponent)⁻¹ ≤ (δ : ℝ))
    (failureRange : ((2 : ℝ) ^ F.failureExponent)⁻¹ ≤ p)
    (precision : (relativeBisectionSchedule n δ p round).Precision n (bisectionTolerance n δ)
      p u floor bound cN muM muQ)
    (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (hI : let d := (relativeBisectionSchedule n δ p round).dims n
      ∀ x, (Dense.functionalModel (problem (K := ℝ) (· = d) ⟨d, rfl⟩) M id
        (EntryCodec.pair ℝ) mm qr (Dense.resources F.matrixWork F.matrixSpace)).contracts d x I)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (hTape : IsTapeLaw law P ideal)
    (hStream : ∀ dist : Computation.Dist, law (distributionStream dist) = dist.law) :
    1 - p ≤ P.real {ω | ∃ st Q v, F.run I round A δ p
      (roundTape roundUnif roundGaussian (ideal ω)) = some st ∧
      automaticResult n st.mem = some (Q, v) ∧
      IsApproxDiagonalization A.decode Q v ((δ : ℝ) * specNorm A.decode) ((δ : ℝ) / 3)} := by
  let s := relativeBisectionSchedule n δ p round
  let d := s.dims n
  let x := unitRadiusInput d A.decode (bisectionTolerance n δ) s.beta
  have ⟨hS, hL, hMM, hQR, hSample, hC, hQ⟩ :=
    Dense.laws_functionalModel M id (EntryCodec.pair ℝ) mm qr
      (Dense.resources F.matrixWork F.matrixSpace) d x I (hI x)
  let _ : Sign.HasCachedSquare mm I :=
    Sign.HasCachedSquare.ofMul ((hI x).1 (.matrix .hermitianSquare))
  have hu' : u ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) hu]
  have ⟨hDepth, hCap⟩ := relativeBisectionSchedule_dims_le
    hn accuracyRange failureRange hpMax hu' err
  have success := scheduledRelativeBisection_success M mm qr F.matrixWork F.matrixSpace T
    hLit hn hT hadd hMatrix roundUnif roundGaussian hAcc hUnif hGaussian hUnifRange
    hGaussianRange hMuM hMuQ hMuM0 hMuQ0 hCN round hm hu err A.decode hA hδ small normPrec
    (Or.inl A.load_decode) hp hpMax precision I hI hTape hStream
  refine success.trans (measureReal_mono ?_)
  rintro ω ⟨Q, v, ran, accurate⟩
  have heq := F.run_eq_scheduled M mm qr I round A δ p
    (roundTape roundUnif roundGaussian (ideal ω)) hS hL hC hMM hQR hQ hSample
    hLit (by omega) hp hpMax hDepth hCap
  rw [← heq] at ran
  obtain ⟨st, hst, hout⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨st, Q, v, hst, hout, accurate⟩

end NLAlib.SpectralBisection
