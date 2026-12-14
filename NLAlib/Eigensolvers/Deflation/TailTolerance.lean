/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.Deflation.Probability

/-!
# The randomized-deflation tail at a prescribed failure probability

`NLAlib.Deflation.measureReal_not_accepts_packedGaussianTape_le_of_hasLaw_complexGaussianMatrix`
bounds the failure probability of the fixed deflation program by
$2e^{-t^2/2} + r^2\mathrm{cut}^2$ for every tail parameter $t \ge 0$ and cutoff
$\mathrm{cut} > 0$, with the same pair entering the accuracy of the stored basis through the
factor $\bar m = (\|\mathbf{S}\|_2 + 2)\|\mathbf{S}^{-1}\|_2\sqrt2(2\sqrt{d_0} + t)/\mathrm{cut}$.
This file removes the choice: at
$$t = \sqrt{2\log(4/\delta)}, \qquad \mathrm{cut} = \frac{\sqrt{\delta/2}}{r},
\qquad r = d_1,$$
the bound is *exactly* $\delta$, since $2e^{-t^2/2} = \delta/2$ and $r^2\mathrm{cut}^2 = \delta/2$.
At fixed input error $\beta$, the conditioning requirement implies
$\delta \ge 400\,(\|\mathbf{S}\|_2+2)^2\|\mathbf{S}^{-1}\|_2^2 r^2 d_0 \beta^2$.
Thus reducing $\delta$ can require a more accurate input. The underflow and range
requirements also depend on $\delta$. For rank zero, use the original bound with the
same $t$ and any positive cutoff satisfying its hypotheses. The cutoff term then vanishes.

## Main results

* `measureReal_not_accepts_packedGaussianTape_le_delta_of_hasLaw_complexGaussianMatrix`
  (the failure probability at most $\delta$ for $0 < \delta < 1$ and $d_1 > 0$).
-/

@[expose] public section

namespace NLAlib.Deflation

open Ops MeasureTheory ProbabilityTheory
open scoped Matrix

variable {K : Type} [Inhabited K]

/-- The Gaussian half of the tail: with $t = \sqrt{2\log(4/\delta)}$ and $0 < \delta < 1$,
$2e^{-t^2/2} = \delta/2$. -/
private theorem two_mul_exp_neg_sq_div_two {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    2 * Real.exp (-(√(2 * Real.log (4 / δ))) ^ 2 / 2) = δ / 2 := by
  have h4 : (1 : ℝ) < 4 / δ := by
    rw [one_lt_div hδ]
    linarith
  have hlog : 0 < Real.log (4 / δ) := Real.log_pos h4
  have harg : 0 ≤ 2 * Real.log (4 / δ) := by linarith
  rw [Real.sq_sqrt harg, show -(2 * Real.log (4 / δ)) / 2 = -Real.log (4 / δ) by ring,
    Real.exp_neg, Real.exp_log (by positivity)]
  field_simp
  norm_num

/-- The cutoff half of the tail: with $\mathrm{cut} = \sqrt{\delta/2}/r$ and $r > 0$,
$r^2\mathrm{cut}^2 = \delta/2$. -/
private theorem sq_mul_sq_div {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    r ^ 2 * (√(δ / 2) / r) ^ 2 = δ / 2 := by
  have h2 : 0 ≤ δ / 2 := by linarith
  rw [div_pow, Real.sq_sqrt h2]
  field_simp

/-- The two halves of the budget add to $\delta$. -/
private theorem two_mul_exp_add_sq_mul {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r) :
    2 * Real.exp (-(√(2 * Real.log (4 / δ))) ^ 2 / 2) + r ^ 2 * (√(δ / 2) / r) ^ 2 = δ := by
  rw [two_mul_exp_neg_sq_div_two hδ hδ1, sq_mul_sq_div hδ hr]
  ring

/-- Gaussian deflation with failure budget $0<\delta<1$. Set $n=d_0$, $0<r=d_1\le n$,
$t=\sqrt{2\log(4/\delta)}$, $x=\sqrt{\delta/2}/r$ and $g=\sqrt{2}(2\sqrt{n}+t)$.
Assume the decoded input is within spectral norm $\beta\le 1$ of
$\mathbf{U}\mathbf{S}\mathbf{V}^{\mathsf{H}}$, with orthonormal columns in $\mathbf{U}$
and $\mathbf{V}$ and invertible $\mathbf{S}$. Write
$m=(\|\mathbf{S}\|_2+2)\|\mathbf{S}^{-1}\|_2 g/x$.
Assume the dense interpreter, arithmetic, QR and normal sampler contracts, together with
$m\beta\le 1/5$, $(4\mu_Q(n)+4\sqrt{n}c_N+2\mu_M(n))u\le\beta$,
underflow floor $f$ satisfying $f\le\|\mathbf{S}\|_2 x$ and $f\sqrt{n}\le x$, and
range at least $2(\|\mathbf{S}\|_2+1)g$.

For a complex Gaussian matrix packed through the sampler, the probability of failing the
joint certificate is at most $\delta$. The same counted run must satisfy the program's word,
resource and cleanup guarantees and store a basis within $6m\beta$ of $\mathbf{U}$ up to a
unitary factor. No execution-success assumption is used.
The constants come from
`NLAlib.Deflation.measureReal_not_accepts_packedGaussianTape_le_of_hasLaw_complexGaussianMatrix`,
which uses different tail estimates from [Shah2024, Theorem 3.3]. -/
theorem measureReal_not_accepts_packedGaussianTape_le_delta_of_hasLaw_complexGaussianMatrix
    (F : FloatMachine K ℝ ℂ) (dec : K → ℝ)
    {domain : (Fin 2 → ℕ) → Prop} {admitted : ∃ d, domain d}
    (matrixWork matrixWorkspace : MatrixOp → List ℕ → ℕ)
    (M : Machine K) (hRank : ∀ d, domain d → d 1 ≤ d 0)
    {d : Fin 2 → ℕ} (hd : domain d) (input : (problem (K := K) domain admitted).Input d)
    (I : Interp DenseOp (CmpTst ⊕ IdxTst) K)
    (hI : (Dense.functionalModel (problem (K := K) domain admitted) M dec
      (EntryCodec.pair K) F.mm F.qr
      (Dense.resources matrixWork matrixWorkspace)).contracts d input I)
    {u floor range cN beta δ : ℝ} {muM muQ : ℕ → ℝ}
    (hArith : F.IsArithAccurate dec u floor range muM)
    (hQR : IsQRErr (decodeComplex dec) u floor range muQ F.qr)
    (hNormal : IsNormalSampler (decodeComplex dec) u cN floor range F.normal)
    {U V : Matrix (Fin (d 0)) (Fin (d 1)) ℂ}
    (hU : HasOrthonormalCols U) (hV : HasOrthonormalCols V)
    {S : Matrix (Fin (d 1)) (Fin (d 1)) ℂ} (hS : IsUnit S)
    {A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ} (hA : A = U * S * Vᴴ)
    (hBeta : specNorm (A - decodeMatrix dec (inputMatrix d input)) ≤ beta) (hBetaMax : beta ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hd1 : 0 < (d 1 : ℝ))
    (hCondition : (specNorm S + 2) * specNorm S⁻¹ *
        (√2 * (2 * √(d 0 : ℝ) + √(2 * Real.log (4 / δ)))) /
          (√(δ / 2) / (d 1 : ℝ)) * beta ≤ 1 / 5)
    (hPrecision : (4 * muQ (d 0) + 4 * √(d 0 : ℝ) * cN + 2 * muM (d 0)) * u ≤ beta)
    (hFloor : floor ≤ specNorm S * (√(δ / 2) / (d 1 : ℝ)))
    (hFloorN : floor * √(d 0 : ℝ) ≤ √(δ / 2) / (d 1 : ℝ))
    (hRange : 2 * (specNorm S + 1) *
      (√2 * (2 * √(d 0 : ℝ) + √(2 * Real.log (4 / δ)))) ≤ range)
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (G : Omega → Matrix (Fin (d 0)) (Fin (d 0)) ℂ)
    (hG : HasLaw G (complexGaussianMatrix (Fin (d 0)) (Fin (d 0))) P) :
    P.real {omega | ¬ (wordSpecification F.mm F.qr domain admitted
      matrixWork matrixWorkspace).Accepts (deflateAlgorithm M dec F.mm F.qr domain admitted
            matrixWork matrixWorkspace hRank).program I
          (Dense.resources matrixWork matrixWorkspace) (packedGaussianTape F.normal (G omega))
          d input
        (fun c m => (wordSpecification F.mm F.qr domain admitted
            matrixWork matrixWorkspace).good d input (packedGaussianTape F.normal (G omega)) c m ∧
          StoresApproxBasis dec U
            (6 * ((specNorm S + 2) * specNorm S⁻¹ *
              (√2 * (2 * √(d 0 : ℝ) + √(2 * Real.log (4 / δ)))) /
                (√(δ / 2) / (d 1 : ℝ))) * beta)
            (1, 0) m)} ≤ δ := by
  have ht : 0 ≤ √(2 * Real.log (4 / δ)) := Real.sqrt_nonneg _
  have hcut : 0 < √(δ / 2) / (d 1 : ℝ) :=
    div_pos (Real.sqrt_pos.2 (by linarith)) hd1
  have hbound := measureReal_not_accepts_packedGaussianTape_le_of_hasLaw_complexGaussianMatrix
    (F := F) (dec := dec) (matrixWork := matrixWork) (matrixWorkspace := matrixWorkspace)
    (M := M) (t := √(2 * Real.log (4 / δ))) (cut := √(δ / 2) / (d 1 : ℝ))
    domain admitted hRank hd input I hI hArith hQR hNormal hU hV hS hA hBeta hBetaMax
    ht hcut hCondition hPrecision hFloor hFloorN hRange P G hG
  refine hbound.trans (le_of_eq ?_)
  exact two_mul_exp_add_sq_mul hδ hδ1 hd1

end NLAlib.Deflation
