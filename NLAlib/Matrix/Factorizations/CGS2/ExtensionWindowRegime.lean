/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.CGS2.BasisExtensionErr
public import NLAlib.Matrix.Perturbation.ExtensionWindow

/-!
# A feasible regime for the extension window of the two-pass scheme

`NLAlib.isBasisExtensionErr_of_columns` produces the rounded extension contract at the
orthogonality parameter $\mu = 4c + 8(\eta_0 + c)^2/\tau + 5E$ of two classical passes, and
`NLAlib.CGS2.cgs2ExtendRoutine_meets` verifies the routine. Both informative fields of
`NLAlib.IsBasisExtensionErr` — the residual bound and the column bound — are conditional on
`NLAlib.ExtensionWindow η₀ μ b Q`, which needs a separate budget. Since
$\mu \ge 8\eta_0^2/\tau$, the window needs
$\sqrt{3b}\cdot 8\eta_0^2/\tau \lesssim \eta_0$, so the threshold $\tau$ must be
large enough relative to $\eta_0$.

This file supplies that regime. Write $K=\sqrt{3bq}$ with $q\ge1$ the number of blocks whose columns
contribute to the defect. The two primitive budgets

* $K(4c + 5E) \le \eta_0/2$,
* $16K(\eta_0+c)^2 \le \tau\eta_0$, with $\tau > 0$,

give $K\mu\le\eta_0$ (`NLAlib.cgs2ExtendMu_mul_le`) and hence $3b\mu^2\le\eta_0^2$
(`NLAlib.three_mul_cgs2ExtendMu_sq_le`): the window's $\mu$ term fits under $\eta_0^2$, so the
residual allowance $\sqrt{\eta_0^2 - 3b\mu^2}$ is real and nonnegative. The window then holds
whenever

$$\|\mathbf{D}\|_{\mathsf{F}}^2 + 3b\mu^2 \le \eta_0^2,$$
i.e. $\|\mathbf{D}\|_{\mathsf{F}} \le \sqrt{\eta_0^2 - 3b\mu^2}$, which is
`NLAlib.extensionWindow_of_budgets`. Halving both budgets buys the explicit slack
$\tfrac{\sqrt 3}{2}\eta_0$ (`NLAlib.extensionWindow_of_half_budgets`).

`NLAlib.regime_window` uses the guaranteed allowance $\sqrt{0.7}\,\eta_0$ for
$\eta_0 = 10^{-6}$, $c = 10^{-8}$, $E = 10^{-9}$, $\tau = 10^{-3}$, $b = 10$, $K = \sqrt{30}$,
where $\mu \le 10^{-7}$ and $\|\mathbf{D}\|_{\mathsf{F}} \le \tfrac45\eta_0$
already suffices.
`NLAlib.residual_and_column_of_columns_budgets` consumes both fields of the contract produced by
`NLAlib.isBasisExtensionErr_of_columns` at those parameters.

## Main results

* `NLAlib.cgs2ExtendMu_two_pass`: the parameter of two passes as a formula.
* `NLAlib.cgs2ExtendMu_mul_le`: the primitive budgets bound `K·μ` by `η₀`.
* `NLAlib.three_mul_sq_le_of_mul_le`, `NLAlib.three_mul_cgs2ExtendMu_sq_le`: the window's `μ`
  term fits under $\eta_0^2$.
* `NLAlib.extensionWindow_of_budgets`: the budgets and a Frobenius budget give the window.
* `NLAlib.extensionWindow_of_half_budgets`: halved budgets give the slack $\sqrt{3}\eta_0/2$.
* `NLAlib.cgs2ExtendMu_le`, `NLAlib.regime_window`: the numerical regime.
* `NLAlib.residual_and_column_of_columns_budgets`: the two conditional fields, consumed.

The budgets are hypotheses: this file does not prove that the two-pass routine attains the pass
budget `hbudget` of `NLAlib.CGS2.cgs2ExtendRoutine_meets` (that is the dot and update error
analysis, already a hypothesis there). No printed source; the constants are those of
`NLAlib.isBasisExtensionErr_of_columns` and the design note
`docs/design/LowRank-BlockLanczos.md` §3.5.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

variable {n k b : ℕ} {η₀ : ℝ} {Q : Matrix (Fin n) (Fin k) ℝ}
  {W Q' W' : Matrix (Fin n) (Fin b) ℝ}
  {H : Matrix (Fin k) (Fin b) ℝ} {R : Matrix (Fin b) (Fin b) ℝ} {ν β : Fin b → ℝ}

/-! ### The orthogonality parameter of two passes -/

/-- The parameter of the two-pass scheme. At the pass coefficient $c_1 = c$ of two classical
passes, $\varepsilon_1 = 2c$ and $\varepsilon_3 = 2(\eta_0 + c)^2$, so
`cgs2ExtendMu (2c) (2(η₀+c)²) E τ = 4c + 8(η₀+c)²/τ + 5E`. -/
theorem cgs2ExtendMu_two_pass (c E τ η : ℝ) :
    cgs2ExtendMu (2 * c) (2 * (η + c) ^ 2) E τ =
      4 * c + 8 * (η + c) ^ 2 / τ + 5 * E := by
  unfold cgs2ExtendMu
  ring

/-- The `μ` budget. If the pass coefficient and the norm accuracy satisfy
$K(4c + 5E) \le \eta_0/2$ and $16K(\eta_0+c)^2 \le \tau\eta_0$ for $\tau > 0$, then
$K\mu \le \eta_0$ for $\mu = 4c + 8(\eta_0+c)^2/\tau + 5E$: the first term is half the
budget and the threshold term is the other half. -/
theorem cgs2ExtendMu_mul_le {c E τ K : ℝ} (hτ : 0 < τ)
    (h1 : K * (4 * c + 5 * E) ≤ η₀ / 2) (h2 : 16 * K * (η₀ + c) ^ 2 ≤ τ * η₀) :
    K * cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ ≤ η₀ := by
  rw [cgs2ExtendMu_two_pass]
  have h3 : 8 * K * (η₀ + c) ^ 2 / τ ≤ η₀ / 2 := by
    rw [div_le_iff₀ hτ]
    linarith
  have he : K * (4 * c + 8 * (η₀ + c) ^ 2 / τ + 5 * E) =
      K * (4 * c + 5 * E) + 8 * K * (η₀ + c) ^ 2 / τ := by ring
  rw [he]
  linarith

/-- The window's `μ` term fits under $\eta_0^2$. With `K ^ 2 = 3bq` and $1\le q$ the bound
$K\mu\le\eta_0$ gives $3b\mu^2\le(K\mu)^2/q\le\eta_0^2$. -/
theorem three_mul_sq_le_of_mul_le {q : ℕ} {K μ : ℝ} (hq : 1 ≤ q)
    (hK : K ^ 2 = 3 * (b : ℝ) * (q : ℝ)) (hK0 : 0 ≤ K) (hμ : 0 ≤ μ)
    (h : K * μ ≤ η₀) :
    3 * (b : ℝ) * μ ^ 2 ≤ η₀ ^ 2 := by
  have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq : (K * μ) ^ 2 ≤ η₀ ^ 2 := pow_le_pow_left₀ (mul_nonneg hK0 hμ) h 2
  have hKq : (K * μ) ^ 2 = 3 * (b : ℝ) * (q : ℝ) * μ ^ 2 := by rw [mul_pow, hK]
  rw [hKq] at hsq
  have hmono : 3 * (b : ℝ) * μ ^ 2 ≤ 3 * (b : ℝ) * (q : ℝ) * μ ^ 2 := by
    have hb : (0 : ℝ) ≤ 3 * (b : ℝ) * μ ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hq' hb
    nlinarith
  linarith

/-- Feasibility of the residual allowance. The primitive budgets of two classical passes put
the window's `μ` term below $\eta_0^2$, so $\eta_0^2-3b\mu^2\ge0$. -/
theorem three_mul_cgs2ExtendMu_sq_le {c E τ K : ℝ} {q : ℕ}
    (hc : 0 ≤ c) (hE : 0 ≤ E) (hτ : 0 < τ) (hK0 : 0 ≤ K)
    (hK : K ^ 2 = 3 * (b : ℝ) * (q : ℝ)) (hq : 1 ≤ q)
    (h1 : K * (4 * c + 5 * E) ≤ η₀ / 2) (h2 : 16 * K * (η₀ + c) ^ 2 ≤ τ * η₀) :
    3 * (b : ℝ) * cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ ^ 2 ≤ η₀ ^ 2 := by
  have hmul := cgs2ExtendMu_mul_le (K := K) hτ h1 h2
  have hμ0 : 0 ≤ cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ := by
    rw [cgs2ExtendMu_two_pass]
    have h3 : 0 ≤ 8 * (η₀ + c) ^ 2 / τ := div_nonneg (by positivity) hτ.le
    linarith
  exact three_mul_sq_le_of_mul_le hq hK hK0 hμ0 hmul

/-! ### The window from the budgets -/

/-- The explicit sufficient condition, in the form the budgets give. With the two primitive
budgets of the two-pass scheme, the window holds for every basis whose Gram defect on the support
is within $\sqrt{\eta_0^2-3b\mu^2}$ in the Frobenius norm.
The two budgets make the radicand nonnegative
(`NLAlib.three_mul_cgs2ExtendMu_sq_le`), so the bound is a real number and the window is
non-vacuous whenever it is positive. -/
theorem extensionWindow_of_budgets {c E τ K : ℝ} {q : ℕ}
    (hη : 0 ≤ η₀) (hc : 0 ≤ c) (hE : 0 ≤ E) (hτ : 0 < τ) (hK0 : 0 ≤ K)
    (hK : K ^ 2 = 3 * (b : ℝ) * (q : ℝ)) (hq : 1 ≤ q)
    (h1 : K * (4 * c + 5 * E) ≤ η₀ / 2) (h2 : 16 * K * (η₀ + c) ^ 2 ≤ τ * η₀)
    (hD : frobNorm (gramDefect Q) ≤
      Real.sqrt (η₀ ^ 2 - 3 * (b : ℝ) * cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ ^ 2)) :
    ExtensionWindow η₀ (cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ) b Q := by
  have hfit := three_mul_cgs2ExtendMu_sq_le hc hE hτ hK0 hK hq h1 h2
  refine extensionWindow_of_frob_le hη hD ?_
  rw [Real.sq_sqrt (by linarith)]
  linarith

/-- The slack tier. If both budgets are halved, $K\mu\le\eta_0/2$ and the window's `μ` term is at
most $\eta_0^2/4$. A Gram defect with $\|\mathbf{D}\|_{\mathsf{F}}\le(\sqrt{3}/2)\eta_0$
then fills the remaining three quarters. This
is the parametric form of a non-vacuous regime: the allowance is a fixed fraction of `η₀`
independent of the other parameters. -/
theorem extensionWindow_of_half_budgets {c E τ K : ℝ} {q : ℕ}
    (hη : 0 ≤ η₀) (hc : 0 ≤ c) (hE : 0 ≤ E) (hτ : 0 < τ) (hK0 : 0 ≤ K)
    (hK : K ^ 2 = 3 * (b : ℝ) * (q : ℝ)) (hq : 1 ≤ q)
    (h1 : K * (4 * c + 5 * E) ≤ η₀ / 4) (h2 : 16 * K * (η₀ + c) ^ 2 ≤ τ * η₀ / 2)
    (hD : frobNorm (gramDefect Q) ≤ Real.sqrt 3 / 2 * η₀) :
    ExtensionWindow η₀ (cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ) b Q := by
  have hmul : K * cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ ≤ η₀ / 2 := by
    have h3 : 8 * K * (η₀ + c) ^ 2 / τ ≤ η₀ / 4 := by
      rw [div_le_iff₀ hτ]
      linarith
    rw [cgs2ExtendMu_two_pass]
    have he : K * (4 * c + 8 * (η₀ + c) ^ 2 / τ + 5 * E) =
        K * (4 * c + 5 * E) + 8 * K * (η₀ + c) ^ 2 / τ := by ring
    rw [he]
    linarith
  have hμ0 : 0 ≤ cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ := by
    rw [cgs2ExtendMu_two_pass]
    have h3 : 0 ≤ 8 * (η₀ + c) ^ 2 / τ := div_nonneg (by positivity) hτ.le
    linarith
  have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq : (K * cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ) ^ 2 ≤ (η₀ / 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hK0 hμ0) hmul 2
  have hKq : (K * cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ) ^ 2 =
      3 * (b : ℝ) * (q : ℝ) * cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ ^ 2 := by
    rw [mul_pow, hK]
  rw [hKq] at hsq
  have hmono : 3 * (b : ℝ) * cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ ^ 2 ≤
      3 * (b : ℝ) * (q : ℝ) * cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ ^ 2 := by
    have hb : (0 : ℝ) ≤ 3 * (b : ℝ) * cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ ^ 2 := by
      positivity
    have hm := mul_le_mul_of_nonneg_left hq' hb
    nlinarith
  refine extensionWindow_of_frob_le hη hD ?_
  have h3 : (Real.sqrt 3 / 2 * η₀) ^ 2 = 3 / 4 * η₀ ^ 2 := by
    have h4 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (Real.sqrt 3 / 2 * η₀) ^ 2 = (Real.sqrt 3) ^ 2 * η₀ ^ 2 / 4 := by ring
      _ = 3 / 4 * η₀ ^ 2 := by rw [h4]; ring
  rw [h3]
  nlinarith [hsq, hmono]

/-! ### A numerical regime -/

/-- For $\eta_0=10^{-6}$, $c=10^{-8}$, $E=10^{-9}$, $\tau=10^{-3}$, $b=10$ and $q=1$,
both primitive budgets follow from $K=\sqrt{30}\le 6$. -/
theorem regime_budgets :
    Real.sqrt 30 * (4 * (1 / 10 ^ 8) + 5 * (1 / 10 ^ 9 : ℝ)) ≤ (1 / 10 ^ 6) / 2 ∧
      16 * Real.sqrt 30 * ((1 / 10 ^ 6 : ℝ) + 1 / 10 ^ 8) ^ 2 ≤ (1 / 1000) * (1 / 10 ^ 6) := by
  have h30 : Real.sqrt 30 ≤ 6 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  constructor
  · have hnn : (0 : ℝ) ≤ 4 * (1 / 10 ^ 8) + 5 * (1 / 10 ^ 9) := by norm_num
    have hm := mul_le_mul_of_nonneg_right h30 hnn
    nlinarith
  · have hsq : (0 : ℝ) ≤ ((1 / 10 ^ 6 : ℝ) + 1 / 10 ^ 8) ^ 2 := by positivity
    have hnn : (0 : ℝ) ≤ 16 * ((1 / 10 ^ 6 : ℝ) + 1 / 10 ^ 8) ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_right h30 hnn
    nlinarith

/-- At the numbers of the regime the orthogonality parameter of two classical passes is at most
`10⁻⁷`: `4·10⁻⁸ + 8·(1.01·10⁻⁶)²/10⁻³ + 5·10⁻⁹ ≈ 5.32·10⁻⁸`. -/
theorem cgs2ExtendMu_le :
    cgs2ExtendMu (2 * (1 / 10 ^ 8)) (2 * ((1 / 10 ^ 6 : ℝ) + 1 / 10 ^ 8) ^ 2) (1 / 10 ^ 9)
      (1 / 1000) ≤ 1 / 10 ^ 7 := by
  rw [cgs2ExtendMu_two_pass]
  norm_num

/-- A non-vacuous window. At the numbers of the regime, the extension window holds for every
basis whose Gram defect on the support has Frobenius norm at most `(4/5)η₀`. The residual
allowance $\sqrt{\eta_0^2-3b\mu^2}$ exceeds this bound. -/
theorem regime_window
    (hD : frobNorm (gramDefect Q) ≤ 4 / 5 * (1 / 10 ^ 6 : ℝ)) :
    ExtensionWindow (1 / 10 ^ 6) (cgs2ExtendMu (2 * (1 / 10 ^ 8))
      (2 * ((1 / 10 ^ 6 : ℝ) + 1 / 10 ^ 8) ^ 2) (1 / 10 ^ 9) (1 / 1000)) 10 Q := by
  set μ := cgs2ExtendMu (2 * (1 / 10 ^ 8)) (2 * ((1 / 10 ^ 6 : ℝ) + 1 / 10 ^ 8) ^ 2)
    (1 / 10 ^ 9) (1 / 1000) with hμ
  have hμ0 : 0 ≤ μ := by
    rw [hμ, cgs2ExtendMu_two_pass]
    have h3 : (0 : ℝ) ≤ 8 * ((1 / 10 ^ 6 : ℝ) + 1 / 10 ^ 8) ^ 2 / (1 / 1000) := by positivity
    linarith
  have hμ1 : μ ≤ 1 / 10 ^ 7 := by rw [hμ]; exact cgs2ExtendMu_le
  refine extensionWindow_of_budgets (K := Real.sqrt 30) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num) le_rfl regime_budgets.1 regime_budgets.2 ?_
  refine hD.trans (Real.le_sqrt_of_sq_le ?_)
  have hsq : μ ^ 2 ≤ (1 / 10 ^ 7 : ℝ) ^ 2 := by nlinarith
  nlinarith

/-! ### Residual and column bounds for the two-pass construction -/

/-- The residual and column bounds under a Gram defect budget. Take the per-column
hypotheses of `NLAlib.isBasisExtensionErr_of_columns` at the parameters of two classical passes,
`ε₁ = 2c`, `ε₂ = 3c`, `ε₃ = 2(η₀+c)²`, and the primitive budgets of
`NLAlib.extensionWindow_of_budgets`. Then the rounded contract holds *and both of its conditional
fields hold*, with the window derived from the Frobenius budget
$\|\mathbf{D}\|_{\mathsf{F}}\le\sqrt{\eta_0^2-3b\mu^2}$ on the Gram defect of the basis. -/
theorem residual_and_column_of_columns_budgets {c E τ K : ℝ} {q : ℕ}
    {Q : Matrix (Fin n) (Fin k) ℝ} {W Q' W' : Matrix (Fin n) (Fin b) ℝ}
    {H : Matrix (Fin k) (Fin b) ℝ} {R : Matrix (Fin b) (Fin b) ℝ} {ν β : Fin b → ℝ}
    (hη0 : 0 ≤ η₀) (hη : η₀ ≤ 1 / 100) (hc : 0 ≤ c) (hc₁ : 2 * c ≤ 1 / 10)
    (hc₂ : 3 * c ≤ 1 / 10) (hc₃ : 2 * (η₀ + c) ^ 2 ≤ 1 / 10)
    (hE : 0 ≤ E) (hE' : E ≤ 1 / 100) (hτ : 0 < τ) (hK0 : 0 ≤ K)
    (hK : K ^ 2 = 3 * (b : ℝ) * (q : ℝ)) (hq : 1 ≤ q)
    (hb1 : K * (4 * c + 5 * E) ≤ η₀ / 2) (hb2 : 16 * K * (η₀ + c) ^ 2 ≤ τ * η₀)
    (hR : R.BlockTriangular id)
    (hO : ∀ cc, IsOrthErrOnSupport η₀ (2 * c) (3 * c) (2 * (η₀ + c) ^ 2)
      (Matrix.fromCols Q (colsBefore Q' cc)) (W.col cc)
      (Sum.elim (H.col cc) ((strictUpper R).col cc)) (W'.col cc))
    (hzero : ∀ cc, W.col cc = 0 → W'.col cc = 0)
    (hν : ∀ cc, |ν cc - ‖WithLp.toLp 2 (W.col cc)‖| ≤ E * ‖WithLp.toLp 2 (W.col cc)‖)
    (hβ : ∀ cc, |β cc - ‖WithLp.toLp 2 (W'.col cc)‖| ≤ E * ‖WithLp.toLp 2 (W'.col cc)‖)
    (hstep : ∀ cc, (β cc ≤ 3 / 2 * τ * ν cc ∧ Q'.col cc = 0 ∧ R cc cc = 0) ∨
      (τ / 2 * ν cc < β cc ∧ R cc cc = β cc ∧
        ‖WithLp.toLp 2 (β cc • Q'.col cc - W'.col cc)‖ ≤ E * ‖WithLp.toLp 2 (W'.col cc)‖))
    (hD : frobNorm (gramDefect Q) ≤
      Real.sqrt (η₀ ^ 2 - 3 * (b : ℝ) * cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ ^ 2)) :
    frobNorm (W - Q * H - Q' * R) ≤ cgs2ExtendEps (3 * c) E τ * frobNorm W ∧
      ∀ cc, Q'.col cc = 0 ∨
        (|‖WithLp.toLp 2 (Q'.col cc)‖ ^ 2 - 1| ≤
            cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ ∧
          ‖WithLp.toLp 2 (Qᴴ *ᵥ Q'.col cc)‖ ^ 2 +
            ∑ cc' ∈ Finset.Iio cc, (Q'.col cc' ⬝ᵥ Q'.col cc) ^ 2 ≤
            cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ ^ 2) := by
  have hwin := extensionWindow_of_budgets (Q := Q) hη0 hc hE hτ hK0 hK hq hb1 hb2 hD
  have hE₀ : IsBasisExtensionErr η₀ (cgs2ExtendMu (2 * c) (2 * (η₀ + c) ^ 2) E τ)
      (cgs2ExtendEps (3 * c) E τ) Q W Q' H R :=
    isBasisExtensionErr_of_columns (η₀ := η₀) (ε₁ := 2 * c) (ε₂ := 3 * c)
      (ε₃ := 2 * (η₀ + c) ^ 2) hη (by linarith) hc₁ (by linarith) hc₂ (by positivity) hc₃
      hE hE' hτ hR hO hzero hν hβ hstep
  exact ⟨hE₀.residual hwin, hE₀.column_of_window hwin⟩

end NLAlib
