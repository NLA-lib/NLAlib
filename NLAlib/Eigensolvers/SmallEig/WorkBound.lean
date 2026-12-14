/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SmallEig.Certification

/-!
# The polylogarithmic work and span of the small-eigenvalue program

`NLAlib.SmallEig.smallEigProgram_work_le` bounds the actual unit-cost work and span of every
successful run of `NLAlib.SmallEig.smallEigProgram` by the monomial
`NLAlib.SmallEig.smallEigWork`, $517367\,(d_0 + 1)^4 (d_2 + 1)^2$, which includes frame bookkeeping
and uses fresh bounds for the entry dimensions. When the cap $d_2$ equals
`NLAlib.SmallEig.smallEigCap`, `NLAlib.SmallEig.smallEigCap_le_logb` bounds it by
$c\,(\log_2 Y + 1)$, $Y = 4n_{\max}\Sigma/(\delta\varphi)$. This file composes them: at the
prescribed cap the work and the span of a run are at most
$$C\,(d_0 + 1)^4 \left(\log_2 \frac{4n_{\max}\Sigma}{\delta\varphi} + 1\right)^2, \qquad
  C = 517367\,(c + 1)^2,$$
with no dependence on $d_1$, the number of parameter words.
This adapts the running-time clause of [BanksGarzaVargasSrivastava2025, Theorem 1.1]
to the closed program. Computing the input parameter words is outside the count.
As in `NLAlib.SmallEig.smallEigCap_le_logb`, the final theorem quantifies directly over a
uniform constant for all admissible parameters.

## Main results

* `NLAlib.SmallEig.smallEigWork_le_logb`: the cap bound gives the quartic-times-squared-logarithm
  monomial bound.
* `NLAlib.SmallEig.smallEigProgram_work_le_of_cap_logb`: the same bound for the work and the span
  of every successful counted run.
* `NLAlib.SmallEig.exists_smallEigProgram_work_le_logb`: the headline, at the cap's own constant.
-/

@[expose] public section

namespace NLAlib.SmallEig

open Ops ShiftedQR

/-- The constant of the polylogarithmic work bound, $517367\,(c + 1)^2$: the constant of the
quartic monomial `NLAlib.SmallEig.smallEigWork` for the closed program
`NLAlib.SmallEig.smallEigProgram` times $(c+1)^2$, where $c$ occurs in the cap's
logarithmic bound `NLAlib.SmallEig.smallEigCap_le_logb`. -/
def smallEigWorkLogb (c : ℝ) : ℝ := 517367 * (c + 1) ^ 2

/-- **Substitution of the cap bound in the work monomial.** For any $L\ge 0$, suppose
$d_2$ is the prescribed cap and satisfies $d_2\le c(L+1)$. Then `NLAlib.SmallEig.smallEigWork`
is at most $517367\,(c+1)^2(d_0+1)^4(L+1)^2$. The cap is nonnegative and $L+1>0$, so
the hypothesis already forces $c\ge 0$. The order $d_0+1$ is independent of the parameter
$n_{\max}$ used to compute the cap. This arithmetic step supports the running-time estimate
adapted from [BanksGarzaVargasSrivastava2025, Theorem 1.1]. -/
theorem smallEigWork_le_logb {c₁ c₂ : PolyLogTail} {c L : ℝ} (hL : 0 ≤ L)
    {nmax : ℕ} {S δ φ : ℝ}
    (hcap : (smallEigCap nmax S δ φ c₁ c₂ : ℝ) ≤ c * (L + 1))
    {d : Fin 3 → ℕ} (hd : d 2 = smallEigCap nmax S δ φ c₁ c₂) :
    (smallEigWork d : ℝ) ≤
      smallEigWorkLogb c * ((d 0 : ℝ) + 1) ^ 4 * (L + 1) ^ 2 := by
  have hT : ((d 2 : ℝ) + 1) ≤ (c + 1) * (L + 1) := by
    have hd' : ((d 2 : ℝ)) = (smallEigCap nmax S δ φ c₁ c₂ : ℝ) := by rw [hd]
    rw [hd']
    nlinarith
  have hsq : ((d 2 : ℝ) + 1) ^ 2 ≤ ((c + 1) * (L + 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hT 2
  have hcast : (smallEigWork d : ℝ) =
      517367 * ((d 0 : ℝ) + 1) ^ 4 * ((d 2 : ℝ) + 1) ^ 2 := by
    unfold smallEigWork
    push_cast
    ring
  rw [hcast, smallEigWorkLogb]
  calc 517367 * ((d 0 : ℝ) + 1) ^ 4 * ((d 2 : ℝ) + 1) ^ 2
      ≤ 517367 * ((d 0 : ℝ) + 1) ^ 4 * (((c + 1) * (L + 1)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left hsq ?_
        positivity
    _ = 517367 * (c + 1) ^ 2 * ((d 0 : ℝ) + 1) ^ 4 * (L + 1) ^ 2 := by ring

/-- **The work and span of a run are polylogarithmic at the prescribed cap**: for a size list `d`
whose cap word `d 2` is `NLAlib.SmallEig.smallEigCap`, every successful run of
`NLAlib.SmallEig.smallEigProgram` at `d` has work and span at most
`NLAlib.SmallEig.smallEigWorkLogb` $c$ times
$(d_0 + 1)^4(\log_2 (4n_{\max}\Sigma/(\delta\varphi)) + 1)^2$, given the cap's logarithmic
bound at $c$ and $\log_2(4n_{\max}\Sigma/(\delta\varphi)) \ge 0$.
[BanksGarzaVargasSrivastava2025, Theorem 1.1], the running time; the count charges the frame
(`NLAlib.SmallEig.smallEigWork`), so no separate frame term is added. -/
theorem smallEigProgram_work_le_of_cap_logb {c₁ c₂ : PolyLogTail} {c : ℝ}
    {nmax : ℕ} {S δ φ : ℝ}
    (hcap : (smallEigCap nmax S δ φ c₁ c₂ : ℝ) ≤
      c * (Real.logb 2 (4 * nmax * S / (δ * φ)) + 1))
    (hL : 0 ≤ Real.logb 2 (4 * nmax * S / (δ * φ)))
    {d : Fin 3 → ℕ} (hd : d 2 = smallEigCap nmax S δ φ c₁ c₂)
    {K : Type} (sG : ℕ) {I : Interp SmallEigOp Tst K} {τ : Tape K}
    {formats : Fin 3 → StorageFormat} {m : Mem K}
    {st : St (SmallEigOp ⊕ Bookkeeping) Tst K}
    (hr : exec (smallEigProgram sG) I smallEigResources formats τ d m = some st) :
    (smallEigResources.work st.cost : ℝ) ≤
        smallEigWorkLogb c * ((d 0 : ℝ) + 1) ^ 4 *
          (Real.logb 2 (4 * nmax * S / (δ * φ)) + 1) ^ 2 ∧
      (smallEigResources.span st.cost : ℝ) ≤
        smallEigWorkLogb c * ((d 0 : ℝ) + 1) ^ 4 *
          (Real.logb 2 (4 * nmax * S / (δ * φ)) + 1) ^ 2 := by
  obtain ⟨hW, hSp⟩ := smallEigProgram_work_le (sG := sG) hr
  have h := smallEigWork_le_logb (c₁ := c₁) (c₂ := c₂) hL hcap hd
  exact ⟨(Nat.cast_le.mpr hW).trans h, (Nat.cast_le.mpr hSp).trans h⟩

/-- **The running time of the small-eigenvalue solver is quartic times a squared logarithm**: for
tail records with $b_1, b_2 > 0$ there is a constant $C \ge 0$ such that at every
$n_{\max} \ge 1$, $0 < \delta \le \Sigma$, $0 < \varphi \le 1$, every size list `d` whose cap word
is `NLAlib.SmallEig.smallEigCap` and every successful run of `NLAlib.SmallEig.smallEigProgram` at
`d` has work and span at most
$C\,(d_0 + 1)^4(\log_2(4n_{\max}\Sigma/(\delta\varphi)) + 1)^2$. The constant is
`NLAlib.SmallEig.smallEigWorkLogb` at the cap's own constant
(`NLAlib.SmallEig.smallEigCap_le_logb`); it is uniform in $d_1$.
[BanksGarzaVargasSrivastava2025, Theorem 1.1], the running time, adapted as in
`NLAlib.SmallEig.smallEigWork`. -/
theorem exists_smallEigProgram_work_le_logb (c₁ c₂ : PolyLogTail) (hb₁ : 0 < c₁.b)
    (hb₂ : 0 < c₂.b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {nmax : ℕ} {S δ φ : ℝ},
      1 ≤ nmax → 0 < δ → δ ≤ S → 0 < φ → φ ≤ 1 →
      ∀ {d : Fin 3 → ℕ}, d 2 = smallEigCap nmax S δ φ c₁ c₂ →
      ∀ {K : Type} (sG : ℕ) {I : Interp SmallEigOp Tst K} {τ : Tape K}
        {formats : Fin 3 → StorageFormat} {m : Mem K}
        {st : St (SmallEigOp ⊕ Bookkeeping) Tst K},
        exec (smallEigProgram sG) I smallEigResources formats τ d m = some st →
        (smallEigResources.work st.cost : ℝ) ≤
            C * ((d 0 : ℝ) + 1) ^ 4 *
              (Real.logb 2 (4 * nmax * S / (δ * φ)) + 1) ^ 2 ∧
          (smallEigResources.span st.cost : ℝ) ≤
            C * ((d 0 : ℝ) + 1) ^ 4 *
              (Real.logb 2 (4 * nmax * S / (δ * φ)) + 1) ^ 2 := by
  obtain ⟨c, _hc, hcap⟩ := smallEigCap_le_logb c₁ c₂ hb₁ hb₂
  refine ⟨smallEigWorkLogb c, ?_, fun {nmax S δ φ} hn hδ hδS hφ hφ1 => ?_⟩
  · unfold smallEigWorkLogb
    positivity
  · have hS : 0 < S := lt_of_lt_of_le hδ hδS
    have hn1 : (1 : ℝ) ≤ nmax := by exact_mod_cast hn
    have h1 : δ * φ ≤ S * 1 := mul_le_mul hδS hφ1 hφ.le hS.le
    have h2 : S * 1 ≤ 4 * nmax * S := by
      have h3 : (1 : ℝ) ≤ 4 * nmax := by nlinarith
      nlinarith
    have hx : (1 : ℝ) ≤ 4 * nmax * S / (δ * φ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hL : 0 ≤ Real.logb 2 (4 * nmax * S / (δ * φ)) :=
      Real.logb_nonneg (by norm_num) hx
    intro d hd K sG I τ formats m st hr
    exact smallEigProgram_work_le_of_cap_logb (c₁ := c₁) (c₂ := c₂) (sG := sG)
      (hcap hn hδ hδS hφ hφ1) hL hd hr

end NLAlib.SmallEig
