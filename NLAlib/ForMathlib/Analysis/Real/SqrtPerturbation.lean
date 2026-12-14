/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Perturbations of square roots near zero

Upstream candidates for `Mathlib.Analysis.Real.Sqrt`. These estimates apply even when
the argument of the square root vanishes.

## Main results

* `Real.abs_sqrt_sub_sqrt_le_sqrt_abs_sub` bounds the square-root change without a margin.
* `Real.abs_sub_sqrt_le_of_abs_sub_le` combines input and output errors.
-/

@[expose] public section

namespace Real

/-! ### Arithmetic of a computed square root -/

/-- The difference of two square roots is bounded by the root of the difference:
$\lvert\sqrt{a} - \sqrt{b}\rvert \le \sqrt{\lvert a - b\rvert}$ for $a, b \ge 0$. This is the
form in which the error of a computed sum of squares passes through the square root, without a
margin hypothesis. -/
theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hb' : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have ha' : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hc : 0 ≤ Real.sqrt |a - b| := Real.sqrt_nonneg _
  have h1 : Real.sqrt a * Real.sqrt a = a := by
    rw [← pow_two]; exact Real.sq_sqrt ha
  have h2 : Real.sqrt b * Real.sqrt b = b := by
    rw [← pow_two]; exact Real.sq_sqrt hb
  have h3 : Real.sqrt |a - b| * Real.sqrt |a - b| = |a - b| := by
    rw [← pow_two]; exact Real.sq_sqrt (abs_nonneg _)
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h : Real.sqrt a ≤ Real.sqrt |a - b| + Real.sqrt b := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith [mul_nonneg hc hb', le_abs_self (a - b)]⟩
    linarith
  · have h : Real.sqrt b ≤ Real.sqrt |a - b| + Real.sqrt a := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      have h4 : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self _
      nlinarith [mul_nonneg hc ha', h4]
    linarith

/-- If the computed sum of squares $\sigma$ is within $e_d S$ of the
exact $S \ge 0$, the computed root $\beta$ is within $e_s\sqrt{\sigma}$ of $\sqrt{\sigma}$, and the
computed sum is nonnegative, then
$$\lvert\beta - \sqrt{S}\rvert \le (e_s\sqrt{1 + e_d} + \sqrt{e_d})\sqrt{S} \,.$$
The bound requires no positive lower bound on the exact sum. No printed source. -/
theorem abs_sub_sqrt_le_of_abs_sub_le {σ S β ed es : ℝ} (hS : 0 ≤ S) (hσ0 : 0 ≤ σ)
    (hσ : |σ - S| ≤ ed * S) (hβ : |β - Real.sqrt σ| ≤ es * Real.sqrt σ)
    (hed : 0 ≤ ed) (hes : 0 ≤ es) :
    |β - Real.sqrt S| ≤ (es * Real.sqrt (1 + ed) + Real.sqrt ed) * Real.sqrt S := by
  have hroot : Real.sqrt σ ≤ Real.sqrt (1 + ed) * Real.sqrt S := by
    have hle : σ ≤ (1 + ed) * S := by
      have := (abs_le.mp hσ).2
      linarith
    calc Real.sqrt σ ≤ Real.sqrt ((1 + ed) * S) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (1 + ed) * Real.sqrt S := Real.sqrt_mul (by linarith) S
  have hdiff : Real.sqrt |σ - S| ≤ Real.sqrt ed * Real.sqrt S := by
    calc Real.sqrt |σ - S| ≤ Real.sqrt (ed * S) := Real.sqrt_le_sqrt hσ
      _ = Real.sqrt ed * Real.sqrt S := Real.sqrt_mul hed S
  have hsplit : |β - Real.sqrt S| ≤ es * Real.sqrt σ + Real.sqrt |σ - S| := by
    have hsum : β - Real.sqrt S = (β - Real.sqrt σ) + (Real.sqrt σ - Real.sqrt S) := by ring
    rw [hsum]
    refine (abs_add_le _ _).trans ?_
    have h2 := abs_sqrt_sub_sqrt_le_sqrt_abs_sub hσ0 hS
    linarith
  have hfin : es * Real.sqrt σ ≤ es * (Real.sqrt (1 + ed) * Real.sqrt S) :=
    mul_le_mul_of_nonneg_left hroot hes
  nlinarith [hsplit, hfin, hdiff]

/-- A perturbation of a nonnegative real by at most its own magnitude stays nonnegative. -/
theorem nonneg_of_abs_sub_le_mul {σ S ed : ℝ} (hS : 0 ≤ S) (hσ : |σ - S| ≤ ed * S)
    (hed : ed ≤ 1) : 0 ≤ σ := by
  have := (abs_le.mp hσ).1
  nlinarith

end Real
