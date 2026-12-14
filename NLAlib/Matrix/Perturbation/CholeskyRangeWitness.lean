/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Perturbation.CholeskyRangeConditions

/-!
# Sufficient accuracy for finite-range Cholesky at every order

For spectral margin and scale both equal to two, the error recurrence multiplies the
previous error by nine at each step. A single bound on the sum of the relative and
absolute allowances suffices for all fourteen range conditions.

## Main results

* `NLAlib.choleskyMixedSchurErrorBound_le` bounds the propagated error by a geometric sum.
* `NLAlib.Computation.CholeskyRangeConditions.of_mul_pow_lt` gives the range conditions
  from a combined precision budget and an arithmetic range of at least $48$.
* `NLAlib.Computation.choleskyRangeConditions_div_pow` exhibits positive allowances
  for every order, including zero.
-/

@[expose] public section

namespace NLAlib

private theorem schur_sizes {u τ : ℝ} (hu : 0 ≤ u) (hτ : 0 ≤ τ) (h : u + τ ≤ 1 / 32) :
    let c := (1 + u) * (1 + u + τ) + τ
    let t := (1 + u) * c * 4 + τ
    c ≤ 2 ∧ t ≤ 9 ∧ (1 + u) * 4 * t + τ ≤ 39 := by
  intro c t
  have hc : c ≤ 2 := by
    dsimp only [c]
    nlinarith [mul_le_mul_of_nonneg_left h hu]
  have ht : t ≤ 9 := by
    dsimp only [t]
    nlinarith [mul_le_mul_of_nonneg_left hc hu]
  exact ⟨hc, ht, by nlinarith [mul_le_mul_of_nonneg_left ht hu]⟩

private theorem schur_mixed_le {u τ : ℝ} (hu : 0 ≤ u) (hτ : 0 ≤ τ) (h : u + τ ≤ 1 / 32) :
    schurMixedErrorBound u τ 4 1 ≤ 256 * (u + τ) := by
  obtain ⟨hc, ht, hq⟩ := schur_sizes hu hτ h
  simp only [schurMixedErrorBound, div_one]
  linarith [mul_le_mul_of_nonneg_left h hu, mul_le_mul_of_nonneg_left hc hu,
    mul_le_mul_of_nonneg_left ht hu, mul_le_mul_of_nonneg_left hq hu]

/-- For scale and spectral margin both equal to two, nonnegative arithmetic allowances
$u,\tau$ with $u+\tau\le 1/32$ give a full-residual error of at most
$32(9^N-1)(u+\tau)$ after $N$ steps. No printed source. -/
theorem choleskyMixedSchurErrorBound_le {u τ : ℝ} (hu : 0 ≤ u) (hτ : 0 ≤ τ)
    (h : u + τ ≤ 1 / 32) (N : ℕ) :
    choleskyMixedSchurErrorBound u τ 2 2 N ≤ 32 * (9 ^ N - 1) * (u + τ) := by
  induction N with
  | zero => simp [choleskyMixedSchurErrorBound]
  | succ N ih =>
    rw [choleskyMixedSchurErrorBound]
    norm_num
    rw [pow_succ]
    linarith [schur_mixed_le hu hτ h]

namespace Computation

/-- At order $N$ with scale and lower margin two, nonnegative roundoff and underflow
allowances satisfying $32\cdot9^N(u+\tau)<1$ suffice for all the Cholesky range conditions
when the backend range is at least $48$. No printed source. -/
theorem CholeskyRangeConditions.of_mul_pow_lt {N : ℕ} {u τ Ω : ℝ}
    (hu : 0 ≤ u) (hτ : 0 ≤ τ) (h : 32 * 9 ^ N * (u + τ) < 1) (hΩ : 48 ≤ Ω) :
    CholeskyRangeConditions N u τ 2 2 Ω := by
  have hs : u + τ ≤ 1 / 32 := by
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := N) (by norm_num : (1 : ℝ) ≤ 9))
      (add_nonneg hu hτ)]
  obtain ⟨hc, ht, hq⟩ := schur_sizes hu hτ hs
  have hroot : Real.sqrt (2 * (2 : ℝ)) = 2 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]
  refine {
    roundoff_nonneg := hu
    roundoff_lt_one := by linarith
    underflow_nonneg := hτ
    margin_pos := by norm_num
    margin_le_scale := le_rfl
    residual_error_lt := (choleskyMixedSchurErrorBound_le hu hτ hs N).trans_lt (by linarith)
    root_margin_pos := ?_
    literal_le := by linarith
    coefficient_le := ?_
    row_product_le := ?_
    cell_product_le := ?_
    sum_le := ?_
    root_le := ?_
    quotient_le := ?_ }
  · norm_num
    linarith
  · norm_num
    linarith
  · norm_num
    linarith
  · norm_num
    linarith
  · norm_num
    linarith
  · rw [hroot]
    linarith
  · norm_num
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hΩ (show 0 ≤ 1 - u - τ by linarith)]

/-- At every order $N$, equal positive allowances $1/(1024\cdot 9^N)$ satisfy the range
conditions at scale and margin two with backend range $1024$. No printed source. -/
theorem choleskyRangeConditions_div_pow (N : ℕ) :
    CholeskyRangeConditions N (1 / (1024 * 9 ^ N)) (1 / (1024 * 9 ^ N)) 2 2 1024 := by
  refine .of_mul_pow_lt (by positivity) (by positivity) ?_ (by norm_num)
  field_simp
  norm_num

/-- At order three, both allowances can be $1/65536$ with scale and margin two and
backend range $128$. No printed source. -/
theorem choleskyRangeConditions_three :
    CholeskyRangeConditions 3 (1 / 65536) (1 / 65536) 2 2 128 :=
  .of_mul_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Computation

end NLAlib
