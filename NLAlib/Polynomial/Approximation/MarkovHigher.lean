/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Polynomial.Approximation.MarkovEndpoint

/-!
# Sharp higher derivatives at the endpoints

The Chebyshev extremal inequality and the product formula for $T_n^{(k)}(1)$ give
Markov's sharp constant at both endpoints for every derivative order. The product is
empty at $k=0$, equals $n^2$ at $k=1$ and contains a zero factor when $k>n$.

## Main results

* `NLAlib.abs_iterate_derivative_eval_le_prod_of_abs_eq_one` gives the bound at either end.
* `NLAlib.exists_abs_iterate_derivative_eval_eq_prod` gives one polynomial attaining
  equality at both ends simultaneously for every order.
-/

@[expose] public section

open Polynomial Set

namespace NLAlib

/-- Reflection preserves the absolute value of the corresponding derivative. -/
private theorem abs_iterate_derivative_comp_neg_X_eval (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    |(derivative^[k] (p.comp (-X))).eval x| = |(derivative^[k] p).eval (-x)| := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_comp,
      derivative_neg, derivative_X, neg_one_mul, iterate_derivative_neg, eval_neg, abs_neg]
    exact ih _

private theorem abs_iterate_derivative_eval_one_le_T {n : ℕ} {p : ℝ[X]} (hp : p.degree ≤ n)
    (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) (k : ℕ) :
    |(derivative^[k] p).eval 1| ≤ (derivative^[k] (Chebyshev.T ℝ n)).eval 1 := by
  have hu := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := k) (x := 1) le_rfl hp hb
  have hl := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := k) (x := 1) (P := -p) le_rfl (by simpa using hp)
    (by simpa only [eval_neg, abs_neg] using hb)
  rw [iterate_derivative_neg, eval_neg] at hl
  exact abs_le.mpr ⟨by linarith, hu⟩

private theorem iterate_derivative_T_eval_one_eq_prod (n k : ℕ) :
    (derivative^[k] (Chebyshev.T ℝ n)).eval 1 =
      ∏ j ∈ Finset.range k, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) / (2 * j + 1) := by
  rw [Chebyshev.iterate_derivative_T_eval_one_eq_div, Finset.prod_div_distrib]
  push_cast
  rfl

/-- For a real polynomial of degree at most $n$ with $\lvert p\rvert\le M$ on $[-1,1]$,
at either endpoint $s=\pm1$ and for every order $k$,
$$\lvert p^{(k)}(s)\rvert\le M\prod_{j=0}^{k-1}\frac{n^2-j^2}{2j+1}.$$
For $M=0$ the polynomial vanishes identically. For $M>0$ the estimate follows by
normalisation from `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`
and `Polynomial.Chebyshev.iterate_derivative_T_eval_one_eq_div`. -/
theorem abs_iterate_derivative_eval_le_prod_of_abs_eq_one {n : ℕ} {p : ℝ[X]} (hp : p.degree ≤ n)
    {M : ℝ} (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ M) (k : ℕ) {s : ℝ} (hs : |s| = 1) :
    |(derivative^[k] p).eval s| ≤
      M * ∏ j ∈ Finset.range k, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) / (2 * j + 1) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0 (by norm_num))
  rcases hM.eq_or_lt with rfl | hM
  · have hzero : p = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono (fun x hx => ?_) (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1))
      exact abs_eq_zero.mp (le_antisymm (hb x hx) (abs_nonneg _))
    simp [hzero]
  rw [← iterate_derivative_T_eval_one_eq_prod]
  have hright : ∀ r : ℝ[X], r.degree ≤ n → (∀ x ∈ Icc (-1 : ℝ) 1, |r.eval x| ≤ M) →
      |(derivative^[k] r).eval 1| ≤ M * (derivative^[k] (Chebyshev.T ℝ n)).eval 1 := by
    intro r hr hbr
    have hdeg : (M⁻¹ • r).degree ≤ n := (degree_smul_le _ _).trans hr
    have h := abs_iterate_derivative_eval_one_le_T hdeg (fun x hx => by
      rw [eval_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM),
        inv_mul_le_iff₀ hM, mul_one]
      exact hbr x hx) k
    rwa [iterate_derivative_smul, eval_smul, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hM), inv_mul_le_iff₀ hM] at h
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hs with rfl | rfl
  · exact hright p hp hb
  rw [← abs_iterate_derivative_comp_neg_X_eval]
  apply hright
  · apply degree_le_of_natDegree_le
    refine natDegree_comp_le.trans ?_
    rw [natDegree_neg, natDegree_X, mul_one]
    exact natDegree_le_of_degree_le hp
  · intro x hx
    rw [eval_comp, eval_neg, eval_X]
    exact hb (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The sharp endpoint product vanishes above the degree bound, including $n=0$. -/
theorem prod_sq_sub_sq_div_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    (∏ j ∈ Finset.range k, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) / (2 * j + 1)) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)

/-- For $M\ge0$ the polynomial $M T_n$ attains the sharp bound for every order at both
endpoints. For $k>n$ both sides vanish, and for $k=0$ the common value is $M$. -/
theorem exists_abs_iterate_derivative_eval_eq_prod (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ p : ℝ[X], p.degree ≤ n ∧ (∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ M) ∧
      ∀ (k : ℕ) (s : ℝ), |s| = 1 →
        |(derivative^[k] p).eval s| =
          M * ∏ j ∈ Finset.range k, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) / (2 * j + 1) := by
  refine ⟨M • Chebyshev.T ℝ n, (degree_smul_le _ _).trans (by simp [Chebyshev.degree_T]), ?_, ?_⟩
  · intro x hx
    rw [eval_smul, smul_eq_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_of_le_one_right hM (Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr hx))
  intro k s hs
  rw [iterate_derivative_smul, eval_smul, smul_eq_mul, abs_mul, abs_of_nonneg hM,
    ← iterate_derivative_T_eval_one_eq_prod]
  apply congrArg (M * ·)
  have hpos := (abs_nonneg _).trans (abs_iterate_derivative_eval_one_le_T
    (n := n) (p := 0) (by simp) (by simp) k)
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hs with rfl | rfl
  · exact abs_of_nonneg hpos
  have hpar : (Chebyshev.T ℝ n).comp (-X) =
      C ((n : ℤ).negOnePow : ℝ) * Chebyshev.T ℝ n := by
    apply Polynomial.funext
    intro x
    rw [eval_comp, eval_neg, eval_X, Chebyshev.T_eval_neg, eval_mul, eval_C]
  rw [← abs_iterate_derivative_comp_neg_X_eval, hpar, iterate_derivative_C_mul,
    eval_mul, eval_C, abs_mul, abs_unit_intCast, one_mul, abs_of_nonneg hpos]

end NLAlib
