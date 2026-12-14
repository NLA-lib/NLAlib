/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Order.Interval.Set.Infinite
public import NLAlib.Polynomial.Chebyshev.Interval

/-!
# Endpoint inequalities and interpolation for real polynomials

Mathlib's Chebyshev extremal theorem bounds the derivative at one. Reflection
gives the opposite endpoint. The affine derivative case handles degrees at most two.
The interpolation estimate applies at an arbitrary point.

## Main results

* `NLAlib.abs_derivative_eval_one_le_sq_of_forall_abs_eval_le_one` gives the endpoint bound.
* `NLAlib.exists_abs_derivative_eval_eq_two_mul_sq_div` proves interval attainment.
* `NLAlib.abs_derivative_eval_le_sq_of_degree_le_two` covers affine derivatives.
* `NLAlib.abs_derivative_eval_le_sum_lagrange` gives the pointwise interpolation estimate.
-/

@[expose] public section

open Polynomial Set

namespace NLAlib

/-- Markov's inequality at the endpoint: a real polynomial $p$ of degree at most $n$ with
$\lvert p(x)\rvert \le 1$ on $[-1,1]$ has $\lvert p'(1)\rvert \le n^2$. Mathlib's Chebyshev
endpoint extremal theorem `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`
gives the two one-sided bounds, at $x = 1$ only. The Chebyshev polynomial $T_n$ attains the
constant (`NLAlib.exists_abs_derivative_eval_eq_sq`). -/
theorem abs_derivative_eval_one_le_sq_of_forall_abs_eval_le_one {p : ℝ[X]} {n : ℕ}
    (hp : p.degree ≤ n) (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) :
    |p.derivative.eval 1| ≤ (n : ℝ) ^ 2 := by
  have hu := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := 1) (x := 1) le_rfl hp hbound
  have hl := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := 1) (x := 1) (P := -p) le_rfl (by simpa using hp)
      (by simpa only [eval_neg, abs_neg] using hbound)
  simp only [Function.iterate_one, Polynomial.Chebyshev.derivative_T_eval_one,
    Int.cast_natCast, derivative_neg, eval_neg] at hu hl
  exact abs_le.mpr ⟨by linarith, hu⟩

/-- The Chebyshev polynomial attains the $[-1,1]$ constant $n^2$ of Markov's inequality:
$\lvert T_n\rvert \le 1$ on $[-1,1]$, $\deg T_n \le n$ and $\lvert T_n'(1)\rvert = n^2$. -/
theorem exists_abs_derivative_eval_eq_sq (n : ℕ) :
    ∃ p : ℝ[X], p.degree ≤ n ∧ (∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) ∧
      |p.derivative.eval 1| = (n : ℝ) ^ 2 := by
  refine ⟨Chebyshev.T ℝ (n : ℤ), ?_, ?_, ?_⟩
  · rw [Chebyshev.degree_T]
    simp
  · intro x hx
    exact Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr ⟨hx.1, hx.2⟩)
  · rw [Chebyshev.derivative_T_eval_one]
    push_cast
    rw [abs_of_nonneg (by positivity)]

/-- The Chebyshev polynomial attains the interval constant $2n^2/(b-a)$ of Markov's
inequality at the right endpoint: the transported Chebyshev polynomial
`NLAlib.chebyshevOn` is bounded by $1$ on $[a,b]$, has degree at most $n$, and its derivative at
$b$ has absolute value $2n^2/(b-a)$, so the coefficient of
the interval estimate is attained and cannot be lowered. -/
theorem exists_abs_derivative_eval_eq_two_mul_sq_div {α β : ℝ} (hαβ : α < β) (n : ℕ) :
    ∃ p : ℝ[X], p.degree ≤ n ∧ (∀ x ∈ Icc α β, |p.eval x| ≤ 1) ∧
      |p.derivative.eval β| = 2 * (n : ℝ) ^ 2 / (β - α) := by
  refine ⟨chebyshevOn α β n, degree_chebyshevOn_le α β n,
    fun x hx => abs_eval_chebyshevOn_le_one hαβ n hx, ?_⟩
  have hd : 0 < β - α := sub_pos.mpr hαβ
  have hx' : 2 / (β - α) * β - (β + α) / (β - α) = 1 := by
    field_simp
    ring
  rw [chebyshevOn, derivative_comp, eval_mul, eval_comp]
  simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
    zero_add, sub_zero, eval_C, eval_sub, eval_mul, eval_X, hx',
    Chebyshev.derivative_T_eval_one, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 / (β - α))]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  ring

/-! ### The interior of `[-1,1]` -/

/-- Reflect a pointwise derivative estimate on the unit interval through the origin. -/
theorem abs_derivative_eval_neg_le_of_forall {n : ℕ} {x B : ℝ}
    (h : ∀ q : ℝ[X], q.degree ≤ n → (∀ y ∈ Icc (-1 : ℝ) 1, |q.eval y| ≤ 1) →
      |q.derivative.eval x| ≤ B)
    {p : ℝ[X]} (hp : p.degree ≤ n) (hbound : ∀ y ∈ Icc (-1 : ℝ) 1, |p.eval y| ≤ 1) :
    |p.derivative.eval (-x)| ≤ B := by
  have hdeg : (p.comp (-X)).degree ≤ n := by
    have hnat : (p.comp (-X)).natDegree ≤ n := by
      refine (natDegree_comp_le (p := p) (q := -X)).trans ?_
      calc p.natDegree * (-X : ℝ[X]).natDegree ≤ n * 1 :=
            Nat.mul_le_mul (natDegree_le_of_degree_le hp) (by compute_degree!)
        _ = n := mul_one n
    exact degree_le_natDegree.trans (by exact_mod_cast hnat)
  have hb : ∀ x ∈ Icc (-1 : ℝ) 1, |(p.comp (-X)).eval x| ≤ 1 := by
    intro x hx
    have hx' : -x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa only [eval_comp, eval_neg, eval_X] using hbound (-x) hx'
  simpa only [derivative_comp, eval_mul, eval_comp, eval_neg, eval_X, derivative_neg,
    derivative_X, neg_one_mul, abs_neg] using h _ hdeg hb

/-- Markov's inequality at `-1`: the endpoint theorem at `x = 1` applied to `p \circ (-X)`. -/
theorem abs_derivative_eval_neg_one_le_sq_of_forall_abs_eval_le_one {p : ℝ[X]} {n : ℕ}
    (hp : p.degree ≤ n) (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) :
    |p.derivative.eval (-1)| ≤ (n : ℝ) ^ 2 := by
  exact abs_derivative_eval_neg_le_of_forall
    (fun _ => abs_derivative_eval_one_le_sq_of_forall_abs_eval_le_one) hp hbound

/-- A polynomial of degree at most one is a convex combination of its endpoint values, so its
maximum modulus on `[-1,1]` is at an endpoint. -/
private theorem abs_eval_le_max_endpoints {q : ℝ[X]} (hq : q.degree ≤ 1) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) : |q.eval x| ≤ max |q.eval 1| |q.eval (-1)| := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, q = C a * X + C b :=
    ⟨_, _, eq_X_add_C_of_degree_le_one hq⟩
  have hval : ((C a * X + C b : ℝ[X])).eval x =
      (1 + x) / 2 * (C a * X + C b : ℝ[X]).eval 1 +
        (1 - x) / 2 * (C a * X + C b : ℝ[X]).eval (-1) := by
    simp only [eval_add, eval_mul, eval_C, eval_X]
    ring
  have hu : 0 ≤ (1 + x) / 2 := by linarith [hx.1]
  have hv : 0 ≤ (1 - x) / 2 := by linarith [hx.2]
  have hs : (1 + x) / 2 + (1 - x) / 2 = 1 := by ring
  rw [hval]
  calc |(1 + x) / 2 * ((C a * X + C b : ℝ[X])).eval 1 +
        (1 - x) / 2 * ((C a * X + C b : ℝ[X])).eval (-1)|
      ≤ |(1 + x) / 2 * ((C a * X + C b : ℝ[X])).eval 1| +
        |(1 - x) / 2 * ((C a * X + C b : ℝ[X])).eval (-1)| := abs_add_le _ _
    _ = (1 + x) / 2 * |((C a * X + C b : ℝ[X])).eval 1| +
        (1 - x) / 2 * |((C a * X + C b : ℝ[X])).eval (-1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    _ ≤ (1 + x) / 2 * max |((C a * X + C b : ℝ[X])).eval 1|
          |((C a * X + C b : ℝ[X])).eval (-1)| +
        (1 - x) / 2 * max |((C a * X + C b : ℝ[X])).eval 1|
          |((C a * X + C b : ℝ[X])).eval (-1)| := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hu
        · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hv
    _ = max |((C a * X + C b : ℝ[X])).eval 1|
          |((C a * X + C b : ℝ[X])).eval (-1)| := by rw [← add_mul, hs, one_mul]

/-- Markov's inequality for degree at most two, interior points included: for $n \le 2$ the
derivative `p'` is affine, so it attains its maximum modulus on $[-1,1]$ at an endpoint, where the
Chebyshev endpoint theorem gives $n^2$. -/
theorem abs_derivative_eval_le_sq_of_degree_le_two {p : ℝ[X]} {n : ℕ} (hp : p.degree ≤ n)
    (hn : n ≤ 2) (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) : |p.derivative.eval x| ≤ (n : ℝ) ^ 2 := by
  have hnat : p.natDegree ≤ 2 := (natDegree_le_of_degree_le hp).trans (by omega)
  have hq : p.derivative.degree ≤ 1 := by
    have h2 : p.derivative.natDegree ≤ 1 :=
      (natDegree_derivative_le p).trans (by
        simpa using Nat.sub_le_sub_right hnat 1)
    exact degree_le_natDegree.trans (by exact_mod_cast h2)
  have h1 := abs_derivative_eval_one_le_sq_of_forall_abs_eval_le_one hp hbound
  have h2 := abs_derivative_eval_neg_one_le_sq_of_forall_abs_eval_le_one hp hbound
  refine (abs_eval_le_max_endpoints hq hx).trans ?_
  exact max_le h1 h2

/-- Pointwise derivative bound by interpolation at distinct nodes in $[-1,1]$. -/
theorem abs_derivative_eval_le_sum_lagrange {p : ℝ[X]} {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hv : ∀ k, v k ∈ Icc (-1 : ℝ) 1) (hvinj : Function.Injective v) (hp : p.degree ≤ n)
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1)
    (x : ℝ) :
    |p.derivative.eval x| ≤ ∑ k, |(Lagrange.basis Finset.univ v k).derivative.eval x| := by
  classical
  have hvs : Set.InjOn v (Finset.univ : Finset (Fin (n + 1))) := fun a _ b _ h => hvinj h
  have hdeg : p.degree < ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact hp.trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  have hp_eq : p = Lagrange.interpolate Finset.univ v fun k => p.eval (v k) :=
    Lagrange.eq_interpolate hvs hdeg
  have hderiv : p.derivative =
      ∑ k, C (p.eval (v k)) * (Lagrange.basis Finset.univ v k).derivative := by
    conv_lhs => rw [hp_eq]
    rw [Lagrange.interpolate_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => derivative_C_mul _ _
  have heval : p.derivative.eval x =
      ∑ k, p.eval (v k) * (Lagrange.basis Finset.univ v k).derivative.eval x := by
    rw [hderiv]
    simp only [eval_finsetSum, eval_mul, eval_C]
  rw [heval]
  calc |∑ k, p.eval (v k) * (Lagrange.basis Finset.univ v k).derivative.eval x|
      ≤ ∑ k, |p.eval (v k) * (Lagrange.basis Finset.univ v k).derivative.eval x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |(Lagrange.basis Finset.univ v k).derivative.eval x| := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hbound _ (hv k))

/-- The derivative Lebesgue bound gives Markov's inequality: for any $n + 1$ distinct nodes in
$[-1,1]$ whose derivative Lebesgue function is at most $n^2$, a polynomial of degree at most $n$
bounded by one on $[-1,1]$ has derivative at most $n^2$ there. Lagrange interpolation at the nodes
is exact, and the derivative is bounded by the sum of the absolute values of the derivatives of the
Lagrange basis. -/
theorem abs_derivative_eval_le_sq_of_lebesgue {p : ℝ[X]} {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hv : ∀ k, v k ∈ Icc (-1 : ℝ) 1) (hvinj : Function.Injective v) (hp : p.degree ≤ n)
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1)
    (hleb : ∀ x ∈ Icc (-1 : ℝ) 1,
      ∑ k, |(Lagrange.basis Finset.univ v k).derivative.eval x| ≤ (n : ℝ) ^ 2)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : |p.derivative.eval x| ≤ (n : ℝ) ^ 2 := by
  exact (abs_derivative_eval_le_sum_lagrange hv hvinj hp hbound x).trans (hleb x hx)

end NLAlib
