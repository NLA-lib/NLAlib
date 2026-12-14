/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Polynomial.Approximation.BernsteinNodes
public import NLAlib.Polynomial.Approximation.BernsteinOdd
public import NLAlib.Polynomial.Approximation.MarkovStrip

/-!
# Sharp Bernstein and Markov inequalities for real polynomials

At angle $\theta$, the odd part of $p(\cos(\theta+t))$ divided by $\sin t$
is a polynomial in $\cos t$. Interpolation at the zeros of $T_n$ compares its
value at one with $U_{n-1}(1)=n$. This gives Bernstein's inequality. The endpoint
strips in `NLAlib.Polynomial.Approximation.MarkovStrip` cover the remaining
points for Markov's inequality.

## Main results

* `NLAlib.one_sub_sq_mul_derivative_eval_sq_le` bounds the weighted squared derivative.
* `NLAlib.abs_derivative_eval_le_sq_of_forall_abs_eval_le_one` gives the sharp uniform
  bound on $[-1,1]$.
* `NLAlib.abs_derivative_eval_le_of_forall_abs_eval_le` and
  `NLAlib.abs_eval_sub_eval_le_of_forall_abs_eval_le` give the derivative and Lipschitz
  bounds on any nondegenerate compact interval.
-/

@[expose] public section

open Polynomial Set Real

namespace NLAlib

/-- Bernstein's angular derivative estimate for a real polynomial bounded by one. -/
theorem abs_sin_mul_derivative_eval_cos_le {p : ℝ[X]} {n : ℕ} (hp : p.degree ≤ n)
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) (θ : ℝ) :
    |sin θ * p.derivative.eval (cos θ)| ≤ (n : ℝ) := by
  cases n with
  | zero =>
    have h := abs_derivative_eval_le_sq_of_degree_le_two hp (by omega) hbound
      (show cos θ ∈ Icc (-1 : ℝ) 1 from ⟨neg_one_le_cos _, cos_le_one _⟩)
    have hz : p.derivative.eval (cos θ) = 0 := abs_nonpos_iff.mp (by simpa using h)
    simp [hz]
  | succ n =>
    obtain ⟨q, hq, he, hder⟩ := exists_cos_odd_part hp θ
    obtain ⟨v, t, U, hv, h1, hu, hu1, nodes⟩ := exists_bernstein_nodes n
    rw [← hder, Nat.cast_succ, ← hu1]
    apply abs_eval_one_le_of_alternating hq hu hv h1
    intro i
    obtain ⟨hvi, hs, hU⟩ := nodes i
    have hb (u : ℝ) := abs_le.mp (hbound (cos u) ⟨neg_one_le_cos _, cos_le_one _⟩)
    have h : |2 * sin (t i) * q.eval (v i)| ≤ 2 := by
      rw [hvi, ← he]
      exact abs_le.mpr ⟨by linarith [hb (θ - t i), hb (θ + t i)],
        by linarith [hb (θ - t i), hb (θ + t i)]⟩
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * sin (t i))] at h
    apply le_of_mul_le_mul_left _ hs
    rw [mul_left_comm, hU, ← sq, ← pow_mul, mul_comm (i : ℕ), pow_mul]
    norm_num
    linarith

/-- Bernstein's inequality in squared form on the full unit interval. -/
theorem one_sub_sq_mul_derivative_eval_sq_le {p : ℝ[X]} {n : ℕ} (hp : p.degree ≤ n)
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    (1 - x ^ 2) * p.derivative.eval x ^ 2 ≤ (n : ℝ) ^ 2 := by
  have h := abs_sin_mul_derivative_eval_cos_le hp hbound (arccos x)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, sin_sq, cos_arccos hx.1 hx.2] at hsq
  exact hsq

/-- Markov's sharp derivative bound on the entire unit interval. -/
theorem abs_derivative_eval_le_sq_of_forall_abs_eval_le_one {p : ℝ[X]} {n : ℕ}
    (hp : p.degree ≤ n) (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : |p.derivative.eval x| ≤ (n : ℝ) ^ 2 := by
  apply abs_derivative_eval_le_sq_of_bernstein hp hbound _ hx
  intro t ht
  apply one_sub_sq_mul_derivative_eval_sq_le hp hbound
  have h : 0 ≤ 1 - t ^ 2 := (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2).trans ht
  exact ⟨by nlinarith, by nlinarith⟩

/-- Degree factor in the interval derivative and Lipschitz estimates,
currently <!-- value polynomialDerivativeFactor n -->
$$2n^2\,.$$
The transported Chebyshev polynomial attains the bound at the right endpoint. -/
irreducible_def polynomialDerivativeFactor (n : ℕ) : ℝ := 2 * (n : ℝ) ^ 2

/-- The polynomial derivative degree factor is nonnegative for every degree. -/
theorem polynomialDerivativeFactor_nonneg (n : ℕ) : 0 ≤ polynomialDerivativeFactor n := by
  rw [polynomialDerivativeFactor_def]
  positivity

/-- The derivative degree factor is monotone in the allowed degree. -/
theorem polynomialDerivativeFactor_mono : Monotone polynomialDerivativeFactor := by
  intro m n h
  rw [polynomialDerivativeFactor_def, polynomialDerivativeFactor_def]
  gcongr

/-- The derivative degree factor is at most
the value <!-- value polynomialDerivativeFactor n -->$2n^2$. -/
theorem polynomialDerivativeFactor_le (n : ℕ) :
    polynomialDerivativeFactor n ≤ 2 * (n : ℝ) ^ 2 := by
  rw [polynomialDerivativeFactor_def]

private theorem abs_derivative_eval_le_mul {p : ℝ[X]} {n : ℕ} {M : ℝ}
    (hp : p.degree ≤ n) (hM : 0 ≤ M)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ M) :
    |p.derivative.eval t| ≤ (n : ℝ) ^ 2 * M := by
  rcases hM.eq_or_lt with hM | hM
  · have hp0 : p = 0 := p.eq_zero_of_infinite_isRoot <|
      (Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx => by
        exact abs_nonpos_iff.mp (hM ▸ hbound x hx)
    simp [hp0, ← hM]
  · have hq := abs_derivative_eval_le_sq_of_forall_abs_eval_le_one
      ((degree_smul_le M⁻¹ p).trans hp) (fun x hx => show
        |(M⁻¹ • p).eval x| ≤ 1 by
          simpa only [eval_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hM,
            inv_mul_le_iff₀ hM, mul_one] using hbound x hx) ht
    simp only [derivative_smul, eval_smul, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos hM] at hq
    exact (inv_mul_le_iff₀ hM).mp hq |>.trans_eq (mul_comm M _)

/-- The derivative of a polynomial composed with an affine map, at a point:
$(p \circ (sX + c))'(x) = s\,p'(sx + c)$. -/
private theorem derivative_eval_comp_affine {p : ℝ[X]} {s c x : ℝ} :
    (p.comp (C s * X + C c)).derivative.eval x = s * p.derivative.eval (s * x + c) := by
  rw [derivative_comp]
  simp only [eval_mul, eval_comp, eval_add, derivative_add, derivative_mul, derivative_C,
    derivative_X, mul_one, eval_C, eval_X, eval_zero, add_zero]
  ring

/-- Interval derivative bound for a bounded polynomial: if $a<b$, $M\ge0$ and a real
polynomial $p$ of degree at most $n$ satisfies $\lvert p(x)\rvert\le M$ on $[a,b]$, then
the bound is <!-- value polynomialDerivativeFactor n -->
$$\lvert p'(x)\rvert\le \frac{2n^2M}{b-a},\qquad x\in[a,b].$$
The transported Chebyshev polynomial attains this bound. -/
theorem abs_derivative_eval_le_of_forall_abs_eval_le {p : ℝ[X]} {n : ℕ} {a b M x : ℝ}
    (hp : p.degree ≤ n) (hab : a < b) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc a b, |p.eval t| ≤ M) (hx : x ∈ Icc a b) :
    |p.derivative.eval x| ≤ polynomialDerivativeFactor n * M / (b - a) := by
  have hd : 0 < b - a := sub_pos.mpr hab
  set q := p.comp (C ((b - a) / 2) * X + C ((b + a) / 2)) with hq
  have hqdeg : q.degree ≤ n := by
    apply degree_le_of_natDegree_le
    exact natDegree_comp_le.trans <|
      (Nat.mul_le_mul (natDegree_le_of_degree_le hp)
        (show (C ((b - a) / 2) * X + C ((b + a) / 2)).natDegree ≤ 1 by compute_degree!)).trans_eq
        (mul_one n)
  have hqb : ∀ t ∈ Icc (-1 : ℝ) 1, |q.eval t| ≤ M := by
    intro t ht
    have hmem : (b - a) / 2 * t + (b + a) / 2 ∈ Icc a b :=
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    simpa only [hq, eval_comp, eval_add, eval_mul, eval_C, eval_X] using hbound _ hmem
  let t := (2 * x - (b + a)) / (b - a)
  have ht : t ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hd).mpr (by linarith [hx.1]), (div_le_iff₀ hd).mpr (by linarith [hx.2])⟩
  have h := abs_derivative_eval_le_mul hqdeg hM ht hqb
  have harg : (b - a) / 2 * t + (b + a) / 2 = x := by
    dsimp [t]
    field_simp
    ring
  rw [hq, derivative_eval_comp_affine, harg, abs_mul, abs_of_pos (half_pos hd)] at h
  rw [polynomialDerivativeFactor_def, le_div_iff₀ hd]
  nlinarith [h]

/-- Polynomial Lipschitz estimate on an interval: if $a<b$, $M\ge0$ and $p$ has degree
at most $n$ and absolute value at most $M$ on $[a,b]$, then for $x,y\in[a,b]$,
the bound is <!-- value polynomialDerivativeFactor n -->
$$\lvert p(x)-p(y)\rvert\le\frac{2n^2M}{b-a}\lvert x-y\rvert.$$
This follows by the mean value theorem. -/
theorem abs_eval_sub_eval_le_of_forall_abs_eval_le {p : ℝ[X]} {n : ℕ} {a b M x y : ℝ}
    (hp : p.degree ≤ n) (hab : a < b) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc a b, |p.eval t| ≤ M) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |p.eval x - p.eval y| ≤ polynomialDerivativeFactor n * M / (b - a) * |x - y| := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => p.differentiableAt) (fun t ht => show ‖deriv p.eval t‖ ≤ _ by
      simpa only [Polynomial.deriv, Real.norm_eq_abs] using
        abs_derivative_eval_le_of_forall_abs_eval_le hp hab hM hbound ht) hy hx
  simpa only [Real.norm_eq_abs] using h

/-- The sharp Markov coefficient at the right endpoint of an interval: if $a<b$, $M\ge0$ and
a real polynomial $p$ of degree at most $n$ satisfies $\lvert p(t)\rvert\le M$ on $[a,b]$, then
$$\lvert p'(b)\rvert\le \frac{2n^2M}{b-a}.$$
The affine map from the interval $[-1,1]$ takes the endpoint $1$ to $b$.
The same sharp coefficient holds throughout the interval. -/
theorem abs_derivative_eval_right_le {p : ℝ[X]} {n : ℕ} {a b M : ℝ}
    (hp : p.degree ≤ n) (hab : a < b) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc a b, |p.eval t| ≤ M) :
    |p.derivative.eval b| ≤ 2 * (n : ℝ) ^ 2 * M / (b - a) := by
  simpa only [polynomialDerivativeFactor_def] using
    abs_derivative_eval_le_of_forall_abs_eval_le hp hab hM hbound (right_mem_Icc.mpr hab.le)

end NLAlib
