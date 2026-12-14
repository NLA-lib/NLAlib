/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Polynomial.Approximation.MarkovEndpoint

/-!
# The odd part of a shifted cosine polynomial

For fixed $\theta$, decompose $p(\cos(\theta-t))$ into a polynomial in $\cos t$ and
$\sin t$ times another polynomial in $\cos t$. The recurrence for $p=Xr+c$ follows
from the addition formulas and $\sin^2 t=1-\cos^2 t$.

## Main results

* `NLAlib.exists_cos_odd_part` gives the polynomial representing the odd part, its degree
  bound and its value at one in terms of the derivative of $p$.
-/

@[expose] public section

open Polynomial Real

namespace NLAlib

private theorem natDegree_X_mul_le_succ {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (X * p).natDegree ≤ n + 1 := by
  rw [Nat.add_comm]
  exact natDegree_mul_le_of_le natDegree_X_le hp

/-- Track both parts through the recurrence. Bounding the degree of $Xq$ also handles
constant inputs, whose odd part vanishes. -/
private theorem exists_cos_parts {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (θ : ℝ) :
    ∃ e q : ℝ[X], e.natDegree ≤ n ∧ (X * q).natDegree ≤ n ∧
      (∀ t : ℝ, p.eval (cos (θ - t)) = e.eval (cos t) + sin t * q.eval (cos t)) ∧
      q.eval 1 = sin θ * p.derivative.eval (cos θ) := by
  induction n generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
    exact ⟨C (p.coeff 0), 0, by simp⟩
  | succ n ih =>
    have hr : p.divX.natDegree ≤ n := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    obtain ⟨e, q, he, hq, hrep, hder⟩ := ih hr
    have he1 : e.eval 1 = p.divX.eval (cos θ) := by
      simpa using (hrep 0).symm
    have hq' : q.natDegree ≤ n := by
      by_cases hz : q = 0
      · simp [hz]
      rw [natDegree_X_mul hz] at hq
      omega
    have hprod : ((1 - X ^ 2) * q).natDegree ≤ n + 1 := by
      rw [sub_mul, one_mul, sq, mul_assoc]
      exact (natDegree_sub_le _ _).trans
        (max_le (Nat.le_succ_of_le hq') (natDegree_X_mul_le_succ hq))
    have hodd : (C (cos θ) * (X * q) + C (sin θ) * e).natDegree ≤ n :=
      natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans hq)
        ((natDegree_C_mul_le ..).trans he)
    rw [← X_mul_divX_add p]
    refine ⟨C (cos θ) * (X * e) + C (sin θ) * ((1 - X ^ 2) * q) + C (p.coeff 0),
      C (cos θ) * (X * q) + C (sin θ) * e, ?_, natDegree_X_mul_le_succ hodd, ?_, ?_⟩
    · exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        ((natDegree_C_mul_le ..).trans (natDegree_X_mul_le_succ he))
        ((natDegree_C_mul_le ..).trans hprod)) (by simp)
    · intro t
      have hs : 1 - cos t ^ 2 = sin t ^ 2 := by linarith [sin_sq_add_cos_sq t]
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_pow, eval_one]
      rw [hrep, cos_sub, hs]
      ring
    · simp only [derivative_add, derivative_mul, derivative_C, derivative_X,
        eval_add, eval_mul, eval_C, eval_X, eval_one, eval_zero, hder, he1]
      ring

/-- If $p$ has degree at most $n+1$, the odd part of $p(\cos(\theta-t))$ is
$\sin t\,q(\cos t)$ for some $q$ of degree at most $n$. At the endpoint,
$q(1)=\sin\theta\,p'(\cos\theta)$. The identity holds even when $\sin t=0$. -/
theorem exists_cos_odd_part {n : ℕ} {p : ℝ[X]} (hp : p.degree ≤ ↑(n + 1)) (θ : ℝ) :
    ∃ q : ℝ[X], q.degree ≤ ↑n ∧
      (∀ t : ℝ, p.eval (Real.cos (θ - t)) - p.eval (Real.cos (θ + t)) =
        2 * Real.sin t * q.eval (Real.cos t)) ∧
      q.eval 1 = Real.sin θ * p.derivative.eval (Real.cos θ) := by
  obtain ⟨e, q, _, hq, hrep, hder⟩ := exists_cos_parts (natDegree_le_of_degree_le hp) θ
  refine ⟨q, degree_le_of_natDegree_le ?_, ?_, hder⟩
  · by_cases hz : q = 0
    · simp [hz]
    rw [natDegree_X_mul hz] at hq
    omega
  · intro t
    have hneg := hrep (-t)
    rw [sub_neg_eq_add, cos_neg, sin_neg] at hneg
    rw [hrep, hneg]
    ring

end NLAlib
