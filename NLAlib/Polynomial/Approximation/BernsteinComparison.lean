/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Polynomial.Approximation.MarkovEndpoint
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Comparison at one by alternating interpolation

At strictly decreasing nodes $v_0 > \cdots > v_n$ below one, the Lagrange weights at one
have signs $(-1)^k$. Thus an alternating majorant at the nodes gives a bound at one.
This comparison applies to the polynomial from the odd part in Bernstein's inequality.

## Main results

* `NLAlib.zero_lt_neg_one_pow_mul_prod_erase_of_strictAnti` gives the denominator sign.
* `NLAlib.abs_eval_one_le_of_alternating` compares the two interpolants at one.
-/

@[expose] public section

open Polynomial

namespace NLAlib

/-- For strictly decreasing nodes, exactly the $k$ factors with $j<k$ in the denominator
$\prod_{j\ne k}(v_k-v_j)$ are negative. -/
theorem zero_lt_neg_one_pow_mul_prod_erase_of_strictAnti {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hv : StrictAnti v) (k : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (k : ℕ) * ∏ j ∈ Finset.univ.erase k, (v k - v j) := by
  have hfilter : (Finset.univ.erase k).filter (fun j => j < k) = Finset.Iio k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩
  have hsign : (∏ j ∈ Finset.univ.erase k, if j < k then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ (k : ℕ) := by
    rw [Finset.prod_ite (f := fun _ => (-1 : ℝ)) (g := fun _ => (1 : ℝ)),
      Finset.prod_const, Finset.prod_const_one, mul_one, hfilter, Fin.card_Iio]
  rw [← hsign, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun j hj => ?_
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h | h
  · rw [if_pos h, neg_one_mul, neg_sub]
    exact sub_pos.mpr (hv h)
  · rw [if_neg h.not_gt, one_mul]
    exact sub_pos.mpr (hv h)

private theorem lagrangeBasis_eval_one_sign {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hv : StrictAnti v) (h1 : ∀ i, v i < 1) (k : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (k : ℕ) * (Lagrange.basis Finset.univ v k).eval 1 := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub,
    eval_X, Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine mul_pos ?_ (Finset.prod_pos fun j _ => sub_pos.mpr (h1 j))
  have h := inv_pos.mpr (zero_lt_neg_one_pow_mul_prod_erase_of_strictAnti hv k)
  rwa [mul_inv, ← inv_pow, inv_neg, inv_one, ← Finset.prod_inv_distrib] at h

private theorem eval_one_eq_sum_lagrange {n : ℕ} {v : Fin (n + 1) → ℝ} {p : ℝ[X]}
    (hp : p.degree ≤ ↑n) (hv : StrictAnti v) :
    p.eval 1 = ∑ i, p.eval (v i) * (Lagrange.basis Finset.univ v i).eval 1 := by
  have hdeg : p.degree < ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hp.trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  conv_lhs => rw [Lagrange.eq_interpolate hv.injective.injOn hdeg]
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]

/-- **Alternating comparison at one.** Suppose $p,q$ have degree at most $n$ and
$1>v_0>\cdots>v_n$. If $\lvert p(v_i)\rvert\le(-1)^i q(v_i)$ for every node, then
$\lvert p(1)\rvert\le q(1)$.
No printed source.
Result: bernstein-comparison -/
theorem abs_eval_one_le_of_alternating {n : ℕ} {p q : ℝ[X]} {v : Fin (n + 1) → ℝ}
    (hp : p.degree ≤ ↑n) (hq : q.degree ≤ ↑n) (hv : StrictAnti v) (h1 : ∀ i, v i < 1)
    (h : ∀ i, |p.eval (v i)| ≤ (-1 : ℝ) ^ (i : ℕ) * q.eval (v i)) :
    |p.eval 1| ≤ q.eval 1 := by
  rw [eval_one_eq_sum_lagrange hp hv, eval_one_eq_sum_lagrange hq hv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hpos := lagrangeBasis_eval_one_sign hv h1 i
  have hw := abs_of_pos hpos
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hw
  rw [abs_mul, hw]
  refine (mul_le_mul_of_nonneg_right (h i) hpos.le).trans_eq ?_
  rw [mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

end NLAlib
