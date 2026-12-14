/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Polynomial.Approximation.BernsteinComparison
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import NLAlib.Polynomial.Chebyshev.Residual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The derivative Lebesgue bound of the Chebyshev extrema on an endpoint strip

For $n \ge 1$, let $v_k = \cos(k\pi/n)$ and let $\ell_k$ be the Lagrange basis
at these nodes. On $[1 - 2/(3n^2), 1)$ the signs of the derivatives alternate.
A lower bound on the gaps $1-v_k$ controls the reciprocal sum in the product rule.
Since $T_n(v_k) = (-1)^k$, differentiating the interpolant gives

$$\sum_k \lvert\ell_k'(x)\rvert = \sum_k (-1)^k \ell_k'(x) = T_n'(x) \le n^2.$$

## Main results

* `NLAlib.zero_lt_neg_one_pow_mul_eval_derivative_basis_chebNode_two_thirds` gives the signs
  on the half-open strip.
* `NLAlib.sum_abs_lagrangeBasis_chebNode_deriv_le_two_thirds` bounds the derivative sum there.
* `NLAlib.abs_derivative_eval_le_sq_of_strip_two_thirds` combines this with the endpoint theorem
  to give Markov's inequality on $[1 - 2/(3n^2), 1]$.
* `NLAlib.abs_derivative_eval_le_sq_of_abs_mem_strip_two_thirds` covers both ends by reflection.
* `NLAlib.abs_derivative_eval_le_sq_of_bernstein` reduces the full interval to the Bernstein
  estimate in the interior.
-/

@[expose] public section

open Polynomial Set Real

namespace NLAlib

/-- The Chebyshev extrema `v k = cos (k π / n)`, the nodes of the derivative Lebesgue bound.
At `n = 0` the single node is `1`. -/
noncomputable def chebNode (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  Real.cos ((k : ℝ) * π / n)

@[simp]
theorem chebNode_zero (n : ℕ) : chebNode n 0 = 1 := by
  simp [chebNode]

theorem chebNode_last {n : ℕ} (hn : 0 < n) : chebNode n (Fin.last n) = -1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h : ((Fin.last n : Fin (n + 1)) : ℝ) * π / n = π := by
    rw [Fin.val_last]
    field_simp
  rw [chebNode, h, Real.cos_pi]

theorem chebNode_mem_Icc (n : ℕ) (k : Fin (n + 1)) : chebNode n k ∈ Icc (-1 : ℝ) 1 := by
  rw [chebNode]
  refine ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- The one-sided bound $1 - \cos\theta \ge 2\theta^2/\pi^2$ on $[0, \pi]$, from Jordan's
inequality $\sin u \ge 2u/\pi$ on $[0, \pi/2]$ at the half angle. -/
private theorem one_sub_cos_ge {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    2 * θ ^ 2 / π ^ 2 ≤ 1 - Real.cos θ := by
  have hu0 : 0 ≤ θ / 2 := by linarith
  have hu1 : θ / 2 ≤ π / 2 := by linarith
  have hsin : 2 / π * (θ / 2) ≤ Real.sin (θ / 2) := Real.mul_le_sin hu0 hu1
  have hnn : 0 ≤ 2 / π * (θ / 2) := by positivity
  have hsq : (2 / π * (θ / 2)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by nlinarith
  have hkey : (2 / π * (θ / 2)) ^ 2 = θ ^ 2 / π ^ 2 := by
    field_simp
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have hs : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (θ / 2)
    have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [show θ = θ / 2 + θ / 2 by ring]
      rw [Real.cos_add]
      ring
    nlinarith [hs]
  have hθ : 2 * θ ^ 2 / π ^ 2 = 2 * (2 / π * (θ / 2)) ^ 2 := by
    rw [hkey]
    ring
  rw [hθ, hcos]
  nlinarith [hsq]

/-- Reverse the orientation of the library's increasing extrema on $[-1,1]$. -/
theorem chebNode_eq_neg_chebyshevExtremum (n : ℕ) (k : Fin (n + 1)) :
    chebNode n k = -chebyshevExtremum (-1) 1 n k := by
  norm_num [chebNode, chebyshevExtremum]

/-- The nodes decrease strictly. -/
theorem chebNode_strictAnti {n : ℕ} : StrictAnti (chebNode n) := by
  intro i j hij
  rw [chebNode_eq_neg_chebyshevExtremum, chebNode_eq_neg_chebyshevExtremum]
  exact neg_lt_neg (strictMono_chebyshevExtremum (by norm_num : (-1 : ℝ) < 1) n hij)

/-- The nodes are distinct. -/
theorem chebNode_injective {n : ℕ} : Function.Injective (chebNode n) :=
  (chebNode_strictAnti (n := n)).injective

/-- The distances from the right endpoint are at least $2j^2/n^2$: at the half angle,
$1 - \cos(j\pi/n) = 2\sin^2(j\pi/2n) \ge 2j^2/n^2$. -/
theorem two_mul_sq_div_le_one_sub_chebNode {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n) : 2 * (j : ℝ) ^ 2 / n ^ 2 ≤ 1 - chebNode n ⟨j, by omega⟩ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj' : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hθ0 : 0 ≤ (j : ℝ) * π / n := by positivity
  have hθπ : (j : ℝ) * π / n ≤ π := by
    rw [div_le_iff₀ hn']
    nlinarith [Real.pi_pos]
  have h := one_sub_cos_ge hθ0 hθπ
  have hval : chebNode n ⟨j, by omega⟩ = Real.cos ((j : ℝ) * π / n) := rfl
  rw [hval]
  have hkey : 2 * ((j : ℝ) * π / n) ^ 2 / π ^ 2 = 2 * (j : ℝ) ^ 2 / n ^ 2 := by
    field_simp
  linarith [hkey ▸ h]

/-- The node `v j = cos (j π/n)` read on natural numbers, with the value `0` outside the range
$j \le n$. This is the form in which the gap sums are indexed. -/
private noncomputable def chebNodeNat (n j : ℕ) : ℝ :=
  if h : j ≤ n then chebNode n ⟨j, by omega⟩ else 0

private theorem chebNodeNat_of_le {n j : ℕ} (h : j ≤ n) :
    chebNodeNat n j = chebNode n ⟨j, by omega⟩ := by
  rw [chebNodeNat, dif_pos h]

/-- The gap estimate in the natural-number indexing. -/
private theorem two_mul_sq_div_le_one_sub_chebNodeNat {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n) : 2 * (j : ℝ) ^ 2 / n ^ 2 ≤ 1 - chebNodeNat n j := by
  rw [chebNodeNat_of_le hjn]
  exact two_mul_sq_div_le_one_sub_chebNode hn hj hjn

/-! ### The telescoping estimate -/

/-- The gap weights are positive. -/
private theorem two_mul_sq_sub_half_pos (j : ℕ) : (0 : ℝ) < 2 * ((j : ℝ) + 1) ^ 2 - 1 / 2 := by
  have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (j : ℝ) := by positivity
    linarith
  nlinarith [sq_nonneg ((j : ℝ) + 1), h1]

/-- The telescoping identity `Σ_{j<m} (1/(2j+1) - 1/(2j+3)) = 1 - 1/(2m+1)`. -/
private theorem sum_range_inv_two_mul_add_one_sub (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 3)) =
      1 - 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    ring

/-- The gap weights telescope: `Σ_{j=1}^{n} 1/(2 j² - 1/2) = 1 - 1/(2n+1) < 1`. -/
private theorem sum_range_inv_two_mul_sq_sub_half_lt (n : ℕ) :
    ∑ j ∈ Finset.range n, 1 / (2 * ((j : ℝ) + 1) ^ 2 - 1 / 2) < 1 := by
  have hterm : ∀ j : ℕ, 1 / (2 * ((j : ℝ) + 1) ^ 2 - 1 / 2) =
      1 / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 3) := by
    intro j
    have h1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (j : ℝ) + 3 ≠ 0 := by positivity
    have h3 : 2 * ((j : ℝ) + 1) ^ 2 - 1 / 2 ≠ 0 := ne_of_gt (two_mul_sq_sub_half_pos j)
    have hkey : 2 * ((j : ℝ) + 1) ^ 2 - 1 / 2 =
        (2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3) / 2 := by ring
    rw [hkey]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, sum_range_inv_two_mul_add_one_sub]
  have : (0 : ℝ) < 1 / (2 * (n : ℝ) + 1) := by positivity
  linarith

/-- The strip estimate for the gaps: on $[1 - 2/(3n^2), 1)$ the sum of the reciprocals of the
distances from $x$ to the nodes below $1$ is less than $1/(1-x)$. Each term is bounded by the gap
estimate $1-v_j\ge 2j^2/n^2$. For $j\ge 1$, replacing $1/2$ by $2/3$ in the denominator
$2j^2-1/2$ increases its reciprocal by a factor of at most $9/8$. -/
private theorem sum_range_inv_sub_chebNodeNat_lt {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx0 : 1 - 2 / (3 * (n : ℝ) ^ 2) ≤ x) (hx1 : x < 1) :
    ∑ j ∈ Finset.range n, (x - chebNodeNat n (j + 1))⁻¹ < 1 / (1 - x) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < n ^ 2 := by positivity
  have hx1' : (0 : ℝ) < 1 - x := by linarith
  have hterm : ∀ j ∈ Finset.range n,
      (x - chebNodeNat n (j + 1))⁻¹ ≤
        (9 / 8 * n ^ 2) * (1 / (2 * ((j : ℝ) + 1) ^ 2 - 1 / 2)) := by
    intro j hj
    have hjn : j + 1 ≤ n := by simpa using Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hgap := two_mul_sq_div_le_one_sub_chebNodeNat hn (by omega : 1 ≤ j + 1) hjn
    push_cast at hgap
    have hden : (2 * ((j : ℝ) + 1) ^ 2 - 1 / 2) / (9 / 8 * n ^ 2) ≤
        x - chebNodeNat n (j + 1) := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hn2] at hgap
      have hstrip : 1 - x ≤ 2 / (3 * (n : ℝ) ^ 2) := by linarith
      rw [le_div_iff₀ (by positivity)] at hstrip
      nlinarith [(Nat.cast_nonneg (α := ℝ) j), sq_nonneg (j : ℝ)]
    have hpos := div_pos (two_mul_sq_sub_half_pos j)
      (by positivity : (0 : ℝ) < 9 / 8 * n ^ 2)
    exact (inv_anti₀ hpos hden).trans_eq (by rw [inv_div, div_eq_mul_one_div])
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have htel := sum_range_inv_two_mul_sq_sub_half_lt n
  have hlt := hsum.trans_lt (mul_lt_mul_of_pos_left htel
    (by positivity : (0 : ℝ) < 9 / 8 * n ^ 2))
  refine hlt.trans_le ?_
  rw [le_div_iff₀ hx1']
  have hstrip : 1 - x ≤ 2 / (3 * (n : ℝ) ^ 2) := by linarith
  rw [le_div_iff₀ (by positivity)] at hstrip
  linarith

/-! ### The derivative of the Lagrange basis -/

/-- The product rule for a product of linear factors, evaluated at a point:
`d/dx ∏ j ∈ s, (x - a j) = Σ j ∈ s, ∏ m ∈ s.erase j, (x - a m)`. -/
private theorem derivative_prod_X_sub_C_eval {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (x : ℝ) :
    (∏ j ∈ s, ((X : ℝ[X]) - C (a j))).derivative.eval x =
      ∑ j ∈ s, ∏ m ∈ s.erase j, (x - a m) := by
  classical
  set P : ℝ[X] := ∏ j ∈ s, ((X : ℝ[X]) - C (a j)) with hP
  have hfun : ∀ y : ℝ, P.eval y = ∏ j ∈ s, (y - a j) := by
    intro y
    rw [hP]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hderiv : HasDerivAt (fun y => ∏ j ∈ s, (y - a j))
      (∑ j ∈ s, ∏ m ∈ s.erase j, (x - a m)) x := by
    have h := HasDerivAt.fun_finsetProd (u := s) (f := fun j y => y - a j)
      (f' := fun _ => (1 : ℝ)) (x := x)
      (fun j _ => by simpa using (hasDerivAt_id x).sub_const (a j))
    simpa using h
  have hP' : HasDerivAt (fun y => P.eval y) (P.derivative.eval x) x :=
    Polynomial.hasDerivAt P x
  have hcongr : (fun y => P.eval y) = fun y => ∏ j ∈ s, (y - a j) := funext hfun
  rw [hcongr] at hP'
  exact hP'.unique hderiv

/-- The logarithmic-derivative identity for a product of linear factors:
`Σ j ∈ s, ∏ m ∈ s.erase j, (x - a m) = (∏ m ∈ s, (x - a m)) * Σ j ∈ s, (x - a j)⁻¹`. -/
private theorem sum_prod_erase_eq_prod_mul_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ)
    {x : ℝ} (hx : ∀ j ∈ s, x ≠ a j) :
    ∑ j ∈ s, ∏ m ∈ s.erase j, (x - a m) = (∏ m ∈ s, (x - a m)) * ∑ j ∈ s, (x - a j)⁻¹ := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : x - a j ≠ 0 := sub_ne_zero.mpr (hx j hj)
  field_simp
  exact Finset.prod_erase_mul s (fun m => x - a m) hj

/-- The Lagrange basis of the Chebyshev nodes as an explicit product: the product of the
divisors is the nodal product times the monic polynomial with those roots. -/
theorem basis_chebNode_eq_prod {n : ℕ} (k : Fin (n + 1)) :
    Lagrange.basis Finset.univ (chebNode n) k =
      C ((∏ j ∈ Finset.univ.erase k, (chebNode n k - chebNode n j))⁻¹) *
        ∏ j ∈ Finset.univ.erase k, ((X : ℝ[X]) - C (chebNode n j)) := by
  classical
  rw [Lagrange.basis]
  simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, ← Finset.prod_inv_distrib,
    ← map_prod]

/-- The derivative of a Lagrange basis polynomial of the Chebyshev nodes:
$$\ell_k'(x) = \frac{1}{\prod_{j \ne k}(v_k - v_j)}
  \Bigl(\prod_{j \ne k}(x - v_j)\Bigr)\Bigl(\sum_{j \ne k}(x - v_j)^{-1}\Bigr),$$
for `x` off the nodes. The three factors are the nodal product, the product of the distances from
`x` to the other nodes, and the sum of their reciprocals; each has a known sign on the strip. -/
theorem eval_derivative_basis_chebNode {n : ℕ} (k : Fin (n + 1)) {x : ℝ}
    (hx : ∀ j, x ≠ chebNode n j) :
    (Lagrange.basis Finset.univ (chebNode n) k).derivative.eval x =
      (∏ j ∈ Finset.univ.erase k, (chebNode n k - chebNode n j))⁻¹ *
        ((∏ j ∈ Finset.univ.erase k, (x - chebNode n j)) *
          ∑ j ∈ Finset.univ.erase k, (x - chebNode n j)⁻¹) := by
  classical
  rw [basis_chebNode_eq_prod, Polynomial.derivative_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C, derivative_prod_X_sub_C_eval,
    sum_prod_erase_eq_prod_mul_sum (Finset.univ.erase k) (chebNode n) (fun j _ => hx j)]

/-! ### The sign of the Lagrange derivative on the strip -/

/-- On the strip, the node $v_1$ is strictly left of $1 - 2/(3n^2)$. -/
private theorem chebNode_one_lt {n : ℕ} (hn : 1 ≤ n) :
    chebNode n ⟨1, by omega⟩ < 1 - 2 / (3 * (n : ℝ) ^ 2) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hgap := two_mul_sq_div_le_one_sub_chebNode hn0 (Nat.le_refl 1) hn
  have hlt : (2 : ℝ) / (3 * (n : ℝ) ^ 2) < 2 / (n : ℝ) ^ 2 := by
    rw [show (2 : ℝ) / (3 * (n : ℝ) ^ 2) = (2 / 3) / (n : ℝ) ^ 2 by ring]
    exact div_lt_div_of_pos_right (by norm_num) hn2
  norm_num at hgap
  linarith

/-- The node `v ⟨1, _⟩` is `cos (π/n)`. -/
theorem chebNode_one {n : ℕ} (hn : 1 ≤ n) : chebNode n ⟨1, by omega⟩ = Real.cos (π / n) := by
  simp [chebNode]

/-- On the strip, every node other than `1` is to the left of `x`. -/
private theorem chebNode_lt_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 1 - 2 / (3 * (n : ℝ) ^ 2) ≤ x) {j : Fin (n + 1)} (hj : j ≠ 0) :
    chebNode n j < x := by
  classical
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
    have h : 1 ≤ (j : ℕ) := by
      rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
      · exact absurd (Fin.ext (by simpa using h)) hj
      · exact h
    exact_mod_cast h
  have harg1 : (0 : ℝ) ≤ π / n := by positivity
  have harg2 : (j : ℝ) * π / n ≤ π := by
    rw [div_le_iff₀ hn']
    have hjn : (j : ℝ) ≤ n := by
      have : (j : ℕ) ≤ n := by omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]
  have harg3 : π / n ≤ (j : ℝ) * π / n := by
    rw [show (j : ℝ) * π / n = (j : ℝ) * (π / n) by ring]
    calc π / n = 1 * (π / n) := (one_mul _).symm
      _ ≤ (j : ℝ) * (π / n) :=
          mul_le_mul_of_nonneg_right hj1 (by positivity)
  have hcos : Real.cos ((j : ℝ) * π / n) ≤ Real.cos (π / n) :=
    Real.cos_le_cos_of_nonneg_of_le_pi harg1 harg2 harg3
  have h1 : chebNode n ⟨1, by omega⟩ = Real.cos (π / n) := chebNode_one hn
  have hlt := chebNode_one_lt hn
  rw [h1] at hlt
  have hval : chebNode n j = Real.cos ((j : ℝ) * π / n) := rfl
  rw [hval]
  exact lt_of_le_of_lt hcos (lt_of_lt_of_le hlt hx0)

/-- The product of the distances from `x` to the nodes other than `k` is positive when `k = 0`. -/
private theorem chebNode_prod_sub_pos_of_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 1 - 2 / (3 * (n : ℝ) ^ 2) ≤ x) {k : Fin (n + 1)} (hk : k = 0) :
    0 < ∏ j ∈ Finset.univ.erase k, (x - chebNode n j) := by
  refine Finset.prod_pos fun j hj => ?_
  have hj0 : j ≠ 0 := by
    rw [← hk]
    exact (Finset.mem_erase.mp hj).1
  have := chebNode_lt_of_ne_zero (x := x) hn hx0 hj0
  linarith

/-- The product of the distances from `x` to the nodes other than `k` is negative when `k ≠ 0`:
the factor `x - 1` is negative and all others are positive. -/
private theorem chebNode_prod_sub_neg_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 1 - 2 / (3 * (n : ℝ) ^ 2) ≤ x) (hx1 : x < 1) {k : Fin (n + 1)}
    (hk : k ≠ 0) : ∏ j ∈ Finset.univ.erase k, (x - chebNode n j) < 0 := by
  have hmem : (0 : Fin (n + 1)) ∈ Finset.univ.erase k :=
    Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩
  rw [← Finset.prod_erase_mul (Finset.univ.erase k) (fun j => x - chebNode n j) hmem]
  have hzero : chebNode n 0 = 1 := chebNode_zero n
  have hneg : x - chebNode n 0 < 0 := by rw [hzero]; linarith
  refine mul_neg_of_pos_of_neg (Finset.prod_pos fun j hj => ?_) hneg
  have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
  have := chebNode_lt_of_ne_zero (x := x) hn hx0 hj0
  linarith

/-- The sum of the reciprocal distances is positive when `k = 0`. -/
private theorem chebNode_sum_inv_sub_pos_of_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 1 - 2 / (3 * (n : ℝ) ^ 2) ≤ x) {k : Fin (n + 1)} (hk : k = 0) :
    0 < ∑ j ∈ Finset.univ.erase k, (x - chebNode n j)⁻¹ := by
  refine Finset.sum_pos (fun j hj => ?_) ⟨⟨1, by omega⟩, ?_⟩
  · have hj0 : j ≠ 0 := by rw [← hk]; exact (Finset.mem_erase.mp hj).1
    have := chebNode_lt_of_ne_zero (x := x) hn hx0 hj0
    exact inv_pos.mpr (by linarith)
  · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    rw [hk] at h
    exact absurd (congrArg Fin.val h) (by simp)

/-- The strip estimate, indexed by the node set: on $[1 - 2/(3n^2), 1)$ the sum of the
reciprocals of the distances from $x$ to the nodes below $1$ is less than $1/(1-x)$. -/
private theorem sum_inv_sub_chebNode_univ_lt {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx0 : 1 - 2 / (3 * (n : ℝ) ^ 2) ≤ x) (hx1 : x < 1) :
    ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (x - chebNode n j)⁻¹ < 1 / (1 - x) := by
  classical
  have hbij : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (x - chebNode n j)⁻¹ =
      ∑ i ∈ Finset.range n, (x - chebNodeNat n (i + 1))⁻¹ := by
    have hpos : ∀ j ∈ Finset.univ.erase (0 : Fin (n + 1)), 1 ≤ j.val := by
      intro j hj
      have h1 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      rcases Nat.eq_zero_or_pos j.val with h | h
      · exact absurd (Fin.ext (by simpa using h)) h1
      · exact h
    refine Finset.sum_bij (fun j _ => j.val - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range]
      have := j.isLt
      have := hpos j hj
      omega
    · intro j1 h1 j2 h2 heq
      have hp1 := hpos j1 h1
      have hp2 := hpos j2 h2
      exact Fin.ext (by omega)
    · intro i hi
      refine ⟨⟨i + 1, by simp only [Finset.mem_range] at hi; omega⟩,
        Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
      exact fun h => absurd (congrArg Fin.val h) (by simp)
    · intro j hj
      have hp := hpos j hj
      rw [show j.val - 1 + 1 = j.val by omega,
        chebNodeNat_of_le (by omega : j.val ≤ n)]
  rw [hbij]
  exact sum_range_inv_sub_chebNodeNat_lt hn hx0 hx1

/-- The sum of the reciprocal distances is negative when `k ≠ 0`: the term `(x - 1)⁻¹` dominates
the whole sum of the remaining reciprocal distances, by the strip estimate. -/
private theorem chebNode_sum_inv_sub_neg_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 1 - 2 / (3 * (n : ℝ) ^ 2) ≤ x) (hx1 : x < 1) {k : Fin (n + 1)} (hk : k ≠ 0) :
    ∑ j ∈ Finset.univ.erase k, (x - chebNode n j)⁻¹ < 0 := by
  classical
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hk0 : k ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
  have hzero : (0 : Fin (n + 1)) ∈ Finset.univ := Finset.mem_univ _
  have hA : ∑ j ∈ Finset.univ.erase k, (x - chebNode n j)⁻¹ =
      (∑ j ∈ Finset.univ, (x - chebNode n j)⁻¹) - (x - chebNode n k)⁻¹ := by
    have := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1)))
      (fun j => (x - chebNode n j)⁻¹) hk0
    linarith
  have hB : (∑ j ∈ Finset.univ, (x - chebNode n j)⁻¹) =
      (∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (x - chebNode n j)⁻¹) +
        (x - chebNode n 0)⁻¹ := by
    have := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1)))
      (fun j => (x - chebNode n j)⁻¹) (a := (0 : Fin (n + 1))) hzero
    linarith
  have hstrip := sum_inv_sub_chebNode_univ_lt hn0 hx0 hx1
  have hf0 : (x - chebNode n 0)⁻¹ = -(1 / (1 - x)) := by
    rw [chebNode_zero, show x - 1 = -(1 - x) by ring, inv_neg, one_div]
  have hfk : 0 < (x - chebNode n k)⁻¹ := by
    have hlt := chebNode_lt_of_ne_zero hn1 hx0 hk
    exact inv_pos.mpr (by linarith)
  have hx1' : (0 : ℝ) < 1 - x := by linarith
  rw [hA, hB, hf0]
  have h2 : (1 : ℝ) / (1 - x) = (1 - x)⁻¹ := by rw [one_div]
  rw [h2] at hstrip ⊢
  linarith

/-- The square of `(-1)^m` is one. -/
private theorem neg_one_pow_mul_self (m : ℕ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  have h : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  nlinarith [h]

/-- The derivative signs of the Chebyshev Lagrange basis on the endpoint strip: for $n \ge 1$ and
$x \in [1 - 2/(3n^2), 1)$ the derivatives of the Lagrange basis alternate in sign,
$(-1)^k \ell_k'(x) > 0$. This is the sign pattern that makes the derivative Lebesgue function
equal $T_n'$ on the strip. -/
theorem zero_lt_neg_one_pow_mul_eval_derivative_basis_chebNode_two_thirds
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 1 - 2 / (3 * (n : ℝ) ^ 2) ≤ x) (hx1 : x < 1) (k : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (k : ℕ) * (Lagrange.basis Finset.univ (chebNode n) k).derivative.eval x := by
  classical
  have hn1 : 1 ≤ n := by omega
  -- `x` is off the nodes
  have hx : ∀ j, x ≠ chebNode n j := by
    intro j hxj
    rcases eq_or_ne j 0 with h | h
    · subst h
      rw [chebNode_zero] at hxj
      linarith
    · have hlt := chebNode_lt_of_ne_zero hn1 hx0 h
      linarith [hlt, hxj ▸ hlt]
  -- the nodal product has sign `(-1)^k`
  have hD : 0 < (-1 : ℝ) ^ (k : ℕ) *
      (∏ j ∈ Finset.univ.erase k, (chebNode n k - chebNode n j))⁻¹ := by
    have hpos := zero_lt_neg_one_pow_mul_prod_erase_of_strictAnti chebNode_strictAnti k
    have hkey : (-1 : ℝ) ^ (k : ℕ) *
        (∏ j ∈ Finset.univ.erase k, (chebNode n k - chebNode n j))⁻¹ =
        ((-1 : ℝ) ^ (k : ℕ) *
          ∏ j ∈ Finset.univ.erase k, (chebNode n k - chebNode n j))⁻¹ := by
      rw [mul_inv]
      congr 1
      exact (inv_eq_of_mul_eq_one_left (neg_one_pow_mul_self (k : ℕ))).symm
    rw [hkey]
    exact inv_pos.mpr hpos
  -- the product of the distances and the sum of their reciprocals have the same sign
  have hWS : 0 < (∏ j ∈ Finset.univ.erase k, (x - chebNode n j)) *
      ∑ j ∈ Finset.univ.erase k, (x - chebNode n j)⁻¹ := by
    rcases eq_or_ne k 0 with hk | hk
    · exact mul_pos (chebNode_prod_sub_pos_of_eq_zero hn1 hx0 hk)
        (chebNode_sum_inv_sub_pos_of_eq_zero hn1 hx0 hk)
    · exact mul_pos_of_neg_of_neg (chebNode_prod_sub_neg_of_ne_zero hn1 hx0 hx1 hk)
        (chebNode_sum_inv_sub_neg_of_ne_zero hn hx0 hx1 hk)
  rw [eval_derivative_basis_chebNode k hx]
  rw [show (-1 : ℝ) ^ (k : ℕ) * ((∏ j ∈ Finset.univ.erase k,
        (chebNode n k - chebNode n j))⁻¹ *
        ((∏ j ∈ Finset.univ.erase k, (x - chebNode n j)) *
          ∑ j ∈ Finset.univ.erase k, (x - chebNode n j)⁻¹)) =
      ((-1 : ℝ) ^ (k : ℕ) * (∏ j ∈ Finset.univ.erase k,
        (chebNode n k - chebNode n j))⁻¹) *
        ((∏ j ∈ Finset.univ.erase k, (x - chebNode n j)) *
          ∑ j ∈ Finset.univ.erase k, (x - chebNode n j)⁻¹) from by ring]
  exact mul_pos hD hWS

/-! ### The derivative Lebesgue bound on the strip -/

/-- At the Chebyshev extrema the Chebyshev polynomial takes the alternating signs `(-1)^k`. -/
theorem eval_T_chebNode {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    (Chebyshev.T ℝ (n : ℤ)).eval (chebNode n k) = (-1 : ℝ) ^ (k : ℕ) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [chebNode, Chebyshev.T_real_cos]
  have harg : (n : ℤ) * ((k : ℝ) * π / n) = ((k : ℕ) : ℝ) * π := by
    push_cast
    field_simp
  rw [harg, Real.cos_nat_mul_pi]

/-- `T n` is the signed sum of the Lagrange basis of its extrema. -/
theorem T_eq_sum_mul_basis_chebNode {n : ℕ} (hn : 1 ≤ n) :
    (Chebyshev.T ℝ (n : ℤ)) =
      ∑ k : Fin (n + 1), C ((-1 : ℝ) ^ (k : ℕ)) * Lagrange.basis Finset.univ (chebNode n) k := by
  classical
  have hinj : Set.InjOn (chebNode n) (Finset.univ : Finset (Fin (n + 1))) :=
    fun a _ b _ h => chebNode_injective h
  have hdeg : (Chebyshev.T ℝ (n : ℤ)).degree <
      ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin, Chebyshev.degree_T]
    simp only [Int.natAbs_natCast]
    exact_mod_cast Nat.lt_succ_self n
  conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
  rw [Lagrange.interpolate_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [eval_T_chebNode hn k]

/-- The derivative of `T n` is the signed sum of the derivatives of the Lagrange basis. -/
theorem eval_derivative_T_eq_sum {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (Chebyshev.T ℝ (n : ℤ)).derivative.eval x =
      ∑ k : Fin (n + 1),
        (-1 : ℝ) ^ (k : ℕ) * (Lagrange.basis Finset.univ (chebNode n) k).derivative.eval x := by
  have h2 : (Chebyshev.T ℝ (n : ℤ)).derivative =
      ∑ k : Fin (n + 1), C ((-1 : ℝ) ^ (k : ℕ)) *
        (Lagrange.basis Finset.univ (chebNode n) k).derivative := by
    conv_lhs => rw [T_eq_sum_mul_basis_chebNode (n := n) hn]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => derivative_C_mul _ _
  have h := congrArg (fun p : ℝ[X] => p.eval x) h2
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] using h

/-- The derivative Lebesgue bound of the Chebyshev extrema on the endpoint strip: for $n \ge 1$
and $x \in [1 - 2/(3n^2), 1)$ the derivative Lebesgue function of the extrema is at most $n^2$.
The signs of the Lagrange derivatives alternate on the strip, so the sum of their absolute values
is $T_n'(x)$, and $\lvert T_n' \rvert \le T_n'(1) = n^2$ on $[-1,1]$. -/
theorem sum_abs_lagrangeBasis_chebNode_deriv_le_two_thirds {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 1 - 2 / (3 * (n : ℝ) ^ 2) ≤ x) (hx1 : x < 1) :
    ∑ k : Fin (n + 1),
      |(Lagrange.basis Finset.univ (chebNode n) k).derivative.eval x| ≤ (n : ℝ) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have habs : ∀ k : Fin (n + 1),
      |(Lagrange.basis Finset.univ (chebNode n) k).derivative.eval x| =
        (-1 : ℝ) ^ (k : ℕ) * (Lagrange.basis Finset.univ (chebNode n) k).derivative.eval x := by
    intro k
    have h := zero_lt_neg_one_pow_mul_eval_derivative_basis_chebNode_two_thirds hn hx0 hx1 k
    have h1 : |(-1 : ℝ) ^ (k : ℕ)| = 1 := by
      rw [abs_pow]
      simp
    calc |(Lagrange.basis Finset.univ (chebNode n) k).derivative.eval x| =
          1 * |(Lagrange.basis Finset.univ (chebNode n) k).derivative.eval x| := (one_mul _).symm
      _ = |(-1 : ℝ) ^ (k : ℕ)| *
            |(Lagrange.basis Finset.univ (chebNode n) k).derivative.eval x| := by rw [h1]
      _ = |(-1 : ℝ) ^ (k : ℕ) *
            (Lagrange.basis Finset.univ (chebNode n) k).derivative.eval x| := by rw [abs_mul]
      _ = (-1 : ℝ) ^ (k : ℕ) *
            (Lagrange.basis Finset.univ (chebNode n) k).derivative.eval x := abs_of_pos h
  rw [Finset.sum_congr rfl fun k _ => habs k,
    ← eval_derivative_T_eq_sum hn1 x]
  have hxabs : |x| ≤ 1 := by
    rw [abs_le]
    constructor
    · have hpos : (0 : ℝ) < 2 / (3 * (n : ℝ) ^ 2) := by positivity
      have hle : (2 : ℝ) / (3 * (n : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          nlinarith
        linarith
      linarith
    · linarith
  have hb := Chebyshev.abs_iterate_derivative_T_real_le (n : ℤ) 1 hxabs
  simp only [Function.iterate_one] at hb
  have hone : (Chebyshev.T ℝ (n : ℤ)).derivative.eval 1 = (n : ℝ) ^ 2 := by
    rw [Chebyshev.derivative_T_eval_one]
    push_cast
    ring
  rw [hone] at hb
  exact le_trans (le_abs_self _) hb

/-- Markov's inequality on the endpoint strip: a real polynomial of degree at most $n$ that is
bounded by one on $[-1,1]$ has $\lvert p'(x) \rvert \le n^2$ for $x \in [1 - 2/(3n^2), 1]$.
Lagrange interpolation at the Chebyshev extrema is exact, and the derivative Lebesgue function of
the extrema is at most $n^2$ below the endpoint
(`NLAlib.sum_abs_lagrangeBasis_chebNode_deriv_le_two_thirds`). -/
theorem abs_derivative_eval_le_sq_of_strip_two_thirds {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.degree ≤ n)
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) {x : ℝ}
    (hx0 : 1 - 2 / (3 * (n : ℝ) ^ 2) ≤ x) (hx1 : x ≤ 1) :
    |p.derivative.eval x| ≤ (n : ℝ) ^ 2 := by
  rcases hx1.eq_or_lt with rfl | hlt
  · exact abs_derivative_eval_one_le_sq_of_forall_abs_eval_le_one hp hbound
  exact (abs_derivative_eval_le_sum_lagrange (chebNode_mem_Icc n)
    chebNode_injective hp hbound x).trans
      (sum_abs_lagrangeBasis_chebNode_deriv_le_two_thirds hn hx0 hlt)

/-- Markov's inequality on both closed endpoint strips by reflection. -/
theorem abs_derivative_eval_le_sq_of_abs_mem_strip_two_thirds {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.degree ≤ n) (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) {x : ℝ}
    (hx : |x| ∈ Icc (1 - 2 / (3 * (n : ℝ) ^ 2)) 1) :
    |p.derivative.eval x| ≤ (n : ℝ) ^ 2 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    exact abs_derivative_eval_le_sq_of_strip_two_thirds hn hp hbound hx.1 hx.2
  · rw [abs_of_nonpos h] at hx
    simpa only [neg_neg] using abs_derivative_eval_neg_le_of_forall (x := -x)
      (fun _ hq hb => abs_derivative_eval_le_sq_of_strip_two_thirds hn hq hb hx.1 hx.2) hp hbound

/-! ### Combining the endpoint and interior estimates -/

/-- For $n\ge 2$, the complement of the two strips satisfies $1-x^2\ge 1/n^2$. -/
private theorem one_div_sq_le_one_sub_sq {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : |x| ≤ 1 - 2 / (3 * (n : ℝ) ^ 2)) :
    1 / (n : ℝ) ^ 2 ≤ 1 - x ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by nlinarith
  have hwidth : 1 / (n : ℝ) ^ 2 ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  rw [show 2 / (3 * (n : ℝ) ^ 2) = 2 / 3 * (1 / (n : ℝ) ^ 2) by ring] at hx
  have hsq := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hsq
  nlinarith [mul_nonneg (one_div_pos.mpr hpos).le (sub_nonneg.mpr hwidth)]

/-- For a polynomial of degree at most $n$ bounded in absolute value by one on $[-1,1]$,
the Bernstein bound $(1-x^2)p'(x)^2\le n^2$ on $1-x^2\ge 1/n^2$ implies the sharp Markov
bound $\lvert p'(x)\rvert\le n^2$ on the entire interval. The two endpoint strips handle
the remaining points. Degrees at most two follow from the affine derivative bound. -/
theorem abs_derivative_eval_le_sq_of_bernstein {p : ℝ[X]} {n : ℕ} (hp : p.degree ≤ n)
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1)
    (hbern : ∀ x : ℝ, 1 / (n : ℝ) ^ 2 ≤ 1 - x ^ 2 →
      (1 - x ^ 2) * (p.derivative.eval x) ^ 2 ≤ (n : ℝ) ^ 2)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |p.derivative.eval x| ≤ (n : ℝ) ^ 2 := by
  rcases le_total n 2 with hn | hn
  · exact abs_derivative_eval_le_sq_of_degree_le_two hp hn hbound hx
  rcases le_total (1 - 2 / (3 * (n : ℝ) ^ 2)) |x| with hs | hs
  · exact abs_derivative_eval_le_sq_of_abs_mem_strip_two_thirds (by omega) hp hbound
      ⟨hs, abs_le.mpr hx⟩
  have hgap := one_div_sq_le_one_sub_sq hn hs
  have h := (mul_le_mul_of_nonneg_right hgap (sq_nonneg _)).trans (hbern x hgap)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [one_div, inv_mul_le_iff₀ (by positivity), ← sq] at h
  exact abs_le_of_sq_le_sq h (by positivity)

/-! ### Consequences for the narrower strips -/

private theorem strip_left_le {n : ℕ} (hn : 1 ≤ n) :
    1 - 2 / (3 * (n : ℝ) ^ 2) ≤ 1 - 1 / (2 * (n : ℝ) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply sub_le_sub_left
  field_simp
  norm_num

/-- Derivative signs on the narrower strip of width $1/(2n^2)$. -/
theorem zero_lt_neg_one_pow_mul_eval_derivative_basis_chebNode {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 1 - 1 / (2 * (n : ℝ) ^ 2) ≤ x) (hx1 : x < 1) (k : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (k : ℕ) * (Lagrange.basis Finset.univ (chebNode n) k).derivative.eval x :=
  zero_lt_neg_one_pow_mul_eval_derivative_basis_chebNode_two_thirds hn
    ((strip_left_le hn).trans hx0) hx1 k

/-- Derivative Lebesgue bound on the narrower strip of width $1/(2n^2)$. -/
theorem sum_abs_lagrangeBasis_chebNode_deriv_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 1 - 1 / (2 * (n : ℝ) ^ 2) ≤ x) (hx1 : x < 1) :
    ∑ k : Fin (n + 1),
      |(Lagrange.basis Finset.univ (chebNode n) k).derivative.eval x| ≤ (n : ℝ) ^ 2 :=
  sum_abs_lagrangeBasis_chebNode_deriv_le_two_thirds hn
    ((strip_left_le hn).trans hx0) hx1

/-- Markov bound on the narrower strip of width $1/(2n^2)$. -/
theorem abs_derivative_eval_le_sq_of_strip {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.degree ≤ n)
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) {x : ℝ}
    (hx0 : 1 - 1 / (2 * (n : ℝ) ^ 2) ≤ x) (hx1 : x ≤ 1) :
    |p.derivative.eval x| ≤ (n : ℝ) ^ 2 :=
  abs_derivative_eval_le_sq_of_strip_two_thirds hn hp hbound
    ((strip_left_le hn).trans hx0) hx1

/-- Reflected Markov bound on the narrower strip of width $1/(2n^2)$. -/
theorem abs_derivative_eval_le_sq_of_abs_mem_strip {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.degree ≤ n) (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) {x : ℝ}
    (hx : |x| ∈ Icc (1 - 1 / (2 * (n : ℝ) ^ 2)) 1) :
    |p.derivative.eval x| ≤ (n : ℝ) ^ 2 :=
  abs_derivative_eval_le_sq_of_abs_mem_strip_two_thirds hn hp hbound
    ⟨(strip_left_le hn).trans hx.1, hx.2⟩

end NLAlib
