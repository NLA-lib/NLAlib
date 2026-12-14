/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Polynomial.Approximation.MarkovEndpoint

/-!
# Alternating Chebyshev nodes for Bernstein's inequality

At the roots of $T_{n+1}$, the second-kind Chebyshev polynomial $U_n$ alternates in sign
after weighting by the sine of the node angle. The order of the roots matters for the
signs of the Lagrange basis at the right endpoint.

## Main results

* `NLAlib.exists_bernstein_nodes` gives the decreasing nodes, positive sine weights and a
  degree-$n$ polynomial attaining the alternating values and taking value $n+1$ at $1$.
-/

@[expose] public section

open Polynomial Real

namespace NLAlib

/-- The angles $t_i=(2i+1)\pi/(2n+2)$ for $0\le i\le n$ give strictly decreasing nodes
$v_i=\cos t_i<1$ with $\sin t_i>0$. The polynomial $q=U_n$ satisfies $q(1)=n+1$ and
$\sin(t_i)q(v_i)=(-1)^i$ by `Polynomial.Chebyshev.U_real_cos`. No printed source. -/
theorem exists_bernstein_nodes (n : ℕ) :
    ∃ (v t : Fin (n + 1) → ℝ) (q : ℝ[X]), StrictAnti v ∧ (∀ i, v i < 1) ∧
      q.degree ≤ ↑n ∧ q.eval 1 = (n : ℝ) + 1 ∧
      ∀ i, v i = Real.cos (t i) ∧ 0 < Real.sin (t i) ∧
        Real.sin (t i) * q.eval (v i) = (-1 : ℝ) ^ (i : ℕ) := by
  let t : Fin (n + 1) → ℝ := fun i => (π / 2 + (i : ℕ) * π) / (n + 1 : ℝ)
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hpos (i) : 0 < t i := by unfold t; positivity
  have hlt (i : Fin (n + 1)) : t i < π := by
    have hi : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    apply (div_lt_iff₀ hden).mpr
    linarith only [Real.pi_pos, mul_le_mul_of_nonneg_right hi Real.pi_pos.le]
  have hmono : StrictMono t := by
    intro i j hij
    have hij' : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast (show i.val < j.val from hij)
    unfold t
    gcongr
  have hmem (i) : t i ∈ Set.Icc 0 π := ⟨(hpos i).le, (hlt i).le⟩
  refine ⟨fun i => cos (t i), t, Chebyshev.U ℝ n, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j hij => strictAntiOn_cos (hmem i) (hmem j) (hmono hij)
  · intro i
    simpa only [cos_zero] using
      strictAntiOn_cos (Set.left_mem_Icc.mpr pi_pos.le) (hmem i) (hpos i)
  · exact (Chebyshev.degree_U_natCast ℝ n).le
  · rw [Chebyshev.U_eval_one, Int.cast_natCast]
  · intro i
    refine ⟨rfl, sin_pos_of_pos_of_lt_pi (hpos i) (hlt i), ?_⟩
    rw [mul_comm, Chebyshev.U_real_cos, Int.cast_natCast, mul_div_cancel₀ _ hden.ne',
      sin_add_nat_mul_pi, sin_pi_div_two, mul_one]

end NLAlib
