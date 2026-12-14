/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.SteinPowerDecay

/-!
# Doubling for the discrete Stein equation

Starting from $(\mathbf{A},\mathbf{Q})$, each step squares the propagator and adds a
congruence of the current iterate. After $k$ steps the iterate contains the first $2^k$ terms
of the Stein series for $\mathbf{X}-\mathbf{A}\mathbf{X}\mathbf{A}^{\mathsf{H}}=\mathbf{Q}$.
The finite identities allow arbitrary forcing and require no stability assumption.

## Main results

* `NLAlib.steinDoubling_eq` identifies both components of the state.
* `NLAlib.sub_steinDoubling_add_mul_steinDoubling_mul_conjTranspose` gives the residual.
* `NLAlib.tendsto_steinDoubling` gives convergence under spectral stability.
* `NLAlib.SymmetricGauge.matrixNorm_tsum_sub_steinDoubling_le` bounds the truncation error
  under a spectral norm contraction.
* `NLAlib.HasPowerDecay.matrixNorm_sub_steinDoubling_le` uses the residual under power decay.
* `NLAlib.SymmetricGauge.matrixNorm_sub_steinDoubling_le` specializes to contractions.
-/

@[expose] public section

open Filter Topology
open scoped Matrix MatrixOrder

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- The **Stein doubling recurrence** starts at $(\mathbf{P}_0,\mathbf{X}_0)
=(\mathbf{A},\mathbf{Q})$ and updates both components from the old pair by
$$\mathbf{P}_{k+1}=\mathbf{P}_k^2,\qquad
\mathbf{X}_{k+1}=\mathbf{X}_k+\mathbf{P}_k\mathbf{X}_k\mathbf{P}_k^{\mathsf{H}}.$$
No printed source.
Algorithm: stein-doubling -/
noncomputable def steinDoubling (A Q : Matrix n n 𝕜) : ℕ → Matrix n n 𝕜 × Matrix n n 𝕜
  | 0 => (A, Q)
  | k + 1 =>
    let (P, X) := steinDoubling A Q k
    (P * P, X + P * X * Pᴴ)

/-- **Stein doubling, closed form.**
After $k$ steps, the propagator is $\mathbf{A}^{2^k}$ and the iterate is
$\sum_{j=0}^{2^k-1}\mathbf{A}^j\mathbf{Q}(\mathbf{A}^{\mathsf{H}})^j$.
No printed source.
Result: stein-doubling -/
theorem steinDoubling_eq (A Q : Matrix n n 𝕜) (k : ℕ) :
    steinDoubling A Q k =
      (A ^ (2 ^ k), ∑ j ∈ Finset.range (2 ^ k), A ^ j * Q * (Aᴴ) ^ j) := by
  induction k with
  | zero => simp [steinDoubling]
  | succ k ih =>
    rw [steinDoubling, ih, pow_succ, mul_two, pow_add,
      sum_range_pow_mul_mul_conjTranspose_add]
    simp only [Matrix.conjTranspose_pow]

omit [DecidableEq n] in
/-- For arbitrary forcing, the residual at step $k$ is the congruence of $\mathbf{Q}$
by the current propagator. -/
theorem sub_steinDoubling_add_mul_steinDoubling_mul_conjTranspose
    (A Q : Matrix n n 𝕜) (k : ℕ) :
    Q - (steinDoubling A Q k).2 + A * (steinDoubling A Q k).2 * Aᴴ =
      (steinDoubling A Q k).1 * Q * (steinDoubling A Q k).1ᴴ := by
  classical
  rw [steinDoubling_eq]
  simpa only [Matrix.conjTranspose_pow] using
    sub_sum_range_add_mul_sum_range_mul_conjTranspose A Q (2 ^ k)

omit [DecidableEq n] in
/-- For any solution $\mathbf{X}$, the error at step $k$ is
$\mathbf{P}_k\mathbf{X}\mathbf{P}_k^{\mathsf{H}}$. -/
theorem sub_steinDoubling (A Q X : Matrix n n 𝕜) (hX : X - A * X * Aᴴ = Q) (k : ℕ) :
    X - (steinDoubling A Q k).2 =
      (steinDoubling A Q k).1 * X * (steinDoubling A Q k).1ᴴ := by
  classical
  rw [steinDoubling_eq]
  simpa only [Matrix.conjTranspose_pow] using
    sub_sum_range_pow_mul_mul_conjTranspose A Q X hX (2 ^ k)

/-- If $\rho(\mathbf{A})<1$, the doubling iterates converge to the Stein series. -/
theorem tendsto_steinDoubling (A Q : Matrix n n 𝕜) (hA : specRadius A < 1) :
    Tendsto (fun k => (steinDoubling A Q k).2) atTop
      (𝓝 (∑' j : ℕ, A ^ j * Q * (Aᴴ) ^ j)) := by
  simp only [steinDoubling_eq]
  exact (summable_pow_mul_mul_conjTranspose A Q hA).hasSum.tendsto_sum_nat.comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))

/-- **Stein doubling, geometric tail bound.**
If $\|\mathbf{A}\|_2\le q<1$, the error after $k$ doublings in any symmetric gauge
$\Phi$ satisfies
$$\left\|\sum_{j\ge0}\mathbf{A}^j\mathbf{Q}(\mathbf{A}^{\mathsf{H}})^j-\mathbf{X}_k
\right\|_{\Phi}\le\frac{q^{2\cdot 2^k}\|\mathbf{Q}\|_{\Phi}}{1-q^2}.$$
No printed source.
Result: stein-doubling -/
theorem SymmetricGauge.matrixNorm_tsum_sub_steinDoubling_le
    (Φ : SymmetricGauge) {A Q : Matrix n n 𝕜} {q : ℝ}
    (hA : specNorm A ≤ q) (hq : q < 1) (k : ℕ) :
    Φ.matrixNorm ((∑' j : ℕ, A ^ j * Q * (Aᴴ) ^ j) - (steinDoubling A Q k).2) ≤
      q ^ (2 * 2 ^ k) * Φ.matrixNorm Q / (1 - q ^ 2) := by
  rw [steinDoubling_eq]
  exact Φ.matrixNorm_tsum_sub_sum_range_pow_mul_mul_conjTranspose_le hA hq (2 ^ k)

/-- If $\|\mathbf{A}^j\|_2\le C r^j$ for all $j\ge0$ with $C\ge0$ and $0\le r<1$,
the error after $k$ doubling steps for a solution
$\mathbf{X}-\mathbf{A}\mathbf{X}\mathbf{A}^{\mathsf{H}}=\mathbf{Q}$
is bounded in any symmetric gauge $\Phi$ by
$$\|\mathbf{X}-\mathbf{X}_k\|_{\Phi}\le
\frac{C^2\|\mathbf{P}_k\mathbf{Q}\mathbf{P}_k^{\mathsf{H}}\|_{\Phi}}{1-r^2},$$
where $\mathbf{P}_k$ is the current propagator. -/
theorem HasPowerDecay.matrixNorm_sub_steinDoubling_le
    {A Q X : Matrix n n 𝕜} {C r : ℝ} (h : HasPowerDecay A C r)
    (Φ : SymmetricGauge) (hX : X - A * X * Aᴴ = Q) (k : ℕ) :
    Φ.matrixNorm (X - (steinDoubling A Q k).2) ≤
      C ^ 2 * Φ.matrixNorm ((steinDoubling A Q k).1 * Q * (steinDoubling A Q k).1ᴴ) /
        (1 - r ^ 2) := by
  rw [← sub_steinDoubling_add_mul_steinDoubling_mul_conjTranspose]
  exact h.matrixNorm_sub_le_of_stein Φ hX _

omit [DecidableEq n] in
/-- **Stein doubling, residual bound.**
Suppose $\|\mathbf{A}\|_2\le q<1$ and
$\mathbf{X}-\mathbf{A}\mathbf{X}\mathbf{A}^{\mathsf{H}}=\mathbf{Q}$. The current propagator
gives an a posteriori bound in every symmetric gauge $\Phi$,
$$\|\mathbf{X}-\mathbf{X}_k\|_{\Phi}\le
\frac{\|\mathbf{P}_k\mathbf{Q}\mathbf{P}_k^{\mathsf{H}}\|_{\Phi}}{1-q^2}.$$
No printed source.
Result: stein-doubling -/
theorem SymmetricGauge.matrixNorm_sub_steinDoubling_le
    (Φ : SymmetricGauge) {A Q X : Matrix n n 𝕜} {q : ℝ}
    (hA : specNorm A ≤ q) (hq : q < 1) (hX : X - A * X * Aᴴ = Q) (k : ℕ) :
    Φ.matrixNorm (X - (steinDoubling A Q k).2) ≤
      Φ.matrixNorm ((steinDoubling A Q k).1 * Q * (steinDoubling A Q k).1ᴴ) /
        (1 - q ^ 2) := by
  classical
  simpa only [one_pow, one_mul] using
    (hasPowerDecay_of_specNorm_le hA hq).matrixNorm_sub_steinDoubling_le Φ hX k

end NLAlib
