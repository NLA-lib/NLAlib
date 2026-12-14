/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.SteinEquation

/-!
# Stein residuals under geometric decay of powers

A bound $\|\mathbf{A}^k\|_2\le C r^k$ with $0\le r<1$ allows transient growth.
It controls the inverse of the discrete Stein operator in every unitarily invariant
norm, even when $\|\mathbf{A}\|_2>1$. The residual has the same sign as the error
$\mathbf{X}-\mathbf{Y}$ for exact solution $\mathbf{X}$ and approximation $\mathbf{Y}$.

## Main results

* `NLAlib.HasPowerDecay.matrixNorm_le_of_stein` bounds the solution from the forcing.
* `NLAlib.HasPowerDecay.matrixNorm_sub_le_of_stein` converts residuals to error bounds.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- The powers of $\mathbf{A}$ satisfy $\|\mathbf{A}^k\|_2\le C r^k$ for all $k\ge0$,
with $C\ge0$ and $0\le r<1$. -/
structure HasPowerDecay (A : Matrix n n 𝕜) (C r : ℝ) : Prop where
  /-- The prefactor is nonnegative. -/
  nonneg : 0 ≤ C
  /-- The decay rate is nonnegative. -/
  rate_nonneg : 0 ≤ r
  /-- The rate is strictly below one. -/
  rate_lt_one : r < 1
  /-- The geometric envelope bounds every power, including the identity. -/
  specNorm_pow_le : ∀ k : ℕ, specNorm (A ^ k) ≤ C * r ^ k

variable {A Q X : Matrix n n 𝕜} {C r : ℝ}

/-- If $\|\mathbf{A}\|_2\le r<1$, a prefactor of one suffices. -/
theorem hasPowerDecay_of_specNorm_le (hA : specNorm A ≤ r) (hr : r < 1) :
    HasPowerDecay A 1 r := by
  refine ⟨zero_le_one, (specNorm_nonneg A).trans hA, hr, fun k => ?_⟩
  rw [one_mul]
  exact (specNorm_pow_le A k).trans (pow_le_pow_left₀ (specNorm_nonneg A) hA k)

namespace HasPowerDecay

/-- **Stein inverse bound under power decay.** Suppose $\|\mathbf{A}^k\|_2\le C r^k$
for all $k\ge0$, $C\ge0$, $0\le r<1$, and
$\mathbf{X}-\mathbf{A}\mathbf{X}\mathbf{A}^{\mathsf{H}}=\mathbf{Q}$.
For every symmetric gauge $\Phi$,
$$\|\mathbf{X}\|_{\Phi}\le\frac{C^2\|\mathbf{Q}\|_{\Phi}}{1-r^2}.$$
No printed source.
Result: stein-power-decay -/
theorem matrixNorm_le_of_stein (h : HasPowerDecay A C r)
    (Φ : SymmetricGauge) (hX : X - A * X * Aᴴ = Q) :
    Φ.matrixNorm X ≤ C ^ 2 * Φ.matrixNorm Q / (1 - r ^ 2) := by
  have hr : r ^ 2 < 1 := by nlinarith [h.rate_nonneg, h.rate_lt_one]
  have hterm (Y : Matrix n n 𝕜) (j : ℕ) :
      Φ.matrixNorm (A ^ j * Y * (Aᴴ) ^ j) ≤ (C ^ 2 * Φ.matrixNorm Y) * (r ^ 2) ^ j := by
    refine (Φ.matrixNorm_pow_mul_mul_conjTranspose_le (h.specNorm_pow_le j)).trans_eq ?_
    rw [← pow_mul, mul_comm 2 j, pow_mul]
    ring
  have hs (N : ℕ) : Φ.matrixNorm (∑ j ∈ Finset.range N, A ^ j * Q * (Aᴴ) ^ j) ≤
      (C ^ 2 * Φ.matrixNorm Q) * ∑ j ∈ Finset.range N, (r ^ 2) ^ j := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      exact (Φ.matrixNorm_add_le _ _).trans
        (add_le_add ih (hterm Q N))
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg r) hr).tendsto_sum_nat
  have hlim := (hp.const_mul (C ^ 2 * Φ.matrixNorm X)).add (hg.const_mul (C ^ 2 * Φ.matrixNorm Q))
  rw [mul_zero, zero_add, ← div_eq_mul_inv] at hlim
  refine ge_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  calc
    _ = Φ.matrixNorm (A ^ N * X * (Aᴴ) ^ N + ∑ j ∈ Finset.range N, A ^ j * Q * (Aᴴ) ^ j) :=
      congrArg Φ.matrixNorm (eq_add_of_sub_eq (sub_sum_range_pow_mul_mul_conjTranspose A Q X hX N))
    _ ≤ _ := (Φ.matrixNorm_add_le _ _).trans
      (add_le_add (hterm X N) (hs N))

/-- **Stein residual bound.** Suppose $\|\mathbf{A}^k\|_2\le C r^k$ for all $k\ge0$,
$C\ge0$, $0\le r<1$, and $\mathbf{X}-\mathbf{A}\mathbf{X}\mathbf{A}^{\mathsf{H}}=\mathbf{Q}$.
Every candidate $\mathbf{Y}$ and symmetric gauge $\Phi$ satisfy
$$\|\mathbf{X}-\mathbf{Y}\|_{\Phi}\le
\frac{C^2\|\mathbf{Q}-\mathbf{Y}+\mathbf{A}\mathbf{Y}\mathbf{A}^{\mathsf{H}}\|_{\Phi}}{1-r^2}.$$
No printed source.
Result: stein-power-decay -/
theorem matrixNorm_sub_le_of_stein (h : HasPowerDecay A C r)
    (Φ : SymmetricGauge) (hX : X - A * X * Aᴴ = Q) (Y : Matrix n n 𝕜) :
    Φ.matrixNorm (X - Y) ≤ C ^ 2 * Φ.matrixNorm (Q - Y + A * Y * Aᴴ) / (1 - r ^ 2) := by
  apply h.matrixNorm_le_of_stein Φ
  rw [← hX, Matrix.mul_sub, Matrix.sub_mul]
  abel

end HasPowerDecay

/-- A rate $\rho(\mathbf{A})<r<1$ admits one power envelope and one residual multiplier
$C^2/(1-r^2)$ for all symmetric gauges, forcings, solutions and approximate solutions. -/
theorem exists_forall_matrixNorm_sub_le_of_specRadius_lt (hA : specRadius A < r) (hr : r < 1) :
    ∃ C : ℝ, HasPowerDecay A C r ∧ ∀ (Φ : SymmetricGauge) (Q X Y : Matrix n n 𝕜),
      X - A * X * Aᴴ = Q →
        Φ.matrixNorm (X - Y) ≤ C ^ 2 * Φ.matrixNorm (Q - Y + A * Y * Aᴴ) / (1 - r ^ 2) := by
  obtain ⟨C, hC, hp⟩ := exists_forall_specNorm_pow_le_mul_pow A (sub_pos.mpr hA)
  have h : HasPowerDecay A C r :=
    ⟨hC.le, (specRadius_nonneg A).trans hA.le, hr, by simpa only [add_sub_cancel] using hp⟩
  exact ⟨C, h, fun Φ _ _ Y hX => h.matrixNorm_sub_le_of_stein Φ hX Y⟩

/-- For $\mathbf{A}=r\mathbf{I}$ with $0\le r<1$, the identity attains the Stein
inverse bound with $C=1$ in every unitarily invariant norm. -/
theorem SymmetricGauge.matrixNorm_one_eq_div_of_stein (Φ : SymmetricGauge) (hr0 : 0 ≤ r)
    (hr : r < 1) :
    Φ.matrixNorm (1 : Matrix n n 𝕜) =
      Φ.matrixNorm ((1 : Matrix n n 𝕜) - (r : 𝕜) • 1 * ((r : 𝕜) • 1 : Matrix n n 𝕜)ᴴ) /
        (1 - r ^ 2) := by
  have hpos : 0 < 1 - r ^ 2 := by nlinarith
  have hconj : ((r : 𝕜) • (1 : Matrix n n 𝕜))ᴴ = (r : 𝕜) • (1 : Matrix n n 𝕜) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, RCLike.star_def,
      RCLike.conj_ofReal]
  have heq : (1 : Matrix n n 𝕜) - (r : 𝕜) • 1 * ((r : 𝕜) • 1 : Matrix n n 𝕜)ᴴ =
      ((1 - r ^ 2 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) := by
    rw [hconj, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← pow_two, RCLike.ofReal_sub,
      RCLike.ofReal_one, RCLike.ofReal_pow, sub_smul, one_smul]
  rw [heq, Φ.matrixNorm_smul, RCLike.norm_ofReal, abs_of_pos hpos, eq_div_iff hpos.ne', mul_comm]

end NLAlib
