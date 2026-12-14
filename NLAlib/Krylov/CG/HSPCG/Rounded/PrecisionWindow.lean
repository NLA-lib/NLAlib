/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.CG.HSPCG.Rounded.StoredContext

/-!
# Precision required by the rounded stored PCG certificate

The scalar operations require a common error budget $E\ge16u$. The dense matrix-vector
products also require $E\ge((1+u)^{2n}-1)\sqrt n$. Both costs enter the geometric
precision condition in the rounded stored PCG certificate. Here $\kappa_A$ and $\kappa_P$
denote the upper spectral endpoint divided by the positive lower endpoint for the system
and the inverse preconditioner, respectively.

## Main results

* `NLAlib.Krylov.CG.HSPCG.Rounded.max_mul_pow_le_of_mul_pow_le` bounds the unit roundoff in
  terms of the order, the spectral ratios and the iteration cap.
* `NLAlib.Krylov.CG.HSPCG.Rounded.le_three_of_mul_pow_le` shows the obstruction at
  $u\ge 2^{-53}$ for every order.
* `NLAlib.Krylov.CG.HSPCG.Rounded.exists_accuracy_iff_cap_le_three` shows the cutoff is
  attained at order four for $u=2^{-53}$ when the product of the ratios is at most two.

These results concern the certificate hypotheses. They give no lower bound on the actual
error of PCG and make no claim about floating-point exponent ranges.
-/

@[expose] public section

namespace NLAlib.Krylov.CG.HSPCG.Rounded

open Ops

variable {n k : ℕ} {u E κA κP : ℝ}

/-- A necessary precision bound for the scalar and dense product errors at cap $k$,
$$\max(16u,2nu\sqrt n)\,(1024\kappa_A\kappa_P)^{k+1}\le 1/2.$$
The product term follows from Bernoulli's inequality. No printed source. -/
theorem max_mul_pow_le_of_mul_pow_le (hu : 0 ≤ u) (hA : 1 ≤ κA) (hP : 1 ≤ κP)
    (hacc : Standard.Accuracy (StoredContext.relativeError u n) u E (Blas.seq.err u) n)
    (hwindow : E * (1024 * κA * κP) ^ (k + 1) ≤ 1 / 2) :
    max (16 * u) (2 * n * u * Real.sqrt n) * (1024 * κA * κP) ^ (k + 1) ≤ 1 / 2 := by
  have hb := one_add_mul_le_pow (a := u) (by linarith) (2 * n)
  push_cast at hb
  have hd : 2 * n * u ≤ ScalarProducts.roundoff u n := by
    unfold ScalarProducts.roundoff
    linarith only [hb]
  have he : max (16 * u) (2 * n * u * Real.sqrt n) ≤ E :=
    max_le (by linarith only [hacc.scalar])
      ((mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)).trans hacc.matvec)
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans hwindow

/-- When $u\ge2^{-53}$ and both spectral ratios are at least one, the precision
condition forces $k\le3$. At $k=4$ the scalar budget alone makes the left side at least
$16\cdot 2^{-53}\cdot1024^5=2$. No printed source. -/
theorem le_three_of_mul_pow_le (hu : 1 / 2 ^ 53 ≤ u) (hA : 1 ≤ κA) (hP : 1 ≤ κP)
    (hacc : Standard.Accuracy (StoredContext.relativeError u n) u E (Blas.seq.err u) n)
    (hwindow : E * (1024 * κA * κP) ^ (k + 1) ≤ 1 / 2) : k ≤ 3 := by
  by_contra! hk
  have hbase : 1024 ≤ 1024 * κA * κP := by
    calc
      (1024 : ℝ) = 1024 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hpow : (1024 : ℝ) ^ 5 ≤ (1024 * κA * κP) ^ (k + 1) :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1024) (by omega : 5 ≤ k + 1)).trans
      (pow_le_pow_left₀ (by norm_num) hbase _)
  have hE : 16 * (1 / 2 ^ 53) ≤ E := by linarith only [hacc.scalar, hu]
  have h := (mul_le_mul hE hpow (by norm_num) hacc.nonneg).trans hwindow
  norm_num at h

/-- At order four, $u=2^{-53}$ and $1\le\kappa_A,\kappa_P$ with
$\kappa_A\kappa_P\le2$, all four accuracy and precision hypotheses hold for some
common $E$ exactly when $k\le3$. The two endpoint inequalities are divided through by
their positive lower endpoints. No printed source. -/
theorem exists_accuracy_iff_cap_le_three (hA : 1 ≤ κA) (hP : 1 ≤ κP)
    (hAP : κA * κP ≤ 2) (k : ℕ) :
    (∃ E : ℝ, Standard.Accuracy (StoredContext.relativeError (1 / 2 ^ 53) 4)
        (1 / 2 ^ 53) E (Blas.seq.err (1 / 2 ^ 53)) 4 ∧
      6 * E * κA ≤ 1 ∧ 6 * E * κP ≤ 1 ∧
      E * (1024 * κA * κP) ^ (k + 1) ≤ 1 / 2) ↔ k ≤ 3 := by
  constructor
  · rintro ⟨E, hacc, _, _, hwindow⟩
    exact le_three_of_mul_pow_le le_rfl hA hP hacc hwindow
  intro hk
  have hA2 : κA ≤ 2 := by nlinarith
  have hP2 : κP ≤ 2 := by nlinarith
  refine ⟨128 / 2 ^ 53, ?_, ?_, ?_, ?_⟩
  · have hs : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num)
      (by norm_num)).mpr (by norm_num)
    constructor <;> norm_num [StoredContext.relativeError, ScalarProducts.roundoff,
      Blas.seq.err, Blas.level1Err, Blas.seqSumErr, hs]
  · linarith only [hA2]
  · linarith only [hP2]
  · have hbase : 1024 * κA * κP ≤ 2048 := by linarith only [hAP]
    have hpow : (1024 * κA * κP) ^ (k + 1) ≤ (2048 : ℝ) ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hbase _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 128 / 2 ^ 53)).trans
      (by norm_num)

end NLAlib.Krylov.CG.HSPCG.Rounded
