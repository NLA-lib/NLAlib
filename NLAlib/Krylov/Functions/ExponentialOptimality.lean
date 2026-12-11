/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.CompleteMaxFreeKrylov

/-!
# Translation-optimized max-free Lanczos-FA optimality

The affine covariance of Lanczos-FA permits replacing `t * specNorm A` by the spectral
width `t * (eigenvalue A 0 - eigenvalue A (Fintype.card n - 1))`.  This is the optimum
among positive-semidefinite-preserving real shifts of the input matrix.

## Main results

* `Matrix.IsHermitian.norm_exp_sub_lanczosFA_le_maxFree_two_width`
* `Matrix.IsHermitian.norm_exp_sub_lanczosFA_le_maxFree_sqrt_width`
-/

set_option maxHeartbeats 800000

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder NNReal BigOperators

@[expose] public section

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The spectral width of a Hermitian matrix, `λ_max - λ_min`. -/
noncomputable def dgkSpectralWidth (A : Matrix n n 𝕜) : ℝ :=
  eigenvalue A 0 - eigenvalue A (Fintype.card n - 1)

/-- The spectral width is nonnegative. -/
theorem dgkSpectralWidth_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    0 ≤ dgkSpectralWidth A := by
  rw [dgkSpectralWidth, sub_nonneg]
  by_cases hn : Fintype.card n = 0
  · simp [hn]
  · exact hA.eigenvalue_le_eigenvalue (Nat.zero_le _) (by omega)

/-- Positive-semidefinite matrices have spectral width at most their spectral norm. -/
theorem dgkSpectralWidth_le_specNorm_of_posSemidef {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) : dgkSpectralWidth A ≤ specNorm A := by
  rw [dgkSpectralWidth]
  have hlast := hA.eigenvalue_nonneg (Fintype.card n - 1)
  rw [← hA.specNorm_eq_eigenvalue_zero]
  linarith

/-- The `c = t * λ_max` shift preserves positive semidefiniteness. -/
theorem _root_.Matrix.PosSemidef.posSemidef_shift_eigenvalue_zero
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ((-t) • A + (t * eigenvalue A 0) • (1 : Matrix n n 𝕜)).PosSemidef := by
  have hdiff : (eigenvalue A 0 • (1 : Matrix n n 𝕜) - A).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hA.isHermitian.le_eigenvalue_zero_smul_one)
  have hscaled := hdiff.smul ht
  convert hscaled using 1 <;> module

/-- The normalized `λ_max` shift has spectral norm at most `t` times the spectral width. -/
theorem _root_.Matrix.PosSemidef.specNorm_shift_eigenvalue_zero_le
    [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    specNorm ((-t) • A + (t * eigenvalue A 0) • (1 : Matrix n n 𝕜)) ≤
      t * dgkSpectralWidth A := by
  have hlarge := hA.isHermitian.le_eigenvalue_zero_smul_one
  have hsmall := hA.isHermitian.eigenvalue_last_smul_one_le
    (Nat.sub_add_cancel Fintype.card_pos)
  have hle : (eigenvalue A 0 • (1 : Matrix n n 𝕜) - A) ≤
      dgkSpectralWidth A • (1 : Matrix n n 𝕜) := by
    have hsub := sub_le_sub_left hsmall (eigenvalue A 0 • (1 : Matrix n n 𝕜))
    simpa only [dgkSpectralWidth, sub_smul] using hsub
  have hscaled := NLAlib.smul_le_smul_of_nonneg hle ht
  have hupper : ((-t) • A + (t * eigenvalue A 0) • (1 : Matrix n n 𝕜)) ≤
      (t * dgkSpectralWidth A) • (1 : Matrix n n 𝕜) := by
    convert hscaled using 1 <;> module
  exact (hA.posSemidef_shift_eigenvalue_zero ht).specNorm_le_iff
    (mul_nonneg ht (dgkSpectralWidth_nonneg hA.isHermitian)) |>.mpr hupper

/-- **Spectral-width near-optimality of Lanczos-FA for the matrix exponential.**
Let $\mathbf{A}$ be Hermitian positive semidefinite, $\mathbf{b}\ne\mathbf{0}$, $t\ge0$,
and $k\ge3$. Write $f_t(x)=\exp(-tx)$,
$w=\lambda_{\max}(\mathbf{A})-\lambda_{\min}(\mathbf{A})$, and let $\delta_d(t)$ be the
best error in approximating $f_t(\mathbf{A})\mathbf{b}$ by $p(\mathbf{A})\mathbf{b}$ over
real polynomials of degree at most $d$. Then
$$\|f_t(\mathbf{A})\mathbf{b}-\mathsf{lanczosFA}(\mathbf{A},f_t,\mathbf{b},k)\|
\le 2t^2w^2\delta_{k-3}(t)\,.$$
No printed source for this spectral-width bound.
Result: lanczos-fa-exponential-width -/
theorem _root_.Matrix.IsHermitian.norm_exp_sub_lanczosFA_le_maxFree_two_width
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hA0 : A.PosSemidef) {b : n → 𝕜}
    (_hb : b ≠ 0) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 3 ≤ k) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      2 * t ^ 2 * dgkSpectralWidth A ^ 2 * expDefect A b t (k - 3) := by
  by_cases ht0 : t = 0
  · subst t
    rw [hA.cfc_exp_neg_sub_lanczosFA_zero b (by omega), WithLp.toLp_zero, norm_zero]
    exact mul_nonneg (by positivity) (expDefect_nonneg A b 0 (k - 3))
  by_cases hg : krylovGrade A b ≤ k
  · have he := hA.lanczosFA_eq_cfc_mulVec_of_krylovGrade_le
      (fun x => Real.exp (-t * x)) hg
    rw [he, sub_self, WithLp.toLp_zero, norm_zero]
    exact mul_nonneg (by positivity) (expDefect_nonneg A b t (k - 3))
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let M := (-t) • A + (t * eigenvalue A 0) • (1 : Matrix n n 𝕜)
  let q := krylovGrade M b - 1
  have hgrade : krylovGrade M b = krylovGrade A b := by
    dsimp [M]
    exact krylovGrade_affine_of_ne_zero A b (neg_ne_zero.mpr ht0) (t * eigenvalue A 0)
  have hM0 : M.PosSemidef := by
    dsimp [M]
    exact hA0.posSemidef_shift_eigenvalue_zero ht
  have hgrade_pos : 0 < krylovGrade M b := by
    rw [hgrade]
    omega
  have hq : q + 1 = krylovGrade M b := by
    dsimp [q]
    omega
  have hkq : k < q + 1 := by
    rw [hq, hgrade]
    exact lt_of_not_ge hg
  have hshifted : ‖WithLp.toLp 2 (cfc Real.exp M *ᵥ b -
      lanczosFA M Real.exp b k)‖ ≤
      (2 * specNorm M ^ 2) * polyDefectNat M b Real.exp (k - 3) := by
    exact Matrix.PosSemidef.norm_exp_sub_lanczosFA_le_two_of_grade_eq_of_lanczos_m355
      hM0 b (q := q) (k := k) hq hk hkq
  have horig : ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
      lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      (2 * specNorm M ^ 2) * expDefect A b t (k - 3) := by
    exact (hA.shifted_exp_bound_iff ht0 (t * eigenvalue A 0)
      (2 * specNorm M ^ 2) b k (k - 3)).mp hshifted
  have hAgrade : 0 < krylovGrade A b := by simpa only [hgrade] using hgrade_pos
  haveI : Nonempty n := Fintype.card_pos_iff.mp
    (hAgrade.trans_le (krylovGrade_le_card A b))
  have hspec : specNorm M ≤ t * dgkSpectralWidth A := by
    dsimp [M]
    exact hA0.specNorm_shift_eigenvalue_zero_le ht
  have hpow : specNorm M ^ 2 ≤ (t * dgkSpectralWidth A) ^ 2 :=
    pow_le_pow_left₀ (specNorm_nonneg M) hspec 2
  calc
    _ ≤ (2 * specNorm M ^ 2) * expDefect A b t (k - 3) := horig
    _ ≤ (2 * (t * dgkSpectralWidth A) ^ 2) * expDefect A b t (k - 3) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) (expDefect_nonneg A b t (k - 3))
    _ = 2 * t ^ 2 * dgkSpectralWidth A ^ 2 * expDefect A b t (k - 3) := by ring

/-- **Spectral-width near-optimality of Lanczos-FA for the matrix exponential.**
Let $\mathbf{A}$ be Hermitian positive semidefinite, $\mathbf{b}\ne\mathbf{0}$, $t\ge0$,
and $k\ge1$. Write $f_t(x)=\exp(-tx)$,
$w=\lambda_{\max}(\mathbf{A})-\lambda_{\min}(\mathbf{A})$, and let $\delta_d(t)$ be the
best error in approximating $f_t(\mathbf{A})\mathbf{b}$ by $p(\mathbf{A})\mathbf{b}$ over
real polynomials of degree at most $d$. Then
$$\|f_t(\mathbf{A})\mathbf{b}-\mathsf{lanczosFA}(\mathbf{A},f_t,\mathbf{b},k)\|
\le \sqrt{2+2tw}\,\delta_{k-1}(t)\,.$$
No printed source for this spectral-width bound.
Result: lanczos-fa-exponential-width -/
theorem _root_.Matrix.IsHermitian.norm_exp_sub_lanczosFA_le_maxFree_sqrt_width
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hA0 : A.PosSemidef) {b : n → 𝕜}
    (_hb : b ≠ 0) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      Real.sqrt (2 + 2 * (t * dgkSpectralWidth A)) * expDefect A b t (k - 1) := by
  by_cases ht0 : t = 0
  · subst t
    rw [hA.cfc_exp_neg_sub_lanczosFA_zero b (by omega), WithLp.toLp_zero, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (expDefect_nonneg A b 0 (k - 1))
  by_cases hg : krylovGrade A b ≤ k
  · have he := hA.lanczosFA_eq_cfc_mulVec_of_krylovGrade_le
      (fun x => Real.exp (-t * x)) hg
    rw [he, sub_self, WithLp.toLp_zero, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (expDefect_nonneg A b t (k - 1))
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let M := (-t) • A + (t * eigenvalue A 0) • (1 : Matrix n n 𝕜)
  let q := krylovGrade M b - 1
  have hgrade : krylovGrade M b = krylovGrade A b := by
    dsimp [M]
    exact krylovGrade_affine_of_ne_zero A b (neg_ne_zero.mpr ht0) (t * eigenvalue A 0)
  have hM0 : M.PosSemidef := by
    dsimp [M]
    exact hA0.posSemidef_shift_eigenvalue_zero ht
  have hgrade_pos : 0 < krylovGrade M b := by
    rw [hgrade]
    omega
  have hq : q + 1 = krylovGrade M b := by
    dsimp [q]
    omega
  have hkq : k < q + 1 := by
    rw [hq, hgrade]
    exact lt_of_not_ge hg
  have hshifted : ‖WithLp.toLp 2 (cfc Real.exp M *ᵥ b -
      lanczosFA M Real.exp b k)‖ ≤
      Real.sqrt (2 + 2 * specNorm M) * polyDefectNat M b Real.exp (k - 1) := by
    exact Matrix.PosSemidef.norm_exp_sub_lanczosFA_le_sqrt_of_grade_eq_of_lanczos_m355
      hM0 b (q := q) (k := k) hq hk hkq
  have horig : ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
      lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      Real.sqrt (2 + 2 * specNorm M) * expDefect A b t (k - 1) := by
    exact (hA.shifted_exp_bound_iff ht0 (t * eigenvalue A 0)
      (Real.sqrt (2 + 2 * specNorm M)) b k (k - 1)).mp hshifted
  have hAgrade : 0 < krylovGrade A b := by simpa only [hgrade] using hgrade_pos
  haveI : Nonempty n := Fintype.card_pos_iff.mp
    (hAgrade.trans_le (krylovGrade_le_card A b))
  have hspec : specNorm M ≤ t * dgkSpectralWidth A := by
    dsimp [M]
    exact hA0.specNorm_shift_eigenvalue_zero_le ht
  have hsqrt : Real.sqrt (2 + 2 * specNorm M) ≤
      Real.sqrt (2 + 2 * (t * dgkSpectralWidth A)) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  calc
    _ ≤ Real.sqrt (2 + 2 * specNorm M) * expDefect A b t (k - 1) := horig
    _ ≤ Real.sqrt (2 + 2 * (t * dgkSpectralWidth A)) * expDefect A b t (k - 1) :=
      mul_le_mul_of_nonneg_right hsqrt (expDefect_nonneg A b t (k - 1))

end NLAlib
