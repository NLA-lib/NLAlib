/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.MaxFreeFinal
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Constant-two fixed-time comparison bounds

Combine the Jacobi error estimates into a fixed-time polynomial comparison.

## Main results

* `dgk_norm_exp_tail_le_polyDefectNat`
* `sqrt_two_add_two_mul_le_two`
-/

set_option maxHeartbeats 400000

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder NNReal

@[expose] public section

namespace NLAlib

open NLAlib

/-- The tail beyond the `k`-th coordinate is dominated by every sufficiently
low-degree polynomial residual of a tridiagonal matrix. -/
theorem dgk_norm_exp_tail_le_polyDefectNat {k n d : ℕ} [NeZero n]
    (hkn : k < n) {J : Matrix (Fin n) (Fin n) ℝ}
    (hJh : J.IsHermitian) (hJtr : IsTridiagonal J) (hd : d < k) :
    ‖WithLp.toLp 2 (fun i : Fin (n - k) =>
      dgkExpCurve J 0 1 (dgkTailIndex hkn i))‖ ≤
        polyDefectNat J (Pi.single 0 1) Real.exp d := by
  apply le_polyDefectNat
  intro p hp
  have hcomp := EuclideanSpace.norm_toLp_comp_le_of_injective
    (dgkTailIndex_injective hkn)
    (cfc Real.exp J *ᵥ Pi.single 0 1 - aeval J p *ᵥ Pi.single 0 1)
  rw [← dgkExpCurve_one_eq_cfc hJh] at hcomp
  convert hcomp using 1
  · congr 2
    funext i
    rw [Function.comp_apply, Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      hJtr.aeval_apply_zero_eq_zero (q := p) (i := dgkTailIndex hkn i) (by
        simp only [dgkTailIndex]
        omega), sub_zero]
  · rw [dgkExpCurve_one_eq_cfc hJh]

/-- The small-band square-root factor is at most two. -/
theorem sqrt_two_add_two_mul_le_two {ρ : ℝ} (_hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Real.sqrt (2 + 2 * ρ) ≤ 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · nlinarith

/-- On `ρ ≥ 1`, the M3.5.5 square root is dominated by `2ρ²`. -/
theorem sqrt_two_add_two_mul_le_two_mul_sq {ρ : ℝ} (hρ : 1 ≤ ρ) :
    Real.sqrt (2 + 2 * ρ) ≤ 2 * ρ ^ 2 := by
  rw [Real.sqrt_le_iff]
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have hρ2 : 1 ≤ ρ ^ 2 := by nlinarith
  have hfactor : 0 ≤ ρ ^ 2 * (ρ ^ 2 - 1) :=
    mul_nonneg (sq_nonneg ρ) (by linarith)
  constructor
  · positivity
  · nlinarith

/-- Scalar constant-two assembly from M3.5.5, K1, and the two tail/head
bounds by the degree-`k-3` defect. -/
theorem maxFree_two_scalar_assembly {E T head D ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hT0 : 0 ≤ T) (hD0 : 0 ≤ D)
    (herror : E ≤ Real.sqrt (2 + 2 * ρ) * T)
    (hK1 : T ≤ (Real.exp ρ * ρ ^ 2 / 8) * head)
    (hhead : head ≤ D) (hTail : T ≤ D) :
    E ≤ 2 * ρ ^ 2 * D := by
  by_cases hρ : 1 ≤ ρ
  · calc
      E ≤ Real.sqrt (2 + 2 * ρ) * T := herror
      _ ≤ (2 * ρ ^ 2) * T :=
        mul_le_mul_of_nonneg_right (sqrt_two_add_two_mul_le_two_mul_sq hρ) hT0
      _ ≤ (2 * ρ ^ 2) * D :=
        mul_le_mul_of_nonneg_left hTail (by positivity)
      _ = 2 * ρ ^ 2 * D := rfl
  · have hρ1 : ρ ≤ 1 := le_of_not_ge hρ
    have hsqrt : Real.sqrt (2 + 2 * ρ) ≤ 2 :=
      sqrt_two_add_two_mul_le_two hρ0 hρ1
    have hexp : Real.exp ρ ≤ 8 := by
      calc
        Real.exp ρ ≤ Real.exp 1 := Real.exp_le_exp.mpr hρ1
        _ ≤ 3 := Real.exp_one_lt_three.le
        _ ≤ 8 := by norm_num
    have hcoef : 2 * (Real.exp ρ * ρ ^ 2 / 8) ≤ 2 * ρ ^ 2 := by
      have hp := mul_nonneg (sub_nonneg.mpr hexp) (sq_nonneg ρ)
      nlinarith
    calc
      E ≤ Real.sqrt (2 + 2 * ρ) * T := herror
      _ ≤ 2 * T := mul_le_mul_of_nonneg_right hsqrt hT0
      _ ≤ 2 * ((Real.exp ρ * ρ ^ 2 / 8) * head) :=
        mul_le_mul_of_nonneg_left hK1 (by norm_num)
      _ ≤ 2 * ((Real.exp ρ * ρ ^ 2 / 8) * D) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hhead (by positivity)) (by norm_num)
      _ ≤ (2 * ρ ^ 2) * D := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hD0
      _ = 2 * ρ ^ 2 * D := rfl

/-- Constant-two estimate for a real nonnegative PSD Jacobi matrix, modulo the
M3.5.5 error--tail estimate in the same coordinates. -/
theorem real_jacobi_maxFree_two_of_m355 {k n : ℕ} [NeZero k] [NeZero n]
    (hk : 3 ≤ k) (hkn : k < n) {J : Matrix (Fin n) (Fin n) ℝ}
    (hJh : J.IsHermitian) (hJ0 : J.PosSemidef) (hJtr : IsTridiagonal J)
    (hJnonneg : ∀ i j, 0 ≤ J i j) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : specNorm J ≤ ρ)
    (hM355 : ‖WithLp.toLp 2 (cfc Real.exp J *ᵥ Pi.single 0 1 -
        Function.extend (Fin.castLE hkn.le)
          (cfc Real.exp (J.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) *ᵥ
            Pi.single 0 1) 0)‖ ≤
      Real.sqrt (2 + 2 * ρ) * ‖WithLp.toLp 2 (fun i : Fin (n - k) =>
        dgkExpCurve J 0 1 (dgkTailIndex hkn i))‖) :
    ‖WithLp.toLp 2 (cfc Real.exp J *ᵥ Pi.single 0 1 -
        Function.extend (Fin.castLE hkn.le)
          (cfc Real.exp (J.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) *ᵥ
            Pi.single 0 1) 0)‖ ≤
      (2 * ρ ^ 2) * polyDefectNat J (Pi.single 0 1) Real.exp (k - 3) := by
  cases k with
  | zero => omega
  | succ j =>
    let u : ℝ → Fin n → ℝ := dgkExpCurve J 0
    let T : ℝ := ‖WithLp.toLp 2
      (fun i : Fin (n - (j + 1)) => u 1 (dgkTailIndex hkn i))‖
    have hu_nonneg : ∀ s : ℝ, 0 ≤ s → ∀ i, 0 ≤ u s i := by
      intro s hs i
      exact exp_smul_mulVec_single_nonneg hJnonneg hs 0 i
    have hmono : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, u s i ≤ u 1 i := by
      intro s hs i
      exact exp_smul_mulVec_single_apply_le hJnonneg hs.1 hs.2 0 i
    have hj : 0 < j := by omega
    have hjn : j < n := by omega
    have hz_outer : ∀ i : Fin (n - (j + 1)), dgkTailIndex hkn i ≠ 0 := by
      intro i hi
      have hval := congrArg Fin.val hi
      simp [dgkTailIndex] at hval
    have hz_inner : ∀ i : Fin (n - j), dgkTailIndex hjn i ≠ 0 := by
      intro i hi
      have hval := congrArg Fin.val hi
      simp [dgkTailIndex] at hval
      omega
    have hK1 : T ≤ (Real.exp ρ * ρ ^ 2 / 8) * u 1 (dgkHeadLast hj hjn) := by
      exact dgk_two_step_exp_tail_bound_of_nonneg_mono hj hkn hJh hJ0 hJtr
        hJnonneg hρ0 hρ 0 hz_outer hz_inner hu_nonneg hmono
    have hhead : u 1 (dgkHeadLast hj hjn) ≤
        polyDefectNat J (Pi.single 0 1) Real.exp (j + 1 - 3) := by
      let i := dgkHeadLast hj hjn
      have hi : j + 1 - 3 < (i : ℕ) := by
        simp [i, dgkHeadLast]
        omega
      have h := norm_apply_cfc_mulVec_single_zero_le_polyDefectNat hJtr Real.exp hi
      rw [← dgkExpCurve_one_eq_cfc hJh] at h
      simpa only [u, i, Real.norm_eq_abs, abs_of_nonneg (hu_nonneg 1 zero_le_one i)] using h
    have hTail : T ≤ polyDefectNat J (Pi.single 0 1) Real.exp (j + 1 - 3) := by
      simpa only [T, u] using
        (dgk_norm_exp_tail_le_polyDefectNat (d := j + 1 - 3) hkn hJh hJtr (by omega))
    rw [cfc_sub_extend_eq_dgkExpCurve hkn hJh] at hM355 ⊢
    exact maxFree_two_scalar_assembly hρ0 (norm_nonneg _) (polyDefectNat_nonneg _ _ _ _)
      hM355 hK1 hhead hTail

/-- The real-Jacobi form of Theorem M3.5.5 needed by the constant-two assembly.
Keeping this as a proposition makes the remaining analytic hypothesis explicit and
allows the final theorem to be integrated without changing any statements below. -/
def RealJacobiM355 : Prop :=
  ∀ {k n : ℕ} [NeZero k] [NeZero n], ∀ (_hk : 3 ≤ k) (hkn : k < n)
    {J : Matrix (Fin n) (Fin n) ℝ},
    J.IsHermitian → J.PosSemidef → IsTridiagonal J →
    (∀ i j, 0 ≤ J i j) → ∀ {ρ : ℝ}, 0 ≤ ρ → specNorm J ≤ ρ →
    ‖WithLp.toLp 2 (cfc Real.exp J *ᵥ Pi.single 0 1 -
        Function.extend (Fin.castLE hkn.le)
          (cfc Real.exp (J.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) *ᵥ
            Pi.single 0 1) 0)‖ ≤
      Real.sqrt (2 + 2 * ρ) * ‖WithLp.toLp 2 (fun i : Fin (n - k) =>
        dgkExpCurve J 0 1 (dgkTailIndex hkn i))‖

/-- Constant-two real-Jacobi estimate from the M3.5.5 proposition. -/
theorem real_jacobi_maxFree_two (hM355 : RealJacobiM355)
    {k n : ℕ} [NeZero k] [NeZero n]
    (hk : 3 ≤ k) (hkn : k < n) {J : Matrix (Fin n) (Fin n) ℝ}
    (hJh : J.IsHermitian) (hJ0 : J.PosSemidef) (hJtr : IsTridiagonal J)
    (hJnonneg : ∀ i j, 0 ≤ J i j) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : specNorm J ≤ ρ) :
    ‖WithLp.toLp 2 (cfc Real.exp J *ᵥ Pi.single 0 1 -
        Function.extend (Fin.castLE hkn.le)
          (cfc Real.exp (J.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) *ᵥ
            Pi.single 0 1) 0)‖ ≤
      (2 * ρ ^ 2) * polyDefectNat J (Pi.single 0 1) Real.exp (k - 3) := by
  exact real_jacobi_maxFree_two_of_m355 hk hkn hJh hJ0 hJtr hJnonneg hρ0 hρ
    (hM355 hk hkn hJh hJ0 hJtr hJnonneg hρ0 hρ)

/-- The constant-two shifted estimate, lifted through a full Krylov-grade Lanczos
frame. -/
theorem _root_.Matrix.PosSemidef.norm_exp_sub_lanczosFA_le_two_of_grade_eq
    (hM355 : RealJacobiM355) {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : n → 𝕜) {q : ℕ}
    (hq : q + 1 = krylovGrade A b) {k : ℕ} (hk : 3 ≤ k) (hkq : k < q + 1) :
    ‖WithLp.toLp 2 (cfc Real.exp A *ᵥ b - lanczosFA A Real.exp b k)‖ ≤
      (2 * specNorm A ^ 2) * polyDefectNat A b Real.exp (k - 3) := by
  cases k with
  | zero => omega
  | succ j =>
    let J := lanczosTridiagonalReal A b (q + 1)
    have hJh : J.IsHermitian := isHermitian_lanczosTridiagonalReal hA.1 b (q + 1)
    have hJ0 : J.PosSemidef := hA.posSemidef_lanczosTridiagonalReal b (q + 1)
    have hJtr : IsTridiagonal J := isTridiagonal_lanczosTridiagonalReal A b (q + 1)
    have hJnonneg : ∀ i l, 0 ≤ J i l := hA.lanczosTridiagonalReal_nonneg b (q + 1)
    have hspec : specNorm J ≤ specNorm A := hA.specNorm_lanczosTridiagonalReal_le b hq.le
    have hreal := real_jacobi_maxFree_two hM355 (J := J) (ρ := specNorm A) hk hkq
      hJh hJ0 hJtr hJnonneg (specNorm_nonneg A) hspec
    have hsmall : J.submatrix (Fin.castLE hkq.le) (Fin.castLE hkq.le) =
        lanczosTridiagonalReal A b (j + 1) := by
      dsimp [J]
      exact lanczosTridiagonalReal_submatrix_castLE A b hkq.le
    rw [hsmall] at hreal
    have hreal' : ‖WithLp.toLp 2
        (cfc Real.exp (lanczosTridiagonalReal A b (q + 1)) *ᵥ Pi.single 0 1 -
          Function.extend (Fin.castLE hkq.le)
            (cfc Real.exp (lanczosTridiagonalReal A b (j + 1)) *ᵥ Pi.single 0 1) 0)‖ ≤
        (2 * specNorm A ^ 2) *
          polyDefectNat (lanczosTridiagonalReal A b (q + 1)) (Pi.single 0 1)
            Real.exp (j + 1 - 3) := by
      simpa only [J] using hreal
    exact Matrix.IsHermitian.shift_bound_of_real_jacobi_bound hA.1 b hq (k := j)
      hkq.le (C := 2 * specNorm A ^ 2) hreal'

/-- **Max-free exponential optimality with constant two**, modulo the real-Jacobi
M3.5.5 proposition. The coefficient and the defect are evaluated at the requested
time only. -/
theorem _root_.Matrix.IsHermitian.norm_exp_sub_lanczosFA_le_maxFree_two_of_m355
    (hM355 : RealJacobiM355) {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hA0 : A.PosSemidef) {b : n → 𝕜}
    (_hb : b ≠ 0) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 3 ≤ k) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      2 * (specNorm A) ^ 2 * t ^ 2 * expDefect A b t (k - 3) := by
  by_cases ht0 : t = 0
  · subst t
    rw [hA.cfc_exp_neg_sub_lanczosFA_zero b (by omega)]
    simp
  by_cases hg : krylovGrade A b ≤ k
  · have he := hA.lanczosFA_eq_cfc_mulVec_of_krylovGrade_le
      (fun x => Real.exp (-t * x)) hg
    rw [he, sub_self, WithLp.toLp_zero, norm_zero]
    exact mul_nonneg (by positivity) (expDefect_nonneg A b t (k - 3))
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let M := (-t) • A + (t * specNorm A) • (1 : Matrix n n 𝕜)
  let q := krylovGrade M b - 1
  have hgrade : krylovGrade M b = krylovGrade A b := by
    dsimp [M]
    exact krylovGrade_affine_of_ne_zero A b (neg_ne_zero.mpr ht0) (t * specNorm A)
  have hM0 : M.PosSemidef := by
    dsimp [M]
    exact hA0.posSemidef_shift_specNorm ht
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
    exact Matrix.PosSemidef.norm_exp_sub_lanczosFA_le_two_of_grade_eq
      hM355 hM0 b (q := q) (k := k) hq hk hkq
  have horig : ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
      lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      (2 * specNorm M ^ 2) * expDefect A b t (k - 3) := by
    exact (hA.shifted_exp_bound_iff ht0 (t * specNorm A)
      (2 * specNorm M ^ 2) b k (k - 3)).mp hshifted
  have hspec : specNorm M ≤ t * specNorm A := hA0.specNorm_shift_specNorm_le ht
  have hpow : specNorm M ^ 2 ≤ (t * specNorm A) ^ 2 :=
    pow_le_pow_left₀ (specNorm_nonneg M) hspec 2
  calc
    _ ≤ (2 * specNorm M ^ 2) * expDefect A b t (k - 3) := horig
    _ ≤ (2 * (t * specNorm A) ^ 2) * expDefect A b t (k - 3) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) (expDefect_nonneg A b t (k - 3))
    _ = 2 * (specNorm A) ^ 2 * t ^ 2 * expDefect A b t (k - 3) := by ring

end NLAlib
