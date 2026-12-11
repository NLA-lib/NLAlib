/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.CompleteMaxFreeTwo

/-!
# Max-free Lanczos-FA optimality in the full Krylov space

The M3.5.5 error--tail estimate gives a degree-loss-free counterpart of the
constant-two DGK bound: the Lanczos exponential error is at most
`sqrt (2 + 2 * (t * specNorm A))` times the best approximation error from the same
`k`-step Krylov space, with the defect evaluated at `t` only.

## Main results

* `Matrix.IsHermitian.norm_exp_sub_lanczosFA_le_maxFree_sqrt`
-/

set_option maxHeartbeats 800000

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder NNReal BigOperators

@[expose] public section

namespace NLAlib

open NLAlib

/-- Lift an estimate for the real full-grade Jacobi residual to the original
Hermitian positive-exponential Lanczos error and polynomial defect, for any
explicit degree bound. -/
theorem _root_.Matrix.IsHermitian.shift_bound_of_real_jacobi_bound_of_degree
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (b : n → 𝕜) {q : ℕ}
    (hq : q + 1 = krylovGrade A b) {k d : ℕ} (hkq : k + 1 ≤ q + 1) {C : ℝ}
    (hreal : ‖WithLp.toLp 2
        (cfc Real.exp (lanczosTridiagonalReal A b (q + 1)) *ᵥ Pi.single 0 1 -
          Function.extend (Fin.castLE hkq)
            (cfc Real.exp (lanczosTridiagonalReal A b (k + 1)) *ᵥ Pi.single 0 1) 0)‖ ≤
      C * polyDefectNat (lanczosTridiagonalReal A b (q + 1)) (Pi.single 0 1)
        Real.exp d) :
    ‖WithLp.toLp 2 (cfc Real.exp A *ᵥ b - lanczosFA A Real.exp b (k + 1))‖ ≤
      C * polyDefectNat A b Real.exp d := by
  rw [hA.norm_cfc_exp_sub_lanczosFA_eq_real_of_grade_eq b hq hkq,
    hA.polyDefectNat_lanczosTridiagonalReal_of_grade_eq Real.exp b hq]
  calc
    _ ≤ ‖WithLp.toLp 2 b‖ * (C * polyDefectNat
        (lanczosTridiagonalReal A b (q + 1)) (Pi.single 0 1) Real.exp d) :=
      mul_le_mul_of_nonneg_left hreal (norm_nonneg _)
    _ = C * (‖WithLp.toLp 2 b‖ * polyDefectNat
        (lanczosTridiagonalReal A b (q + 1)) (Pi.single 0 1) Real.exp d) := by
      ring

/-- The shifted full-Krylov-space exponential estimate, lifted through a full
Krylov-grade Lanczos frame. -/
theorem _root_.Matrix.PosSemidef.norm_exp_sub_lanczosFA_le_sqrt_of_grade_eq_of_lanczos_m355
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : n → 𝕜) {q : ℕ}
    (hq : q + 1 = krylovGrade A b) {k : ℕ} (hk : 1 ≤ k) (hkq : k < q + 1) :
    ‖WithLp.toLp 2 (cfc Real.exp A *ᵥ b - lanczosFA A Real.exp b k)‖ ≤
      Real.sqrt (2 + 2 * specNorm A) * polyDefectNat A b Real.exp (k - 1) := by
  cases k with
  | zero => omega
  | succ j =>
    let J := lanczosTridiagonalReal A b (q + 1)
    have hJh : J.IsHermitian := isHermitian_lanczosTridiagonalReal hA.1 b (q + 1)
    have hJtr : IsTridiagonal J := isTridiagonal_lanczosTridiagonalReal A b (q + 1)
    have hspec : specNorm J ≤ specNorm A := hA.specNorm_lanczosTridiagonalReal_le b hq.le
    have hM355 : ‖WithLp.toLp 2 (cfc Real.exp J *ᵥ Pi.single 0 1 -
        Function.extend (Fin.castLE hkq.le)
          (cfc Real.exp (J.submatrix (Fin.castLE hkq.le) (Fin.castLE hkq.le)) *ᵥ
            Pi.single 0 1) 0)‖ ≤
        Real.sqrt (2 + 2 * specNorm A) * ‖WithLp.toLp 2 (fun i : Fin (q + 1 - (j + 1)) =>
          dgkExpCurve J 0 1 (dgkTailIndex hkq i))‖ := by
      simpa only [J] using lanczos_real_jacobi_m355 hA b hq hkq
        (specNorm_nonneg A) hspec
    have hTail : ‖WithLp.toLp 2 (fun i : Fin (q + 1 - (j + 1)) =>
        dgkExpCurve J 0 1 (dgkTailIndex hkq i))‖ ≤
        polyDefectNat J (Pi.single 0 1) Real.exp (j + 1 - 1) := by
      simpa only using dgk_norm_exp_tail_le_polyDefectNat (d := j + 1 - 1)
        hkq hJh hJtr (by omega)
    have hreal := hM355.trans (mul_le_mul_of_nonneg_left hTail (Real.sqrt_nonneg _))
    have hsmall : J.submatrix (Fin.castLE hkq.le) (Fin.castLE hkq.le) =
        lanczosTridiagonalReal A b (j + 1) := by
      dsimp [J]
      exact lanczosTridiagonalReal_submatrix_castLE A b hkq.le
    rw [hsmall] at hreal
    have hreal' : ‖WithLp.toLp 2
        (cfc Real.exp (lanczosTridiagonalReal A b (q + 1)) *ᵥ Pi.single 0 1 -
          Function.extend (Fin.castLE hkq.le)
            (cfc Real.exp (lanczosTridiagonalReal A b (j + 1)) *ᵥ Pi.single 0 1) 0)‖ ≤
        Real.sqrt (2 + 2 * specNorm A) *
          polyDefectNat (lanczosTridiagonalReal A b (q + 1)) (Pi.single 0 1)
            Real.exp (j + 1 - 1) := by
      simpa only [J] using hreal
    exact Matrix.IsHermitian.shift_bound_of_real_jacobi_bound_of_degree hA.1 b hq (k := j)
      hkq.le (C := Real.sqrt (2 + 2 * specNorm A)) hreal'

/-- **Max-free exponential optimality in the full Krylov space.**  The error is at
most `sqrt (2 + 2 * (t * specNorm A))` times the best approximation error from the
same `k`-step Krylov space.  The polynomial defect is evaluated at `t` only. -/
theorem _root_.Matrix.IsHermitian.norm_exp_sub_lanczosFA_le_maxFree_sqrt
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hA0 : A.PosSemidef) {b : n → 𝕜}
    (_hb : b ≠ 0) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      Real.sqrt (2 + 2 * (t * specNorm A)) * expDefect A b t (k - 1) := by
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
      Real.sqrt (2 + 2 * specNorm M) * polyDefectNat M b Real.exp (k - 1) := by
    exact Matrix.PosSemidef.norm_exp_sub_lanczosFA_le_sqrt_of_grade_eq_of_lanczos_m355
      hM0 b (q := q) (k := k) hq hk hkq
  have horig : ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
      lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      Real.sqrt (2 + 2 * specNorm M) * expDefect A b t (k - 1) := by
    exact (hA.shifted_exp_bound_iff ht0 (t * specNorm A)
      (Real.sqrt (2 + 2 * specNorm M)) b k (k - 1)).mp hshifted
  have hspec : specNorm M ≤ t * specNorm A := hA0.specNorm_shift_specNorm_le ht
  have hsqrt : Real.sqrt (2 + 2 * specNorm M) ≤
      Real.sqrt (2 + 2 * (t * specNorm A)) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  calc
    _ ≤ Real.sqrt (2 + 2 * specNorm M) * expDefect A b t (k - 1) := horig
    _ ≤ Real.sqrt (2 + 2 * (t * specNorm A)) * expDefect A b t (k - 1) :=
      mul_le_mul_of_nonneg_right hsqrt (expDefect_nonneg A b t (k - 1))

end NLAlib
