/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.ShiftReduction
public import NLAlib.Krylov.Functions.ExponentialOptimality.RealJacobiMaxFree

/-!
# Fixed-time exponential error bounds for Lanczos

Transfer a Jacobi error comparison to the original matrix function problem.

## Main results

* `Matrix.PosSemidef.norm_exp_sub_lanczosFA_le_exp_factor_of_grade_eq`
* `Matrix.IsHermitian.norm_exp_sub_lanczosFA_le_maxFree_exp_factor`
-/

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder NNReal

@[expose] public section

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The shifted real Jacobi estimate, lifted through a full Krylov-grade Lanczos frame. -/
theorem _root_.Matrix.PosSemidef.norm_exp_sub_lanczosFA_le_exp_factor_of_grade_eq
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : n → 𝕜) {q : ℕ}
    (hq : q + 1 = krylovGrade A b) {k : ℕ} (hk : 3 ≤ k) (hkq : k < q + 1) :
    ‖WithLp.toLp 2 (cfc Real.exp A *ᵥ b - lanczosFA A Real.exp b k)‖ ≤
      (Real.exp (2 * specNorm A) * specNorm A ^ 2 / 8) *
        polyDefectNat A b Real.exp (k - 3) := by
  cases k with
  | zero => omega
  | succ j =>
    let J := lanczosTridiagonalReal A b (q + 1)
    have hJh : J.IsHermitian := isHermitian_lanczosTridiagonalReal hA.1 b (q + 1)
    have hJ0 : J.PosSemidef := hA.posSemidef_lanczosTridiagonalReal b (q + 1)
    have hJtr : IsTridiagonal J := isTridiagonal_lanczosTridiagonalReal A b (q + 1)
    have hJnonneg : ∀ i l, 0 ≤ J i l := hA.lanczosTridiagonalReal_nonneg b (q + 1)
    have hspec : specNorm J ≤ specNorm A := hA.specNorm_lanczosTridiagonalReal_le b hq.le
    have hreal := real_jacobi_maxFree_exp_factor (J := J) (ρ := specNorm A) hk hkq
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
        (Real.exp (2 * specNorm A) * specNorm A ^ 2 / 8) *
          polyDefectNat (lanczosTridiagonalReal A b (q + 1)) (Pi.single 0 1)
            Real.exp (j + 1 - 3) := by
      simpa only [J] using hreal
    exact Matrix.IsHermitian.shift_bound_of_real_jacobi_bound hA.1 b hq (k := j)
      hkq.le (C := Real.exp (2 * specNorm A) * specNorm A ^ 2 / 8) hreal'

/-- **Max-free exponential optimality, sharp-fallback form.**  This resolves the
supremum question with an explicit exponential-in-band coefficient. -/
theorem _root_.Matrix.IsHermitian.norm_exp_sub_lanczosFA_le_maxFree_exp_factor
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hA0 : A.PosSemidef) {b : n → 𝕜}
    (_hb : b ≠ 0) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 3 ≤ k) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      (Real.exp (2 * (t * specNorm A)) * (t * specNorm A) ^ 2 / 8) *
        expDefect A b t (k - 3) := by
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
      (Real.exp (2 * specNorm M) * specNorm M ^ 2 / 8) *
        polyDefectNat M b Real.exp (k - 3) := by
    exact Matrix.PosSemidef.norm_exp_sub_lanczosFA_le_exp_factor_of_grade_eq
      hM0 b (q := q) (k := k) hq hk hkq
  have horig : ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
      lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      (Real.exp (2 * specNorm M) * specNorm M ^ 2 / 8) *
        expDefect A b t (k - 3) := by
    exact (hA.shifted_exp_bound_iff ht0 (t * specNorm A)
      (Real.exp (2 * specNorm M) * specNorm M ^ 2 / 8) b k (k - 3)).mp hshifted
  exact maxFree_exp_integral_scalar_coarsen
    (E := ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
      lanczosFA A (fun x => Real.exp (-t * x)) b k)‖)
    (rho := specNorm M) (t := t) (a := specNorm A) (D := expDefect A b t (k - 3))
    (specNorm_nonneg M) (expDefect_nonneg A b t (k - 3))
    (hA0.specNorm_shift_specNorm_le ht) horig

end NLAlib
