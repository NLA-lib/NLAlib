/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
/-
The sharper max-free exponential-factor estimate for real nonnegative Jacobi matrices.
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.JacobiInterface

/-!
# Exponential error bounds for nonnegative Jacobi matrices

Compare leading-block exponential errors with fixed-time polynomial errors.

## Main results

* `dgkExpCurve_eq_cfc_exp_smul`
* `dgkExpCurve_one_eq_cfc`
-/

@[expose] public section

open Filter MeasureTheory NormedSpace
open scoped Topology Matrix Matrix.Norms.L2Operator BigOperators

namespace NLAlib

open NLAlib

/-- CFC exponential curve at scalar time `s`, in the ordinary matrix-exponential notation. -/
theorem dgkExpCurve_eq_cfc_exp_smul {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJh : J.IsHermitian) (z : Fin n) (s : ℝ) :
    dgkExpCurve J z s = cfc (fun x => Real.exp (s * x)) J *ᵥ Pi.single z 1 := by
  rw [dgkExpCurve, hJh.cfc_exp_eq_matrix_exp_smul]

/-- CFC `Real.exp` against the ordinary positive unit-time exponential curve. -/
theorem dgkExpCurve_one_eq_cfc {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJh : J.IsHermitian) (z : Fin n) :
    dgkExpCurve J z 1 = cfc Real.exp J *ᵥ Pi.single z 1 := by
  calc
    dgkExpCurve J z 1 = cfc (fun x => Real.exp (1 * x)) J *ᵥ Pi.single z 1 :=
      dgkExpCurve_eq_cfc_exp_smul hJh z 1
    _ = cfc Real.exp ((1 : ℝ) • J) *ᵥ Pi.single z 1 := by
      rw [hJh.cfc_exp_real_smul]
    _ = _ := by rw [one_smul]

/-- The CFC residual is the difference of the full and zero-extended Jacobi curves. -/
theorem cfc_sub_extend_eq_dgkExpCurve {k n : ℕ} [NeZero k] [NeZero n]
    (hkn : k < n) {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian) :
    cfc Real.exp J *ᵥ Pi.single 0 1 -
        Function.extend (Fin.castLE hkn.le)
          (cfc Real.exp (J.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) *ᵥ
            Pi.single 0 1) 0 =
      dgkExpCurve J 0 1 - dgkExpCurve
        (zeroExtendMatrix (Fin.castLE hkn.le)
          (J.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le))) 0 1 := by
  rw [← dgkExpCurve_one_eq_cfc hJh,
    ← dgkExpCurve_one_eq_cfc (hJh.submatrix (Fin.castLE hkn.le))]
  congr 1
  funext i
  by_cases hi : i ∈ Set.range (Fin.castLE hkn.le)
  · obtain ⟨a, rfl⟩ := hi
    rw [(Fin.castLE_injective hkn.le).extend_apply,
      dgkExpCurve_zeroExtend_apply_castLE hkn.le J 1 a]
  · rw [Function.extend_apply' _ _ _ hi,
      dgkExpCurve_zeroExtend_eq_zero_of_not_range hkn.le _ hi 1]
    simp

/-- Complete sharper fallback for a real nonnegative PSD Jacobi matrix.  There is no
supremum over previous times. -/
theorem real_jacobi_maxFree_exp_factor {k n : ℕ} [NeZero k] [NeZero n]
    (hk : 3 ≤ k) (hkn : k < n) {J : Matrix (Fin n) (Fin n) ℝ}
    (hJh : J.IsHermitian) (hJ0 : J.PosSemidef) (hJtr : IsTridiagonal J)
    (hJnonneg : ∀ i j, 0 ≤ J i j) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : specNorm J ≤ ρ) :
    ‖WithLp.toLp 2 (cfc Real.exp J *ᵥ Pi.single 0 1 -
        Function.extend (Fin.castLE hkn.le)
          (cfc Real.exp (J.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) *ᵥ
            Pi.single 0 1) 0)‖ ≤
      (Real.exp (2 * ρ) * ρ ^ 2 / 8) *
        polyDefectNat J (Pi.single 0 1) Real.exp (k - 3) := by
  cases k with
  | zero => omega
  | succ j =>
    let e := Fin.castLE hkn.le
    let K := J.submatrix e e
    let F := zeroExtendMatrix e K
    let cut := dgkCutoff (Nat.succ_pos j) hkn
    let head := dgkHeadLast (Nat.succ_pos j) hkn
    let u : ℝ → Fin n → ℝ := dgkExpCurve J 0
    let v : ℝ → Fin n → ℝ := dgkExpCurve F 0
    let a : ℝ → ℝ := fun s => v s head
    let b : ℝ → ℝ := fun s => u s head
    let q : ℝ → ℝ := fun s => u s cut
    let T : ℝ := ‖WithLp.toLp 2
      (fun i : Fin (n - (j + 1)) => u 1 (dgkTailIndex hkn i))‖
    have hu_nonneg : ∀ s : ℝ, 0 ≤ s → ∀ i, 0 ≤ u s i := by
      intro s hs i
      exact exp_smul_mulVec_single_nonneg hJnonneg hs 0 i
    have hv_nonneg : ∀ s : ℝ, 0 ≤ s → ∀ i, 0 ≤ v s i := by
      intro s hs i
      apply exp_smul_mulVec_single_nonneg _ hs 0 i
      exact zeroExtendMatrix_nonneg hkn.le (fun a b => hJnonneg _ _)
    have hFh : F.IsHermitian := by
      exact zeroExtendMatrix_isHermitian hkn.le (hJh.submatrix e)
    have hFnonneg : ∀ i l, 0 ≤ F i l :=
      zeroExtendMatrix_nonneg hkn.le (fun a b => hJnonneg _ _)
    have hFle : ∀ i l, F i l ≤ J i l :=
      zeroExtendMatrix_apply_le (Fin.castLE_injective hkn.le) hJnonneg (fun _ _ => le_rfl)
    have hE : ‖WithLp.toLp 2 (u 1 - v 1)‖ ≤
        J cut head * ∫ s : ℝ in (0 : ℝ)..1, Real.exp ((1 - s) * ρ) * a s := by
      exact norm_exp_sub_zeroExtend_le_integral (Nat.succ_pos j) hkn hJh hJtr
        hJnonneg hρ
    have ha : Continuous a := dgkExpCurve_continuous_apply hFh 0 head
    have hb : Continuous b := dgkExpCurve_continuous_apply hJh 0 head
    have ha0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a s := fun s hs => hv_nonneg s hs.1 head
    have hab : ∀ s ∈ Set.Icc (0 : ℝ) 1, a s ≤ b s := by
      intro s hs
      simpa only [a, b, u, v, dgkExpCurve, Matrix.mulVec_single_one, Matrix.col_apply] using
        exp_smul_apply_le_of_apply_le hFnonneg hJnonneg hFle hs.1 head 0
    have hβ : 0 ≤ J cut head := hJnonneg _ _
    have hq : J cut head * ∫ s : ℝ in (0 : ℝ)..1, b s ≤ q 1 := by
      have hu_cont : Continuous u := by
        apply continuous_iff_continuousAt.2
        intro s
        exact (hasDerivAt_ofLp_two (hasDerivAt_dgkExpCurve hJh 0 s)).continuousAt
      have hqder : ∀ s, HasDerivAt q ((J *ᵥ u s) cut) s := by
        intro s
        have h := hasDerivAt_ofLp_two (hasDerivAt_dgkExpCurve hJh 0 s)
        exact hasDerivAt_pi.1 h cut
      have hqcont : Continuous (fun s => (J *ᵥ u s) cut) :=
        (continuous_apply cut).comp (continuous_fixed_mulVec J u hu_cont)
      have hq0 : q 0 = 0 := by
        apply dgkExpCurve_zero_apply_of_ne
        intro hz
        have hval := congrArg Fin.val hz
        simp [cut, dgkCutoff, dgkTailIndex, dgkTailFirst] at hval
      apply mul_integral_le_of_hasDerivAt_unit q (fun s => (J *ᵥ u s) cut)
        b (J cut head) hqder hqcont hb hq0
      intro s hs
      rw [show (J *ᵥ u s) cut =
        ((J.submatrix (dgkTailIndex hkn) (dgkTailIndex hkn)) *ᵥ
          (fun q => u s (dgkTailIndex hkn q))) (dgkTailFirst hkn) +
          J cut head * b s by
        exact dgk_tridiagonal_tail_mulVec (Nat.succ_pos j) hkn hJtr (u s)
          (dgkTailFirst hkn)]
      have hnon : 0 ≤ ((J.submatrix (dgkTailIndex hkn) (dgkTailIndex hkn)) *ᵥ
          (fun q => u s (dgkTailIndex hkn q))) (dgkTailFirst hkn) := by
        simp only [Matrix.mulVec, dotProduct]
        apply Finset.sum_nonneg
        intro l hl
        exact mul_nonneg (hJnonneg _ _) (hu_nonneg s hs.1 _)
      linarith
    have hqT : q 1 ≤ T := by
      have h := PiLp.norm_apply_le (WithLp.toLp 2
        (fun i : Fin (n - (j + 1)) => u 1 (dgkTailIndex hkn i))) (dgkTailFirst hkn)
      have hnon : 0 ≤ dgkExpCurve J 0 1 (dgkTailIndex hkn (dgkTailFirst hkn)) :=
        hu_nonneg 1 zero_le_one _
      simpa only [q, T, u, cut, dgkCutoff, Real.norm_eq_abs, abs_of_nonneg hnon] using h
    have herr : ‖WithLp.toLp 2 (u 1 - v 1)‖ ≤ Real.exp ρ * T :=
      error_le_exp_mul_of_integral_comparison hβ hρ0 ha hb ha0 hab hE hq hqT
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
    have hmono : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, u s i ≤ u 1 i := by
      intro s hs i
      exact exp_smul_mulVec_single_apply_le hJnonneg hs.1 hs.2 0 i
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
    have hfinal := maxFree_exp_integral_scalar_assembly_of_head_le herr hK1 hhead
    rw [cfc_sub_extend_eq_dgkExpCurve hkn hJh]
    exact hfinal

end NLAlib
