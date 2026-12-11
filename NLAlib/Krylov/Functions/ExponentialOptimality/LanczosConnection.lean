/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.LanczosFA
public import NLAlib.Krylov.Functions.ExponentialOptimality.CfcBridge

/-!
# Exact Lanczos identities for the DGK exponential estimate

This file collects the algebraic bridge between a Hermitian matrix, its Lanczos
basis, and the computed tridiagonal compression.

## Main results

* `krylovGrade_pos_of_ne_zero`
* `Matrix.IsHermitian.hasOrthonormalCols_lanczosMatrix`
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Polynomial

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

open scoped Classical in
/-- The Krylov grade of a nonzero vector is positive. -/
theorem krylovGrade_pos_of_ne_zero (A : Matrix n n 𝕜) {b : n → 𝕜} (hb : b ≠ 0) :
    0 < krylovGrade A b := by
  by_contra hpos
  have hmem : A ^ 0 *ᵥ b ∈ krylovSpace A b 0 :=
    krylovGrade_le_iff.1 (by omega)
  have hbmem : b ∈ (⊥ : Submodule 𝕜 (n → 𝕜)) := by
    simpa [krylovSpace_zero] using hmem
  exact hb ((Submodule.mem_bot 𝕜).1 hbmem)

variable [DecidableEq n]

/-- The computed Lanczos basis has orthonormal columns up to the Krylov grade. -/
theorem _root_.Matrix.IsHermitian.hasOrthonormalCols_lanczosMatrix {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) {q : ℕ} (hq : q ≤ krylovGrade A b) :
    HasOrthonormalCols (lanczosMatrix A b q) := by
  rw [hA.lanczosMatrix_eq_arnoldiMatrix]
  exact hasOrthonormalCols_arnoldiMatrix_iff.mpr hq

omit [DecidableEq n] in
/-- The computed Lanczos tridiagonal matrix is Hermitian. -/
theorem _root_.Matrix.IsHermitian.isHermitian_lanczosTridiagonal {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) (q : ℕ) :
    (lanczosTridiagonal A b q).IsHermitian := by
  classical
  rw [hA.lanczosTridiagonal_eq]
  exact Matrix.isHermitian_conjTranspose_mul_mul _ hA

omit [DecidableEq n] in
/-- A positive semidefinite matrix has positive semidefinite Lanczos compressions. -/
theorem _root_.Matrix.PosSemidef.posSemidef_lanczosTridiagonal {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) (b : n → 𝕜) (q : ℕ) :
    (lanczosTridiagonal A b q).PosSemidef := by
  classical
  rw [hA.1.lanczosTridiagonal_eq]
  exact hA.conjTranspose_mul_mul_same _

/-- Orthonormal Lanczos compression does not increase the spectral norm. -/
theorem _root_.Matrix.IsHermitian.specNorm_lanczosTridiagonal_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) {q : ℕ} (hq : q ≤ krylovGrade A b) :
    specNorm (lanczosTridiagonal A b q) ≤ specNorm A := by
  rw [hA.lanczosTridiagonal_eq]
  exact (hasOrthonormalCols_arnoldiMatrix_iff.mpr hq).specNorm_conjTranspose_mul_mul_le A

omit [DecidableEq n] in
/-- Lanczos coupling coefficients are nonnegative. -/
theorem lanczosState_beta_nonneg (A : Matrix n n 𝕜) (b : n → 𝕜) (j : ℕ) :
    0 ≤ (lanczosState A b j).beta := by
  cases j with
  | zero => exact le_of_eq rfl
  | succ j => exact norm_nonneg _

omit [DecidableEq n] in
/-- The residual vector in one Lanczos step is the next coefficient times the next vector. -/
theorem lanczosState_succ_beta_smul_cur (A : Matrix n n 𝕜) (b : n → 𝕜) (j : ℕ) :
    ((lanczosState A b (j + 1)).beta : 𝕜) • (lanczosState A b (j + 1)).cur =
      A *ᵥ (lanczosState A b j).cur - ((lanczosState A b j).beta : 𝕜) •
        (lanczosState A b j).prev - (lanczosAlpha A (lanczosState A b j) : 𝕜) •
          (lanczosState A b j).cur := by
  let w := A *ᵥ (lanczosState A b j).cur - ((lanczosState A b j).beta : 𝕜) •
    (lanczosState A b j).prev - (lanczosAlpha A (lanczosState A b j) : 𝕜) •
      (lanczosState A b j).cur
  change (‖WithLp.toLp 2 w‖ : 𝕜) • ((‖WithLp.toLp 2 w‖⁻¹ : 𝕜) • w) = w
  by_cases hw : w = 0
  · simp [hw]
  · have hn : ‖WithLp.toLp 2 w‖ ≠ 0 := by simpa using hw
    rw [smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
      mul_inv_cancel₀ hn, RCLike.ofReal_one, one_smul]

omit [DecidableEq n] in
/-- The three-term vector recurrence, including its zero value after breakdown. -/
theorem lanczosState_mulVec_cur (A : Matrix n n 𝕜) (b : n → 𝕜) (j : ℕ) :
    A *ᵥ (lanczosState A b j).cur =
      ((lanczosState A b j).beta : 𝕜) • (lanczosState A b j).prev +
        (lanczosAlpha A (lanczosState A b j) : 𝕜) • (lanczosState A b j).cur +
          ((lanczosState A b (j + 1)).beta : 𝕜) • (lanczosState A b (j + 1)).cur := by
  rw [lanczosState_succ_beta_smul_cur]
  abel

omit [DecidableEq n] in
/-- One column of the product of the Lanczos basis and its tridiagonal compression. -/
theorem lanczosMatrix_mul_lanczosTridiagonal_apply (A : Matrix n n 𝕜) (b : n → 𝕜)
    {k : ℕ} (a : n) (j : Fin k) :
    (lanczosMatrix A b k * lanczosTridiagonal A b k) a j =
      (lanczosState A b j).beta * (lanczosState A b j).prev a +
        lanczosAlpha A (lanczosState A b j) * (lanczosState A b j).cur a +
        if (j : ℕ) + 1 < k then
          (lanczosState A b ((j : ℕ) + 1)).beta *
            (lanczosState A b ((j : ℕ) + 1)).cur a
        else 0 := by
  obtain ⟨j, hj⟩ := j
  simp only [Matrix.mul_apply, lanczosMatrix, lanczosTridiagonal, Matrix.of_apply]
  have hterm : ∀ l : Fin k, (lanczosState A b l).cur a *
      (if l = ⟨j, hj⟩ then (lanczosAlpha A (lanczosState A b l) : 𝕜)
        else if (l : ℕ) = j + 1 then ((lanczosState A b l).beta : 𝕜)
        else if j = (l : ℕ) + 1 then ((lanczosState A b j).beta : 𝕜) else 0) =
      (fun m : ℕ =>
        (if m = j then (lanczosAlpha A (lanczosState A b j) : 𝕜) *
          (lanczosState A b j).cur a else 0) +
        (if m = j + 1 then ((lanczosState A b (j + 1)).beta : 𝕜) *
          (lanczosState A b (j + 1)).cur a else 0) +
        (if m + 1 = j then ((lanczosState A b j).beta : 𝕜) *
          (lanczosState A b j).prev a else 0)) l := by
    intro l
    obtain ⟨l, hl⟩ := l
    simp only [Fin.mk.injEq]
    split_ifs <;> first | (exfalso; omega) |
      (subst_vars; simp [lanczosState, lanczosStep] <;> ring)
  rw [Finset.sum_congr rfl fun l _ => hterm l, Fin.sum_univ_eq_sum_range
    (fun m : ℕ =>
      (if m = j then (lanczosAlpha A (lanczosState A b j) : 𝕜) *
        (lanczosState A b j).cur a else 0) +
      (if m = j + 1 then ((lanczosState A b (j + 1)).beta : 𝕜) *
        (lanczosState A b (j + 1)).cur a else 0) +
      (if m + 1 = j then ((lanczosState A b j).beta : 𝕜) *
        (lanczosState A b j).prev a else 0)) k]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range k) j, Finset.sum_ite_eq' (Finset.range k) (j + 1),
    if_pos (Finset.mem_range.2 hj)]
  have hprev : ∑ m ∈ Finset.range k,
      (if m + 1 = j then ((lanczosState A b j).beta : 𝕜) *
        (lanczosState A b j).prev a else 0) =
      (lanczosState A b j).beta * (lanczosState A b j).prev a := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [lanczosState]
    · rw [Finset.sum_eq_single (j - 1)]
      · rw [if_pos (by omega)]
      · intro m _ hm
        rw [if_neg (by omega)]
      · intro hm
        exact absurd (Finset.mem_range.2 (by omega)) hm
  rw [hprev]
  simp only [Finset.mem_range]
  ring

omit [DecidableEq n] in
/-- **Matrix-form Lanczos recurrence.** The final rank-one term contains precisely the
coupling to the next Lanczos vector. -/
theorem mul_lanczosMatrix (A : Matrix n n 𝕜) (b : n → 𝕜) (k : ℕ) :
    A * lanczosMatrix A b (k + 1) =
      lanczosMatrix A b (k + 1) * lanczosTridiagonal A b (k + 1) +
        Matrix.vecMulVec
          (((lanczosState A b (k + 1)).beta : 𝕜) • (lanczosState A b (k + 1)).cur)
          (Pi.single (Fin.last k) 1) := by
  ext a j
  have hAQ : (A * lanczosMatrix A b (k + 1)) a j =
      (A *ᵥ (lanczosState A b j).cur) a := by
    simp only [Matrix.mul_apply, lanczosMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Matrix.add_apply, hAQ, lanczosState_mulVec_cur,
    lanczosMatrix_mul_lanczosTridiagonal_apply]
  simp only [Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlast : j = Fin.last k ↔ (j : ℕ) = k := by
    rw [Fin.ext_iff, Fin.val_last]
  by_cases hj : (j : ℕ) + 1 < k + 1
  · rw [if_pos hj, Pi.single_eq_of_ne (fun h => by rw [hlast] at h; omega)]
    ring
  · have hj' : (j : ℕ) = k := by omega
    rw [if_neg hj, Pi.single_apply, if_pos (hlast.2 hj')]
    have hcur : (lanczosState A b ((j : ℕ) + 1)).cur =
        (lanczosState A b (k + 1)).cur := congrArg (fun m => (lanczosState A b m).cur) (by omega)
    have hbeta : (lanczosState A b ((j : ℕ) + 1)).beta =
        (lanczosState A b (k + 1)).beta := congrArg (fun m => (lanczosState A b m).beta) (by omega)
    rw [hcur, hbeta]
    ring

/-- A coupling coefficient at or beyond the grade vanishes. -/
theorem _root_.Matrix.IsHermitian.lanczosState_beta_eq_zero_of_krylovGrade_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) {j : ℕ} (hj : krylovGrade A b ≤ j) :
    (lanczosState A b j).beta = 0 := by
  cases j with
  | zero => rfl
  | succ j => exact (hA.lanczosState_beta_eq_zero_iff b j).2 hj

/-- Strictly before breakdown, each genuine Lanczos coupling coefficient is positive. -/
theorem _root_.Matrix.IsHermitian.lanczosState_beta_succ_pos {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) {j : ℕ} (hj : j + 1 < krylovGrade A b) :
    0 < (lanczosState A b (j + 1)).beta := by
  have hne : (lanczosState A b (j + 1)).beta ≠ 0 := by
    intro hzero
    have hgrade := (hA.lanczosState_beta_eq_zero_iff b j).1 hzero
    omega
  exact lt_of_le_of_ne (lanczosState_beta_nonneg A b _) (Ne.symm hne)

/-- Before breakdown, a Lanczos coupling coefficient is an off-diagonal entry of the next
compression, hence is bounded by the spectral norm of the original matrix. -/
theorem _root_.Matrix.IsHermitian.lanczosState_beta_succ_le_specNorm {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) (j : ℕ) (hj : j + 2 ≤ krylovGrade A b) :
    (lanczosState A b (j + 1)).beta ≤ specNorm A := by
  let i : Fin (j + 2) := ⟨j + 1, by omega⟩
  let l : Fin (j + 2) := ⟨j, by omega⟩
  have hentry : lanczosTridiagonal A b (j + 2) i l =
      ((lanczosState A b (j + 1)).beta : 𝕜) := by
    simp [lanczosTridiagonal, i, l, Fin.ext_iff]
  calc
    (lanczosState A b (j + 1)).beta = ‖((lanczosState A b (j + 1)).beta : 𝕜)‖ := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (lanczosState_beta_nonneg A b _)]
    _ = ‖lanczosTridiagonal A b (j + 2) i l‖ := by rw [hentry]
    _ ≤ specNorm (lanczosTridiagonal A b (j + 2)) := norm_apply_le_specNorm _ _ _
    _ ≤ specNorm A := hA.specNorm_lanczosTridiagonal_le b hj

omit [DecidableEq n] in
/-- Every Lanczos coupling coefficient is bounded by `specNorm A`; at breakdown the coefficient
is zero. -/
theorem _root_.Matrix.IsHermitian.lanczosState_beta_le_specNorm {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) (j : ℕ) :
    (lanczosState A b j).beta ≤ specNorm A := by
  classical
  cases j with
  | zero => exact specNorm_nonneg A
  | succ j =>
      by_cases hj : krylovGrade A b ≤ j + 1
      · rw [hA.lanczosState_beta_eq_zero_of_krylovGrade_le b hj]
        exact specNorm_nonneg A
      · exact hA.lanczosState_beta_succ_le_specNorm b j (by omega)

omit [DecidableEq n] in
/-- Any subdiagonal entry of a computed Lanczos compression is its corresponding coupling. -/
theorem lanczosTridiagonal_subdiagonal_apply (A : Matrix n n 𝕜) (b : n → 𝕜)
    {N m : ℕ} (hm : 0 < m) (hmN : m < N) :
    lanczosTridiagonal A b N ⟨m, hmN⟩ ⟨m - 1, by omega⟩ =
      ((lanczosState A b m).beta : 𝕜) := by
  simp only [lanczosTridiagonal, Matrix.of_apply, Fin.mk.injEq]
  rw [if_neg (by omega), if_pos (by omega)]

omit [DecidableEq n] in
/-- The norm of a subdiagonal Lanczos entry is the nonnegative coupling coefficient. -/
theorem norm_lanczosTridiagonal_subdiagonal (A : Matrix n n 𝕜) (b : n → 𝕜)
    {N m : ℕ} (hm : 0 < m) (hmN : m < N) :
    ‖lanczosTridiagonal A b N ⟨m, hmN⟩ ⟨m - 1, by omega⟩‖ =
      (lanczosState A b m).beta := by
  rw [lanczosTridiagonal_subdiagonal_apply A b hm hmN, RCLike.norm_ofReal,
    abs_of_nonneg (lanczosState_beta_nonneg A b m)]

/-- At a successor index equal to the grade, the rank-one Lanczos term vanishes, so the full
Lanczos frame is invariant under `A`. -/
theorem _root_.Matrix.IsHermitian.mul_lanczosMatrix_of_grade_eq {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) {q : ℕ} (hq : q + 1 = krylovGrade A b) :
    A * lanczosMatrix A b (q + 1) =
      lanczosMatrix A b (q + 1) * lanczosTridiagonal A b (q + 1) := by
  rw [mul_lanczosMatrix, hA.lanczosState_beta_eq_zero_of_krylovGrade_le b (by omega)]
  simp

omit [DecidableEq n] in
/-- The columns of a longer computed Lanczos basis restrict to the shorter basis. -/
theorem _root_.Matrix.IsHermitian.lanczosMatrix_submatrix_castLE {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) {q q' : ℕ} (h : q ≤ q') :
    (lanczosMatrix A b q').submatrix id (Fin.castLE h) = lanczosMatrix A b q := by
  classical
  rw [hA.lanczosMatrix_eq_arnoldiMatrix, hA.lanczosMatrix_eq_arnoldiMatrix]
  exact arnoldiMatrix_submatrix_castLE A b h

omit [DecidableEq n] in
/-- The smaller Lanczos compression is the corresponding leading principal block of every
larger compression. -/
theorem _root_.Matrix.IsHermitian.lanczosTridiagonal_submatrix_castLE {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) {q q' : ℕ} (h : q ≤ q') :
    (lanczosTridiagonal A b q').submatrix (Fin.castLE h) (Fin.castLE h) =
      lanczosTridiagonal A b q := by
  classical
  rw [hA.lanczosTridiagonal_eq, hA.lanczosTridiagonal_eq,
    ← arnoldiMatrix_submatrix_castLE A b h]
  rfl

/-- The residual left after multiplying a Lanczos-FA vector by `A` and subtracting the compressed
tridiagonal action is its explicit final-coordinate rank-one term. -/
theorem _root_.Matrix.IsHermitian.mulVec_lanczosFA {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (b : n → 𝕜) (k : ℕ) :
    A *ᵥ lanczosFA A f b (k + 1) =
      (‖WithLp.toLp 2 b‖ : 𝕜) •
          (lanczosMatrix A b (k + 1) *ᵥ
            (lanczosTridiagonal A b (k + 1) *ᵥ
              (cfc f (lanczosTridiagonal A b (k + 1)) *ᵥ Pi.single 0 1))) +
        (((‖WithLp.toLp 2 b‖ : 𝕜) *
            ((cfc f (lanczosTridiagonal A b (k + 1)) *ᵥ Pi.single 0 1) (Fin.last k)) *
            ((lanczosState A b (k + 1)).beta : 𝕜)) • (lanczosState A b (k + 1)).cur) := by
  rw [hA.lanczosFA_eq_lanczosMatrix, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    mul_lanczosMatrix, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec,
    single_one_dotProduct, op_smul_eq_smul, smul_add, smul_smul, smul_smul]

/-- Subtracting the compressed tridiagonal action from `A u_k` isolates the Lanczos residual. -/
theorem _root_.Matrix.IsHermitian.mulVec_lanczosFA_sub_compressed {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (f : ℝ → ℝ) (b : n → 𝕜) (k : ℕ) :
    A *ᵥ lanczosFA A f b (k + 1) -
        (‖WithLp.toLp 2 b‖ : 𝕜) •
          (lanczosMatrix A b (k + 1) *ᵥ
            (lanczosTridiagonal A b (k + 1) *ᵥ
              (cfc f (lanczosTridiagonal A b (k + 1)) *ᵥ Pi.single 0 1))) =
      (((‖WithLp.toLp 2 b‖ : 𝕜) *
          ((cfc f (lanczosTridiagonal A b (k + 1)) *ᵥ Pi.single 0 1) (Fin.last k)) *
          ((lanczosState A b (k + 1)).beta : 𝕜)) • (lanczosState A b (k + 1)).cur) := by
  rw [hA.mulVec_lanczosFA]
  abel

/-- Before the grade, every computed Lanczos vector has Euclidean norm one. -/
theorem _root_.Matrix.IsHermitian.norm_toLp_lanczosState_cur {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) {j : ℕ} (hj : j < krylovGrade A b) :
    ‖WithLp.toLp 2 (lanczosState A b j).cur‖ = 1 := by
  have hQ := hA.hasOrthonormalCols_lanczosMatrix b (show j + 1 ≤ krylovGrade A b by omega)
  have hnorm := hQ.norm_toLp_col (Fin.last j)
  have hcol : (lanczosMatrix A b (j + 1)).col (Fin.last j) =
      (lanczosState A b j).cur := by
    funext i
    rfl
  rwa [hcol] at hnorm

/-- The norm of the rank-one Lanczos residual is the starting norm, the coupling coefficient,
and the final coordinate of the compressed vector. This also holds at breakdown, where the
coupling coefficient vanishes. -/
theorem _root_.Matrix.IsHermitian.norm_toLp_lanczosFA_residual {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (f : ℝ → ℝ) (b : n → 𝕜) (k : ℕ) :
    ‖WithLp.toLp 2 (A *ᵥ lanczosFA A f b (k + 1) -
        (‖WithLp.toLp 2 b‖ : 𝕜) •
          (lanczosMatrix A b (k + 1) *ᵥ
            (lanczosTridiagonal A b (k + 1) *ᵥ
              (cfc f (lanczosTridiagonal A b (k + 1)) *ᵥ Pi.single 0 1))))‖ =
      ‖WithLp.toLp 2 b‖ * (lanczosState A b (k + 1)).beta *
        ‖(cfc f (lanczosTridiagonal A b (k + 1)) *ᵥ Pi.single 0 1) (Fin.last k)‖ := by
  by_cases hg : krylovGrade A b ≤ k + 1
  · rw [hA.mulVec_lanczosFA_sub_compressed,
      hA.lanczosState_beta_eq_zero_of_krylovGrade_le b hg]
    simp
  · rw [hA.mulVec_lanczosFA_sub_compressed, WithLp.toLp_smul, norm_smul,
      hA.norm_toLp_lanczosState_cur b (show k + 1 < krylovGrade A b by omega)]
    simp only [norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg (WithLp.toLp 2 b)),
      abs_of_nonneg (lanczosState_beta_nonneg A b (k + 1))]
    ring

/-- At time zero, every positive-step Lanczos-FA exponential approximation returns the initial
vector exactly. -/
theorem _root_.Matrix.IsHermitian.lanczosFA_exp_neg_zero {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) {k : ℕ} (hk : 0 < k) :
    lanczosFA A (fun x => Real.exp (-(0 : ℝ) * x)) b k = b := by
  have h := hA.lanczosFA_eval (p := (1 : ℝ[X])) b (q := k) (by simpa using hk)
  simpa using h

/-- The full exponential error vanishes at time zero. -/
theorem _root_.Matrix.IsHermitian.cfc_exp_neg_sub_lanczosFA_zero {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) {k : ℕ} (hk : 0 < k) :
    cfc (fun x => Real.exp (-(0 : ℝ) * x)) A *ᵥ b -
      lanczosFA A (fun x => Real.exp (-(0 : ℝ) * x)) b k = 0 := by
  rw [hA.cfc_exp_neg_zero_mulVec, hA.lanczosFA_exp_neg_zero b hk, sub_self]

/-- The normalized initial vector is the first column of every orthonormal Lanczos frame. -/
theorem _root_.Matrix.IsHermitian.eq_lanczosMatrix_mulVec_single {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) {q : ℕ} (hq : q + 1 ≤ krylovGrade A b) :
    b = (‖WithLp.toLp 2 b‖ : 𝕜) •
      (lanczosMatrix A b (q + 1) *ᵥ Pi.single 0 1) := by
  have hQ := hA.hasOrthonormalCols_lanczosMatrix b hq
  have hb : lanczosMatrix A b (q + 1) *ᵥ
      ((lanczosMatrix A b (q + 1))ᴴ *ᵥ b) = b := by
    have hmem : b ∈ LinearMap.range (lanczosMatrix A b (q + 1)).mulVecLin := by
      rw [hA.lanczosMatrix_eq_arnoldiMatrix, range_arnoldiMatrix]
      exact self_mem_krylovSpace A b (Nat.succ_pos q)
    obtain ⟨y, hy⟩ := hmem
    change lanczosMatrix A b (q + 1) *ᵥ y = b at hy
    calc
      lanczosMatrix A b (q + 1) *ᵥ ((lanczosMatrix A b (q + 1))ᴴ *ᵥ b) =
          lanczosMatrix A b (q + 1) *ᵥ
            ((lanczosMatrix A b (q + 1))ᴴ *ᵥ (lanczosMatrix A b (q + 1) *ᵥ y)) := by
        rw [hy]
      _ = lanczosMatrix A b (q + 1) *ᵥ y := by
        rw [hQ.conjTranspose_mulVec_mulVec]
      _ = b := hy
  calc
    b = lanczosMatrix A b (q + 1) *ᵥ ((lanczosMatrix A b (q + 1))ᴴ *ᵥ b) := hb.symm
    _ = lanczosMatrix A b (q + 1) *ᵥ
        ((‖WithLp.toLp 2 b‖ : 𝕜) • Pi.single 0 1) := by
      rw [hA.lanczosMatrix_eq_arnoldiMatrix, conjTranspose_arnoldiMatrix_mulVec_self]
    _ = _ := by rw [Matrix.mulVec_smul]

/-- At a successor index equal to the grade, the full tridiagonal frame represents every
continuous-functional-calculus action on the starting vector. -/
theorem _root_.Matrix.IsHermitian.cfc_mulVec_eq_lanczosMatrix_of_grade_eq {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (f : ℝ → ℝ) (b : n → 𝕜) {q : ℕ}
    (hq : q + 1 = krylovGrade A b) :
    cfc f A *ᵥ b = (‖WithLp.toLp 2 b‖ : 𝕜) •
      (lanczosMatrix A b (q + 1) *ᵥ
        (cfc f (lanczosTridiagonal A b (q + 1)) *ᵥ Pi.single 0 1)) := by
  calc
    cfc f A *ᵥ b = lanczosFA A f b (q + 1) :=
      (hA.lanczosFA_eq_cfc_mulVec_of_krylovGrade_le f (by omega)).symm
    _ = _ := hA.lanczosFA_eq_lanczosMatrix f b q

/-- Euclidean defects of any two cfc actions transfer exactly to the full grade frame. -/
theorem _root_.Matrix.IsHermitian.norm_toLp_cfc_mulVec_sub_cfc_mulVec_eq_of_grade_eq
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f g : ℝ → ℝ) (b : n → 𝕜) {q : ℕ}
    (hq : q + 1 = krylovGrade A b) :
    ‖WithLp.toLp 2 (cfc f A *ᵥ b - cfc g A *ᵥ b)‖ =
      ‖WithLp.toLp 2 b‖ *
        ‖WithLp.toLp 2 (cfc f (lanczosTridiagonal A b (q + 1)) *ᵥ Pi.single 0 1 -
          cfc g (lanczosTridiagonal A b (q + 1)) *ᵥ Pi.single 0 1)‖ := by
  have hQ := hA.hasOrthonormalCols_lanczosMatrix b (show q + 1 ≤ krylovGrade A b by omega)
  rw [hA.cfc_mulVec_eq_lanczosMatrix_of_grade_eq f b hq,
    hA.cfc_mulVec_eq_lanczosMatrix_of_grade_eq g b hq, ← smul_sub, ← Matrix.mulVec_sub,
    WithLp.toLp_smul, norm_smul, hQ.norm_toLp_mulVec, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg (WithLp.toLp 2 b))]

/-- The full grade frame exactly transfers every functional-calculus/polynomial Krylov defect,
with the stated factor `‖b‖`. This is the operational form of the DGK grade-invariance step. -/
theorem _root_.Matrix.IsHermitian.norm_toLp_cfc_mulVec_sub_aeval_mulVec_eq_of_grade_eq
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) (p : ℝ[X]) (b : n → 𝕜)
    {q : ℕ} (hq : q + 1 = krylovGrade A b) :
    ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖ =
      ‖WithLp.toLp 2 b‖ *
        ‖WithLp.toLp 2 (cfc f (lanczosTridiagonal A b (q + 1)) *ᵥ Pi.single 0 1 -
          aeval (lanczosTridiagonal A b (q + 1)) p *ᵥ Pi.single 0 1)‖ := by
  have hQ := hA.hasOrthonormalCols_lanczosMatrix b (show q + 1 ≤ krylovGrade A b by omega)
  have hb := hA.eq_lanczosMatrix_mulVec_single b (show q + 1 ≤ krylovGrade A b by omega)
  conv_lhs => rw [hb]
  simpa only [abs_of_nonneg (norm_nonneg (WithLp.toLp 2 b))] using
    hQ.norm_toLp_cfc_mulVec_sub_aeval_mulVec_eq hA
      (hA.isHermitian_lanczosTridiagonal b (q + 1)) (hA.mul_lanczosMatrix_of_grade_eq b hq)
      f p ‖WithLp.toLp 2 b‖ (Pi.single 0 1)

end NLAlib
