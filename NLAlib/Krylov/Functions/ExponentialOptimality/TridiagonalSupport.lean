/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.LanczosFA

/-!
# Support and leading-block transfer for powers of tridiagonal matrices

A walk of length `j` from coordinate zero in a tridiagonal matrix cannot reach a coordinate
larger than `j`. This file turns that observation into polynomial annihilator and
leading-block transfer lemmas used in the exact-arithmetic DGK exponential bound.

## Main results

* `IsTridiagonal.pow_apply_eq_zero_of_add_lt`
* `IsTridiagonal.submatrix_castLE`
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace NLAlib

variable {R : Type*} [CommSemiring R]

/-- A power of a tridiagonal matrix has the expected lower bandwidth from the first
coordinate: `(T ^ p) i j = 0` when `p + j < i`. -/
theorem IsTridiagonal.pow_apply_eq_zero_of_add_lt {m : ℕ}
    {T : Matrix (Fin m) (Fin m) R} (hT : IsTridiagonal T) (p : ℕ) {i j : Fin m}
    (h : p + (j : ℕ) < (i : ℕ)) : (T ^ p) i j = 0 := by
  induction p generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    exact fun hij => by rw [hij] at h; omega
  | succ p ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : (l : ℕ) ≤ (j : ℕ) + 1
    · rw [ih (by omega), zero_mul]
    · rw [hT l j (Or.inr (by omega)), mul_zero]

/-- The leading square submatrix of a tridiagonal matrix is tridiagonal. -/
theorem IsTridiagonal.submatrix_castLE {k n : ℕ} (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) R} (hT : IsTridiagonal T) :
    IsTridiagonal (T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) := by
  intro i j hij
  exact hT _ _ hij

/-- Entries of low powers above the leading `k × k` block depend only on that block.
For `i j : Fin k`, the `(i, j)` entries agree whenever `p + j < k`. -/
theorem IsTridiagonal.pow_submatrix_castLE_apply {k n : ℕ} (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) R} (hT : IsTridiagonal T) :
    ∀ (p : ℕ) (i j : Fin k), p + (j : ℕ) < k →
      (T ^ p) (Fin.castLE hkn i) (Fin.castLE hkn j) =
        ((T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) ^ p) i j := by
  intro p
  induction p with
  | zero =>
    intro i j _
    simp only [pow_zero, Matrix.one_apply, Fin.castLE_inj]
  | succ p ih =>
    intro i j hp
    let S := T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)
    rw [pow_succ', Matrix.mul_apply, pow_succ', Matrix.mul_apply]
    refine (Fintype.sum_of_injective (Fin.castLE hkn) (Fin.castLE_injective hkn)
      (fun l : Fin k => S i l * (S ^ p) l j)
      (fun l : Fin n => T (Fin.castLE hkn i) l *
        (T ^ p) l (Fin.castLE hkn j)) (fun l hl => ?_) (fun l => ?_)).symm
    · have hkl : k ≤ (l : ℕ) := by
        by_contra hlk
        exact hl ⟨⟨l, not_le.mp hlk⟩, Fin.ext rfl⟩
      rw [hT.pow_apply_eq_zero_of_add_lt p (i := l) (j := Fin.castLE hkn j) (by simp; omega),
        mul_zero]
    · rw [ih l j (by omega)]
      rfl

variable {S : Type*} [CommSemiring S] [Algebra S R]

/-- A polynomial in a tridiagonal matrix has the same bandwidth as its degree allows:
`(aeval T q) i j = 0` when `q.natDegree + j < i`. -/
theorem IsTridiagonal.aeval_apply_eq_zero_of_natDegree_add_lt {m : ℕ}
    {T : Matrix (Fin m) (Fin m) R} (hT : IsTridiagonal T) {q : S[X]} {i j : Fin m}
    (h : q.natDegree + (j : ℕ) < (i : ℕ)) : aeval T q i j = 0 := by
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [Matrix.smul_apply, hT.pow_apply_eq_zero_of_add_lt d
    (by rw [Finset.mem_range] at hd; omega), smul_zero]

/-- In particular, a polynomial of degree smaller than `i` annihilates the `(i, 0)`
entry of the first Krylov coordinate vector. -/
theorem IsTridiagonal.aeval_apply_zero_eq_zero {m : ℕ} [NeZero m]
    {T : Matrix (Fin m) (Fin m) R} (hT : IsTridiagonal T) {q : S[X]} {i : Fin m}
    (h : q.natDegree < (i : ℕ)) : aeval T q i 0 = 0 := by
  exact hT.aeval_apply_eq_zero_of_natDegree_add_lt (by simpa using h)

/-- The last entry of `q(T)e₀` vanishes whenever `deg q` is smaller than the last
index. This is the annihilator used in DGK's defect equation. -/
theorem IsTridiagonal.aeval_last_mulVec_single_zero_eq_zero {m : ℕ}
    {T : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hT : IsTridiagonal T) {q : S[X]}
    (hq : q.natDegree < m) :
    (aeval T q *ᵥ Pi.single 0 1) (Fin.last m) = 0 := by
  rw [Matrix.mulVec_single_one, Matrix.col_apply]
  exact hT.aeval_apply_zero_eq_zero (by simpa using hq)

/-- Low-degree polynomials of a tridiagonal matrix and of its leading `k × k` block
agree on every entry `(i, j)` with `deg q + j < k`. -/
theorem IsTridiagonal.aeval_submatrix_castLE_apply {k n : ℕ} (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) R} (hT : IsTridiagonal T) {q : S[X]}
    (i j : Fin k) (h : q.natDegree + (j : ℕ) < k) :
    aeval T q (Fin.castLE hkn i) (Fin.castLE hkn j) =
      aeval (T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) q i j := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_range] at hd
  rw [Matrix.smul_apply, Matrix.smul_apply,
    hT.pow_submatrix_castLE_apply hkn d i j (by omega)]

/-- A low-degree Krylov vector in a tridiagonal matrix is the zero-extension of the
corresponding Krylov vector for its leading block. -/
theorem IsTridiagonal.aeval_mulVec_single_submatrix_castLE {k n : ℕ} (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) R} (hT : IsTridiagonal T) {q : S[X]}
    (j : Fin k) (h : q.natDegree + (j : ℕ) < k) :
    aeval T q *ᵥ Pi.single (Fin.castLE hkn j) 1 =
      Function.extend (Fin.castLE hkn)
        (aeval (T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) q *ᵥ Pi.single j 1) 0 := by
  funext i
  by_cases hi : i ∈ Set.range (Fin.castLE hkn)
  · obtain ⟨i', rfl⟩ := hi
    rw [(Fin.castLE_injective hkn).extend_apply]
    simp only [Matrix.mulVec_single_one, Matrix.col_apply]
    exact hT.aeval_submatrix_castLE_apply hkn i' j h
  · have hki : k ≤ (i : ℕ) := by
      by_contra hik
      exact hi ⟨⟨i, not_le.mp hik⟩, Fin.ext rfl⟩
    rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, Matrix.mulVec_single_one,
      Matrix.col_apply]
    exact hT.aeval_apply_eq_zero_of_natDegree_add_lt (by simp only [Fin.val_castLE]; omega)

/-- Zero-extension preserves the Euclidean norm, so the norms of low-degree Krylov
vectors for a tridiagonal matrix and its leading block are equal. -/
theorem IsTridiagonal.norm_toLp_aeval_mulVec_single_submatrix_castLE
    {𝕜 : Type*} [RCLike 𝕜] {S' : Type*} [CommSemiring S'] [Algebra S' 𝕜]
    {k n : ℕ} (hkn : k ≤ n) {T : Matrix (Fin n) (Fin n) 𝕜} (hT : IsTridiagonal T)
    {q : S'[X]} (j : Fin k) (h : q.natDegree + (j : ℕ) < k) :
    ‖WithLp.toLp 2 (aeval T q *ᵥ Pi.single (Fin.castLE hkn j) 1)‖ =
      ‖WithLp.toLp 2 (aeval (T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) q *ᵥ
        Pi.single j 1)‖ := by
  rw [hT.aeval_mulVec_single_submatrix_castLE hkn j h]
  exact EuclideanSpace.norm_toLp_extend_zero (Fin.castLE_injective hkn) _

/-- The `e₀` specialization of low-degree Krylov-vector norm transfer, with both index
types written as successors so that no separate nonzero instance is needed. -/
theorem IsTridiagonal.norm_toLp_aeval_mulVec_single_zero_submatrix_castLE
    {𝕜 : Type*} [RCLike 𝕜] {S' : Type*} [CommSemiring S'] [Algebra S' 𝕜]
    {k n : ℕ} (hkn : k + 1 ≤ n + 1) {T : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (hT : IsTridiagonal T) {q : S'[X]} (hq : q.natDegree < k + 1) :
    ‖WithLp.toLp 2 (aeval T q *ᵥ Pi.single 0 1)‖ =
      ‖WithLp.toLp 2 (aeval (T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) q *ᵥ
        Pi.single 0 1)‖ := by
  simpa only [Fin.castLE_zero hkn] using
    hT.norm_toLp_aeval_mulVec_single_submatrix_castLE hkn (0 : Fin (k + 1)) (by simpa using hq)

/-- Norm transfer in the defect-operator form `(T p(T) + q(T))eⱼ`: only the leading
block matters when `deg p + 1 + j` and `deg q + j` are below the block size. -/
theorem IsTridiagonal.norm_toLp_mul_aeval_add_aeval_mulVec_single_submatrix_castLE
    {𝕜 : Type*} [RCLike 𝕜] {S' : Type*} [CommSemiring S'] [Algebra S' 𝕜]
    {k n : ℕ} (hkn : k ≤ n) {T : Matrix (Fin n) (Fin n) 𝕜} (hT : IsTridiagonal T)
    {p q : S'[X]} (j : Fin k) (hp : p.natDegree + 1 + (j : ℕ) < k)
    (hq : q.natDegree + (j : ℕ) < k) :
    ‖WithLp.toLp 2 ((T * aeval T p + aeval T q) *ᵥ
        Pi.single (Fin.castLE hkn j) 1)‖ =
      ‖WithLp.toLp 2 (((T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) *
        aeval (T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) p +
        aeval (T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) q) *ᵥ Pi.single j 1)‖ := by
  have hXp : (X * p).natDegree ≤ p.natDegree + 1 := by
    calc
      (X * p).natDegree ≤ (X : S'[X]).natDegree + p.natDegree := natDegree_mul_le
      _ ≤ 1 + p.natDegree := Nat.add_le_add_right natDegree_X_le _
      _ = p.natDegree + 1 := by omega
  have hsum : (X * p + q).natDegree + (j : ℕ) < k := by
    calc
      (X * p + q).natDegree + (j : ℕ) ≤
          max (X * p).natDegree q.natDegree + (j : ℕ) :=
        Nat.add_le_add_right (natDegree_add_le _ _) _
      _ < k := by omega
  simpa only [map_add, map_mul, aeval_X] using
    hT.norm_toLp_aeval_mulVec_single_submatrix_castLE hkn (q := X * p + q) j hsum

/-- The `e₀` specialization of defect-operator norm transfer. -/
theorem IsTridiagonal.norm_toLp_mul_aeval_add_aeval_mulVec_single_zero_submatrix_castLE
    {𝕜 : Type*} [RCLike 𝕜] {S' : Type*} [CommSemiring S'] [Algebra S' 𝕜]
    {k n : ℕ} (hkn : k + 1 ≤ n + 1) {T : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (hT : IsTridiagonal T) {p q : S'[X]} (hp : p.natDegree + 1 < k + 1)
    (hq : q.natDegree < k + 1) :
    ‖WithLp.toLp 2 ((T * aeval T p + aeval T q) *ᵥ Pi.single 0 1)‖ =
      ‖WithLp.toLp 2 (((T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) *
        aeval (T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) p +
        aeval (T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) q) *ᵥ Pi.single 0 1)‖ := by
  simpa only [Fin.castLE_zero hkn] using
    hT.norm_toLp_mul_aeval_add_aeval_mulVec_single_submatrix_castLE hkn
      (0 : Fin (k + 1)) (by simpa using hp) (by simpa using hq)

section Lanczos

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

/-- The tridiagonal matrix produced by the Lanczos recurrence is tridiagonal by
construction, even without a Hermitian assumption on the input matrix. -/
theorem isTridiagonal_lanczosTridiagonal (A : Matrix n n 𝕜) (b : n → 𝕜) (q : ℕ) :
    IsTridiagonal (lanczosTridiagonal A b q) := by
  intro i j hij
  have hne : i ≠ j := by rintro rfl; omega
  have h₁ : ¬(i : ℕ) = (j : ℕ) + 1 := by omega
  have h₂ : ¬(j : ℕ) = (i : ℕ) + 1 := by omega
  simp [lanczosTridiagonal, Matrix.of_apply, hne, h₁, h₂]

/-- A shorter Lanczos tridiagonal is the leading square submatrix of a longer one. -/
theorem lanczosTridiagonal_submatrix_castLE (A : Matrix n n 𝕜) (b : n → 𝕜)
    {k q : ℕ} (hkq : k ≤ q) :
    (lanczosTridiagonal A b q).submatrix (Fin.castLE hkq) (Fin.castLE hkq) =
      lanczosTridiagonal A b k := by
  ext i j
  simp only [lanczosTridiagonal, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_castLE,
    Fin.castLE_inj]

/-- DGK's last-coordinate annihilator for the Lanczos tridiagonal. -/
theorem lanczosTridiagonal_aeval_last_mulVec_single_zero_eq_zero
    {S : Type*} [CommSemiring S] [Algebra S 𝕜] (A : Matrix n n 𝕜) (b : n → 𝕜)
    (k : ℕ) {q : S[X]} (hq : q.natDegree < k) :
    (aeval (lanczosTridiagonal A b (k + 1)) q *ᵥ Pi.single 0 1) (Fin.last k) = 0 :=
  (isTridiagonal_lanczosTridiagonal A b (k + 1)).aeval_last_mulVec_single_zero_eq_zero hq

/-- Low-degree Krylov vectors computed with two Lanczos tridiagonals have the same
Euclidean norm, provided the smaller one is a leading block at a degree below its size. -/
theorem norm_toLp_aeval_lanczosTridiagonal_mulVec_single_submatrix_castLE
    {S : Type*} [CommSemiring S] [Algebra S 𝕜] (A : Matrix n n 𝕜) (b : n → 𝕜)
    {k q : ℕ} (hkq : k ≤ q) {p : S[X]} (j : Fin k) (hp : p.natDegree + (j : ℕ) < k) :
    ‖WithLp.toLp 2 (aeval (lanczosTridiagonal A b q) p *ᵥ
        Pi.single (Fin.castLE hkq j) 1)‖ =
      ‖WithLp.toLp 2 (aeval (lanczosTridiagonal A b k) p *ᵥ Pi.single j 1)‖ := by
  simpa only [lanczosTridiagonal_submatrix_castLE A b hkq] using
    (isTridiagonal_lanczosTridiagonal A b q).norm_toLp_aeval_mulVec_single_submatrix_castLE
      hkq j hp

end Lanczos

end NLAlib
