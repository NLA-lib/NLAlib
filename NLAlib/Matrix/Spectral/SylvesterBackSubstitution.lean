/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.SylvesterTriangular

/-!
# Exact back substitution for the separated triangular Sylvester equation

For upper triangular $\mathbf{T}$ ($m\times m$) and $\mathbf{S}$ ($n\times n$) over a field
with all pivots
$\mathbf{T}_{i,i}-\mathbf{S}_{j,j}$ nonzero, the equation
$\mathbf{T}\mathbf{X}-\mathbf{X}\mathbf{S}=\mathbf{C}$ is solved entrywise by

$$\mathbf{X}_{i,j}=\frac{\mathbf{C}_{i,j}
-\sum_{k>i}\mathbf{T}_{i,k}\mathbf{X}_{k,j}
+\sum_{l<j}\mathbf{X}_{i,l}\mathbf{S}_{l,j}}{\mathbf{T}_{i,i}-\mathbf{S}_{j,j}}\,.$$

The entry $\mathbf{X}_{i,j}$ depends only on entries in the same column with a **larger** row index
and in the same row with a **smaller** column index. The traversal visits rows from the last to the
first and columns from the first to the last. `NLAlib.Sylvester.solveEntry` terminates on the
measure $(m-1-i)(n+1)+j$, and
`NLAlib.Sylvester.sub_mul_solveEntry` is the loop invariant: every entry, once computed,
satisfies the pivot equation. The residual theorem
`NLAlib.IsSeparated.mul_sub_mul_solve` closes the sums, so the computed matrix satisfies the
equation exactly.

## Main definitions

* `NLAlib.Sylvester.solve` gives the rectangular solution by back substitution.

## Main results

* `NLAlib.Sylvester.sub_mul_solveEntry`: the pivot identity (the loop invariant).
* `NLAlib.IsSeparated.mul_sub_mul_solve`: the computed residual is zero.
* `NLAlib.Sylvester.eq_solve_of_mul_sub_mul_eq`: the computed matrix is the unique solution.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

variable {K : Type*} [Field K]

namespace Sylvester

/-! ### The recursion -/

/-- The traversal measure of the cell $(i,j)$: rows are counted from the bottom, columns from the
left. -/
def cellMeasure {m n : ℕ} (i : Fin m) (j : Fin n) : ℕ :=
  (m - 1 - i.val) * (n + 1) + j.val

/-- Moving to a larger row index decreases the measure. -/
theorem cellMeasure_lt_of_row_lt {m n : ℕ} {i k : Fin m} {j : Fin n} (h : i < k) :
    cellMeasure k j < cellMeasure i j := by
  have hk : k.val ≤ m - 1 := Nat.le_sub_one_of_lt k.isLt
  have hi : i.val ≤ m - 1 := Nat.le_sub_one_of_lt i.isLt
  have hlt : m - 1 - k.val < m - 1 - i.val := by omega
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos n)) _

/-- Moving one column to the right increases the measure. -/
theorem cellMeasure_lt_of_col_lt {m n : ℕ} {i : Fin m} {j l : Fin n} (h : l < j) :
    cellMeasure i l < cellMeasure i j :=
  Nat.add_lt_add_left h _

set_option backward.isDefEq.respectTransparency false in
/-- **One entry of the back substitution.** The value at $(i,j)$ from the already computed entries
with a larger row index (same column) and a smaller column index (same row). -/
def solveEntry {m n : ℕ} (T : Matrix (Fin m) (Fin m) K)
    (S : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) : K :=
  (C i j - ∑ k ∈ (Finset.Ioi i).attach, T i k.1 * solveEntry T S C k.1 j
      + ∑ l ∈ (Finset.Iio j).attach, solveEntry T S C i l.1 * S l.1 j) / (T i i - S j j)
termination_by cellMeasure i j
decreasing_by
  all_goals
    first
      | exact cellMeasure_lt_of_col_lt (Finset.mem_Iio.mp l.property)
      | exact cellMeasure_lt_of_row_lt (Finset.mem_Ioi.mp k.property)

/-- **The back-substitution solve** of $\mathbf{T}\mathbf{X}-\mathbf{X}\mathbf{S}=\mathbf{C}$ as a
matrix. -/
def solve {m n : ℕ} (T : Matrix (Fin m) (Fin m) K) (S : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n) K :=
  fun i j => solveEntry T S C i j

set_option backward.isDefEq.respectTransparency false in
/-- **The loop invariant.** Once the traversal reaches the cell $(i,j)$, its entry satisfies the
pivot equation: the value written there balances the already computed entries of the same column
(below) and of the same row (to the left).
No printed source; this is the invariant of the back-substitution loop.
Result: sylvester-equation -/
theorem sub_mul_solveEntry {m n : ℕ} {T : Matrix (Fin m) (Fin m) K}
    {S : Matrix (Fin n) (Fin n) K} {C : Matrix (Fin m) (Fin n) K} {i : Fin m} {j : Fin n}
    (hsep : T i i - S j j ≠ 0) :
    (T i i - S j j) * solveEntry T S C i j =
      C i j - ∑ k ∈ Finset.Ioi i, T i k * solveEntry T S C k j
        + ∑ l ∈ Finset.Iio j, solveEntry T S C i l * S l j := by
  rw [solveEntry,
    Finset.sum_attach (f := fun k => T i k * solveEntry T S C k j),
    Finset.sum_attach (f := fun l => solveEntry T S C i l * S l j),
    mul_div_cancel₀ _ hsep]

set_option backward.isDefEq.respectTransparency false in
/-- The row sum of $\mathbf{T}\mathbf{X}$ splits at the diagonal: the entries with a smaller column
index vanish for upper triangular $\mathbf{T}$. -/
private theorem sum_mul_gt {m n : ℕ} {T : Matrix (Fin m) (Fin m) K}
    {X : Matrix (Fin m) (Fin n) K}
    (hT : T.IsUpperTriangular) (i : Fin m) (j : Fin n) :
    (∑ k : Fin m, T i k * X k j) =
      T i i * X i j + ∑ k ∈ Finset.Ioi i, T i k * X k j := by
  have hsub : (∑ k ∈ Finset.univ.erase i, T i k * X k j) =
      ∑ k ∈ Finset.Ioi i, T i k * X k j := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_Ioi] at hk
      exact Finset.mem_erase.mpr ⟨ne_of_gt hk, Finset.mem_univ k⟩
    · intro k hk hmem
      have hne : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [Finset.mem_Ioi, not_lt] at hmem
      rw [hT (lt_of_le_of_ne hmem hne), zero_mul]
  calc (∑ k : Fin m, T i k * X k j)
      = (∑ k ∈ Finset.univ.erase i, T i k * X k j) + T i i * X i j :=
        (Finset.sum_erase_add (s := Finset.univ)
          (f := fun k => T i k * X k j) (Finset.mem_univ i)).symm
    _ = T i i * X i j + ∑ k ∈ Finset.Ioi i, T i k * X k j := by rw [hsub, add_comm]

set_option backward.isDefEq.respectTransparency false in
/-- The column sum of $\mathbf{X}\mathbf{S}$ splits at the diagonal: the entries with a larger row
index vanish for upper triangular $\mathbf{S}$. -/
private theorem sum_mul_lt {m n : ℕ} {S : Matrix (Fin n) (Fin n) K}
    {X : Matrix (Fin m) (Fin n) K}
    (hS : S.IsUpperTriangular) (i : Fin m) (j : Fin n) :
    (∑ l : Fin n, X i l * S l j) =
      X i j * S j j + ∑ l ∈ Finset.Iio j, X i l * S l j := by
  have hsub : (∑ l ∈ Finset.univ.erase j, X i l * S l j) =
      ∑ l ∈ Finset.Iio j, X i l * S l j := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro l hl
      rw [Finset.mem_Iio] at hl
      exact Finset.mem_erase.mpr ⟨ne_of_lt hl, Finset.mem_univ l⟩
    · intro l hl hmem
      have hne : l ≠ j := (Finset.mem_erase.mp hl).1
      rw [Finset.mem_Iio, not_lt] at hmem
      rw [hS (lt_of_le_of_ne hmem (Ne.symm hne)), mul_zero]
  calc (∑ l : Fin n, X i l * S l j)
      = (∑ l ∈ Finset.univ.erase j, X i l * S l j) + X i j * S j j :=
        (Finset.sum_erase_add (s := Finset.univ)
          (f := fun l => X i l * S l j) (Finset.mem_univ j)).symm
    _ = X i j * S j j + ∑ l ∈ Finset.Iio j, X i l * S l j := by rw [hsub, add_comm]

end Sylvester

open Sylvester

set_option backward.isDefEq.respectTransparency false in
/-- **The computed residual is zero.** For upper triangular $\mathbf{T}$, $\mathbf{S}$ with nonzero
pivots, the matrix produced by the back substitution satisfies
$\mathbf{T}\mathbf{X}-\mathbf{X}\mathbf{S}=\mathbf{C}$ exactly: each entry balances the pivot
equation (`NLAlib.Sylvester.sub_mul_solveEntry`), and the row and column sums split at the diagonal.
[GolubVanLoan2013, Algorithm 7.6.2] is the corresponding algorithm.
Result: sylvester-equation -/
theorem IsSeparated.mul_sub_mul_solve {m n : ℕ} {T : Matrix (Fin m) (Fin m) K}
    {S : Matrix (Fin n) (Fin n) K} {C : Matrix (Fin m) (Fin n) K}
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular) (hsep : IsSeparated T S) :
    T * solve T S C - solve T S C * S = C := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sum_mul_gt hT i j,
    sum_mul_lt hS i j]
  simp only [solve]
  have hp := sub_mul_solveEntry (T := T) (S := S) (C := C) (i := i) (j := j)
    (sub_ne_zero.mpr (hsep i j))
  linear_combination hp

namespace Sylvester

set_option backward.isDefEq.respectTransparency false in
/-- The pivot identity for any solution. Every solution of the triangular equation satisfies
the back-substitution recursion at each entry: the pivot times the entry balances the forcing and
the entries of the same column below and the same row to the left. -/
theorem sub_mul_eq_of_mul_sub_mul_eq {m n : ℕ} {T : Matrix (Fin m) (Fin m) K}
    {S : Matrix (Fin n) (Fin n) K} {X C : Matrix (Fin m) (Fin n) K}
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular)
    (hX : T * X - X * S = C) (i : Fin m) (j : Fin n) :
    (T i i - S j j) * X i j =
      C i j - ∑ k ∈ Finset.Ioi i, T i k * X k j + ∑ l ∈ Finset.Iio j, X i l * S l j := by
  have h := congrFun (congrFun hX i) j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sum_mul_gt hT i j,
    sum_mul_lt hS i j] at h
  linear_combination h

set_option backward.isDefEq.respectTransparency false in
/-- **The homogeneous separated triangular equation has only the zero solution.** Induct on the
traversal measure: the pivot identity expresses each entry through entries of smaller measure, and
the pivot is nonzero.
No printed source.
Result: sylvester-equation -/
theorem eq_zero_of_mul_sub_mul_eq_zero {m n : ℕ} {T : Matrix (Fin m) (Fin m) K}
    {S : Matrix (Fin n) (Fin n) K} {X : Matrix (Fin m) (Fin n) K}
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular) (hsep : IsSeparated T S)
    (hX : T * X - X * S = 0) : X = 0 := by
  have key : ∀ N : ℕ, ∀ (i : Fin m) (j : Fin n), cellMeasure i j = N → X i j = 0 := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro i j hN
      have hp := sub_mul_eq_of_mul_sub_mul_eq hT hS hX i j
      have h1 : (∑ k ∈ Finset.Ioi i, T i k * X k j) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkk : i < k := Finset.mem_Ioi.mp hk
        have hm : cellMeasure k j < cellMeasure i j := cellMeasure_lt_of_row_lt (j := j) hkk
        rw [ih _ (by rw [← hN]; exact hm) k j rfl, mul_zero]
      have h2 : (∑ l ∈ Finset.Iio j, X i l * S l j) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hll : l < j := Finset.mem_Iio.mp hl
        have hm : cellMeasure i l < cellMeasure i j := cellMeasure_lt_of_col_lt (i := i) hll
        rw [ih _ (by rw [← hN]; exact hm) i l rfl, zero_mul]
      have h0 : (T i i - S j j) * X i j = 0 := by
        rw [hp, h1, h2]
        simp
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hsep i j))
  ext i j
  exact key (cellMeasure i j) i j rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The back substitution is the unique solution.** Every solution of the separated triangular
equation equals the matrix returned by `NLAlib.Sylvester.solve`.
No printed source.
Result: sylvester-equation -/
theorem eq_solve_of_mul_sub_mul_eq {m n : ℕ} {T : Matrix (Fin m) (Fin m) K}
    {S : Matrix (Fin n) (Fin n) K} {X C : Matrix (Fin m) (Fin n) K}
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular) (hsep : IsSeparated T S)
    (hX : T * X - X * S = C) : X = solve T S C := by
  have hzero : T * (X - solve T S C) - (X - solve T S C) * S = 0 := by
    have h1 : T * X = C + X * S := sub_eq_iff_eq_add.mp hX
    have h2 : T * solve T S C = C + solve T S C * S :=
      sub_eq_iff_eq_add.mp (IsSeparated.mul_sub_mul_solve hT hS hsep)
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    abel
  have := eq_zero_of_mul_sub_mul_eq_zero hT hS hsep hzero
  exact sub_eq_zero.mp this

end Sylvester

end NLAlib
