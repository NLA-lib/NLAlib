/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.Schur
public import NLAlib.Matrix.Spectral.SylvesterEquation

/-!
# Triangular Sylvester equations and back substitution

The Sylvester equation $\mathbf{T}\mathbf{X}-\mathbf{X}\mathbf{S}=\mathbf{C}$ with upper
triangular $\mathbf{T}$ and $\mathbf{S}$ is solved exactly by back substitution over the entries:
the entry $\mathbf{X}_{i,j}$ is determined by the entries in the same column with a larger row
index and in the same row with a smaller column index, and dividing by the pivot
$\mathbf{T}_{i,i}-\mathbf{S}_{j,j}$. This file gives that pivot identity for every solution, the
**separation** hypothesis that all pivots are nonzero, and the resulting unique solvability
through the Sylvester interface `NLAlib.existsUnique_mul_sub_mul_eq_of_isCoprime_charpoly`: the
characteristic polynomial of an upper triangular matrix is the product of
$X-\mathbf{T}_{i,i}$, so separation makes the polynomials coprime. Schur's theorem
(`NLAlib.exists_hasOrthonormalCols_isUpperTriangular`) supplies the triangular forms the back
substitution acts on.

## Main results

* `NLAlib.sub_mul_apply_eq_of_mul_sub_mul_eq`: the back-substitution pivot identity.
* `NLAlib.IsSeparated`: nonzero pivots.
* `NLAlib.IsSeparated.isCoprime_charpoly`, `NLAlib.IsSeparated.existsUnique_mul_sub_mul_eq`:
  unique solvability of the triangular equation.
-/

@[expose] public section

open scoped Matrix
open Polynomial

namespace NLAlib

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-! ### The pivot identity -/

set_option backward.isDefEq.respectTransparency false in
/-- **Back-substitution pivot identity.** For any square factors and a rectangular solution of
$\mathbf{T}\mathbf{X}-\mathbf{X}\mathbf{S}=\mathbf{C}$,
$$(\mathbf{T}_{i,i}-\mathbf{S}_{j,j})\mathbf{X}_{i,j}
=\mathbf{C}_{i,j}-(\mathbf{T}'\mathbf{X})_{i,j}+(\mathbf{X}\mathbf{S}')_{i,j},$$
where $\mathbf{T}'$ and $\mathbf{S}'$ are $\mathbf{T}$ and $\mathbf{S}$ with their diagonals
removed. When both factors are upper triangular, the right-hand side only involves entries of
$\mathbf{X}$ in the same column with a larger row index and in the same row with a smaller
column index. This gives a back substitution once the pivots are nonzero.
This is the entry recursion of [GolubVanLoan2013, Algorithm 7.6.2] in matrix form.
Result: sylvester-equation -/
theorem sub_mul_apply_eq_of_mul_sub_mul_eq {T : Matrix m m K} {S : Matrix n n K}
    {X C : Matrix m n K} (hX : T * X - X * S = C) (i : m) (j : n) :
    (T i i - S j j) * X i j =
      C i j - ((T - Matrix.diagonal fun k => T k k) * X) i j +
        (X * (S - Matrix.diagonal fun k => S k k)) i j := by
  have hC : C i j = (T * X) i j - (X * S) i j := by
    rw [← hX, Matrix.sub_apply]
  set T' : Matrix m m K := T - Matrix.diagonal (fun k => T k k) with hT'def
  set S' : Matrix n n K := S - Matrix.diagonal (fun k => S k k) with hS'def
  have hTsplit : T = Matrix.diagonal (fun k => T k k) + T' := by
    rw [hT'def]
    abel
  have hSsplit : S = Matrix.diagonal (fun k => S k k) + S' := by
    rw [hS'def]
    abel
  have h1 : (T * X) i j = T i i * X i j + (T' * X) i j := by
    conv_lhs => rw [hTsplit]
    rw [Matrix.add_mul, Matrix.add_apply, Matrix.diagonal_mul]
  have h2 : (X * S) i j = X i j * S j j + (X * S') i j := by
    conv_lhs => rw [hSsplit]
    rw [Matrix.mul_add, Matrix.add_apply, Matrix.mul_diagonal]
  rw [hC, h1, h2]
  ring

/-! ### Separation -/

variable [LinearOrder m] [LinearOrder n]

/-- **Separation of two triangular matrices.** The diagonal entries of $\mathbf{T}$ and
$\mathbf{S}$ differ pairwise, $\mathbf{T}_{i,i}\ne\mathbf{S}_{j,j}$ for all $i,j$; these
differences are the pivots that the back substitution divides by. -/
def IsSeparated (T : Matrix m m K) (S : Matrix n n K) : Prop := ∀ i j, T i i ≠ S j j

/-- **Separation gives coprime characteristic polynomials** for upper triangular matrices
over an algebraically closed field. Their
characteristic polynomials are the products of $X-\mathbf{T}_{i,i}$ and $X-\mathbf{S}_{j,j}$, and
separation says that no factor is shared.
No printed source.
Result: sylvester-equation -/
theorem IsSeparated.isCoprime_charpoly [IsAlgClosed K]
    {T : Matrix m m K} {S : Matrix n n K}
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular) (h : IsSeparated T S) :
    IsCoprime T.charpoly S.charpoly := by
  rw [isCoprime_charpoly_iff_disjoint_spectrum]
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  rw [Matrix.IsUpperTriangular.isEigenvalueListing_diag hT |>.spectrum_eq_range] at hz
  rw [Matrix.IsUpperTriangular.isEigenvalueListing_diag hS |>.spectrum_eq_range] at hz'
  obtain ⟨i, hi⟩ := hz
  obtain ⟨j, hj⟩ := hz'
  exact h i j (hi.trans hj.symm)

omit [DecidableEq m] [DecidableEq n] in
/-- **The separated triangular Sylvester equation is uniquely solvable.** For upper triangular
$\mathbf{T}$ and $\mathbf{S}$ over an algebraically closed field with nonzero pivots, every
right-hand side $\mathbf{C}$ has exactly
one solution of $\mathbf{T}\mathbf{X}-\mathbf{X}\mathbf{S}=\mathbf{C}$.
[GolubVanLoan2013, Algorithm 7.6.2] is the corresponding algorithm.
Result: sylvester-equation -/
theorem IsSeparated.existsUnique_mul_sub_mul_eq [IsAlgClosed K]
    {T : Matrix m m K} {S : Matrix n n K}
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular) (h : IsSeparated T S)
    (C : Matrix m n K) : ∃! X : Matrix m n K, T * X - X * S = C := by
  classical
  exact existsUnique_mul_sub_mul_eq_of_isCoprime_charpoly T S (h.isCoprime_charpoly hT hS) C

end NLAlib
