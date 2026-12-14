/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import NLAlib.Matrix.Perturbation.Sylvester
public import NLAlib.Matrix.Spectral.EigenvalueTransform

/-!
# The Hermitian Sylvester equation and its inverse bound

Let $\mathbf{A}$ and $\mathbf{B}$ be Hermitian, possibly of different sizes. If no eigenvalue
of $\mathbf{A}$ equals an eigenvalue of $\mathbf{B}$, every rectangular right-hand side
$\mathbf{C}$ determines a unique solution of
$\mathbf{A}\mathbf{X}-\mathbf{X}\mathbf{B}=\mathbf{C}$. Eigenvalues may repeat within
either matrix. A positive lower bound on all cross differences also controls the error of
any candidate solution in terms of its residual.

## Main results

* `Matrix.IsHermitian.existsUnique_mul_sub_mul_eq_of_eigenvalue_ne` gives solvability.
* `Matrix.IsHermitian.frobNorm_le_frobNorm_div_of_mul_sub_mul_eq` gives the inverse estimate.
* `Matrix.IsHermitian.frobNorm_sub_le_frobNorm_div_of_mul_sub_mul_eq` bounds the error.
* `NLAlib.exists_frobNorm_eq_frobNorm_mul_sub_mul_div` exhibits equality in dimension one.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n]
  {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}

/-- For Hermitian coefficient matrices with disjoint eigenvalue sets, every right-hand side
has a unique rectangular solution. The homogeneous equation has trivial kernel, and the
operator acts on a finite-dimensional space. -/
theorem _root_.Matrix.IsHermitian.existsUnique_mul_sub_mul_eq_of_eigenvalue_ne
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsep : ∀ i, i < Fintype.card m → ∀ j, j < Fintype.card n →
      eigenvalue A i ≠ eigenvalue B j)
    (C : Matrix m n 𝕜) : ∃! X : Matrix m n 𝕜, A * X - X * B = C := by
  let T : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜 :=
    { toFun X := A * X - X * B
      map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
      map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply] }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    exact hA.eq_zero_of_mul_eq_mul_of_eigenvalue_ne hB hsep (sub_eq_zero.mp hX)
  obtain ⟨X, hX⟩ := LinearMap.injective_iff_surjective.mp hinj C
  exact ⟨X, hX, fun Y hY => hinj (hY.trans hX.symm)⟩

/-- For Hermitian $\mathbf{A},\mathbf{B}$ with every cross difference of eigenvalues at
least $\delta>0$ in absolute value, each solution of
$\mathbf{A}\mathbf{X}-\mathbf{X}\mathbf{B}=\mathbf{C}$ satisfies
$\|\mathbf{X}\|_{\mathsf{F}}\le\|\mathbf{C}\|_{\mathsf{F}}/\delta$.
This is the inverse form of `Matrix.IsHermitian.mul_frobNorm_le_frobNorm_mul_sub_mul`. -/
theorem _root_.Matrix.IsHermitian.frobNorm_le_frobNorm_div_of_mul_sub_mul_eq
    (hA : A.IsHermitian) (hB : B.IsHermitian) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i, i < Fintype.card m → ∀ j, j < Fintype.card n →
      δ ≤ |eigenvalue A i - eigenvalue B j|)
    {X C : Matrix m n 𝕜} (hX : A * X - X * B = C) :
    frobNorm X ≤ frobNorm C / δ := by
  rw [le_div_iff₀ hδ, mul_comm, ← hX]
  exact hA.mul_frobNorm_le_frobNorm_mul_sub_mul hB hsep X

/-- If the Hermitian coefficients have cross differences of eigenvalues of magnitude at
least $\delta>0$, the error of any candidate $\mathbf{Y}$ relative to the solution
$\mathbf{X}$ is bounded in Frobenius norm by
$\|\mathbf{A}\mathbf{Y}-\mathbf{Y}\mathbf{B}-\mathbf{C}\|_{\mathsf{F}}/\delta$. -/
theorem _root_.Matrix.IsHermitian.frobNorm_sub_le_frobNorm_div_of_mul_sub_mul_eq
    (hA : A.IsHermitian) (hB : B.IsHermitian) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i, i < Fintype.card m → ∀ j, j < Fintype.card n →
      δ ≤ |eigenvalue A i - eigenvalue B j|)
    {X C : Matrix m n 𝕜} (hX : A * X - X * B = C) (Y : Matrix m n 𝕜) :
    frobNorm (Y - X) ≤ frobNorm (A * Y - Y * B - C) / δ := by
  apply hA.frobNorm_le_frobNorm_div_of_mul_sub_mul_eq hB hδ hsep
  rw [← hX, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Hermitian coefficients separated across spectra by $\delta>0$ give a unique solution
for every right-hand side, with Frobenius norm at most $\|\mathbf{C}\|_{\mathsf{F}}/\delta$. -/
theorem _root_.Matrix.IsHermitian.existsUnique_mul_sub_mul_eq_and_frobNorm_le
    (hA : A.IsHermitian) (hB : B.IsHermitian) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i, i < Fintype.card m → ∀ j, j < Fintype.card n →
      δ ≤ |eigenvalue A i - eigenvalue B j|)
    (C : Matrix m n 𝕜) :
    ∃! X : Matrix m n 𝕜, A * X - X * B = C ∧ frobNorm X ≤ frobNorm C / δ := by
  have hne : ∀ i, i < Fintype.card m → ∀ j, j < Fintype.card n →
      eigenvalue A i ≠ eigenvalue B j :=
    fun i hi j hj => sub_ne_zero.mp (abs_pos.mp (hδ.trans_le (hsep i hi j hj)))
  obtain ⟨X, hX, hu⟩ := hA.existsUnique_mul_sub_mul_eq_of_eigenvalue_ne hB hne C
  exact ⟨X, ⟨hX, hA.frobNorm_le_frobNorm_div_of_mul_sub_mul_eq hB hδ hsep hX⟩,
    fun Y hY => hu Y hY.1⟩

/-- For every $\delta>0$ the coefficient $1/\delta$ is attained with a nonzero solution.
Take $\mathbf{A}=\delta\mathbf{I}$, $\mathbf{B}=\mathbf{0}$ and $\mathbf{X}=\mathbf{I}$
in dimension one. -/
theorem exists_frobNorm_eq_frobNorm_mul_sub_mul_div (𝕜 : Type*) [RCLike 𝕜] {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ A B X : Matrix (Fin 1) (Fin 1) 𝕜, A.IsHermitian ∧ B.IsHermitian ∧
      |eigenvalue A 0 - eigenvalue B 0| = δ ∧ X ≠ 0 ∧
      frobNorm X = frobNorm (A * X - X * B) / δ := by
  refine ⟨Matrix.diagonal (fun _ => (δ : 𝕜)), 0, 1,
    Matrix.isHermitian_diagonal_iff.mpr (fun _ => RCLike.conj_ofReal _),
    Matrix.isHermitian_zero, ?_, one_ne_zero, ?_⟩
  · have h := eigenvalue_diagonal (𝕜 := 𝕜) (d := fun _ : Fin 1 => δ)
      (fun _ _ _ => le_rfl) 0
    rw [eigenvalue_zero, sub_zero, show eigenvalue _ 0 = δ from h, abs_of_pos hδ]
  · rw [Matrix.mul_one, Matrix.mul_zero, sub_zero, ← Matrix.smul_one_eq_diagonal,
      frobNorm_smul, RCLike.norm_ofReal, abs_of_pos hδ, mul_div_cancel_left₀ _ hδ.ne']

end NLAlib
