/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import NLAlib.Krylov.Basic.Grade
public import NLAlib.Krylov.Basic.KrylovVandermonde

/-!
# Grade bounds and full-grade positive definite systems

For every order `n` a positive definite matrix and a right-hand side whose Krylov grade is exactly
`n`: the diagonal matrix with entries `1, 2, …, n` and the all-ones right-hand side. Its Krylov
matrix is Mathlib's Vandermonde matrix at the distinct nodes `i + 1`, so it is invertible, the
Krylov vectors are independent up to the dimension, and the grade equals the order.

A horizon $q$ is at most the grade exactly when the first $q$ Krylov vectors span a
$q$-dimensional space. The diagonal example witnesses admission for the fixed-horizon CG
and PCG certificates, with the identity preconditioner for PCG. The construction includes
$n=0$, where the grade and the only admissible horizon are both zero.

## Main definitions

* `NLAlib.fullGradeMatrix`: the diagonal matrix with entries `1, 2, …, n`.
* `NLAlib.fullGradeRhs`: the all-ones right-hand side.

## Main results

* `NLAlib.krylovGrade_eq_zero_iff`, `NLAlib.one_le_krylovGrade` and
  `NLAlib.le_krylovGrade_iff_finrank_eq` characterize zero grade and give lower bounds.
* `NLAlib.fullGradeMatrix_posDef`: the matrix is positive definite.
* `NLAlib.krylovMatrix_fullGradeMatrix_eq_vandermonde`: its Krylov matrix is the Vandermonde
  matrix of the nodes `i + 1`.
* `NLAlib.isUnit_det_krylovMatrix_fullGradeMatrix`: that Krylov matrix is invertible.
* `NLAlib.krylovGrade_fullGradeMatrix`: the grade is the order, `ν = n`.
* `NLAlib.exists_posDef_krylovGrade_eq`, `NLAlib.exists_posDef_le_krylovGrade`: the existence
  forms used by the certificates.
-/

@[expose] public section

namespace NLAlib

open scoped Matrix

section Bounds

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
  {A : Matrix n n 𝕜} {b : n → 𝕜}

/-- The Krylov grade is zero exactly when the starting vector is zero. -/
theorem krylovGrade_eq_zero_iff : krylovGrade A b = 0 ↔ b = 0 := by
  rw [← Nat.le_zero, krylovGrade_le_iff, pow_zero, Matrix.one_mulVec, krylovSpace_zero,
    Submodule.mem_bot]

/-- A nonzero starting vector gives at least one independent Krylov vector. -/
theorem one_le_krylovGrade (hb : b ≠ 0) : 1 ≤ krylovGrade A b :=
  Nat.one_le_iff_ne_zero.mpr (krylovGrade_eq_zero_iff.not.mpr hb)

/-- The grade is at least $q$ exactly when $\dim\mathcal{K}_q(\mathbf{A},\mathbf{b})=q$. -/
theorem le_krylovGrade_iff_finrank_eq {q : ℕ} :
    q ≤ krylovGrade A b ↔ Module.finrank 𝕜 (krylovSpace A b q) = q := by
  rw [finrank_krylovSpace, min_eq_left_iff]

end Bounds

/-- The diagonal matrix of order `n` with entries `1, 2, …, n`: a positive definite matrix whose
Krylov nodes for the all-ones right-hand side are pairwise distinct. -/
noncomputable def fullGradeMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => (i : ℝ) + 1

/-- The all-ones right-hand side, whose Krylov nodes are the diagonal entries themselves. -/
abbrev fullGradeRhs (n : ℕ) : Fin n → ℝ := 1

/-- The nodes `i + 1` of the full-grade system are distinct. -/
theorem fullGradeMatrix_diagonal_injective (n : ℕ) :
    Function.Injective fun i : Fin n => (i : ℝ) + 1 := by
  intro i j hij
  have hval : (i : ℝ) = (j : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective (R := ℝ) hval)

/-- The full-grade matrix is positive definite: its diagonal entries are `1, 2, …, n`. -/
theorem fullGradeMatrix_posDef (n : ℕ) : (fullGradeMatrix n).PosDef :=
  Matrix.PosDef.diagonal fun i => by
    have h : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith

/-- The full-grade diagonal entry at `i`. -/
theorem fullGradeMatrix_apply (n : ℕ) (i j : Fin n) :
    fullGradeMatrix n i j = if i = j then (i : ℝ) + 1 else 0 :=
  Matrix.diagonal_apply _ _ _

/-- The Krylov matrix of the full-grade system is the Vandermonde matrix of the distinct nodes
`i + 1`: the column `j` is `(A ^ j b)_i = (i + 1) ^ j`. -/
theorem krylovMatrix_fullGradeMatrix_eq_vandermonde (n : ℕ) :
    krylovMatrix (fullGradeMatrix n) (fullGradeRhs n) n =
      Matrix.vandermonde fun i : Fin n => (i : ℝ) + 1 := by
  rw [fullGradeMatrix, krylovMatrix_diagonal]
  have hone : Matrix.diagonal (fullGradeRhs n) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [fullGradeRhs, Matrix.diagonal, Matrix.one_apply]
  rw [hone, Matrix.one_mul]

/-- The Krylov matrix of the full-grade system is invertible: its determinant is the Vandermonde
determinant of the distinct nodes `i + 1`. -/
theorem isUnit_det_krylovMatrix_fullGradeMatrix (n : ℕ) :
    IsUnit (krylovMatrix (fullGradeMatrix n) (fullGradeRhs n) n).det := by
  have hinj := isUnit_det_mul_krylovMatrix (H := fullGradeMatrix n)
    (Y := (1 : Matrix (Fin n) (Fin n) ℝ)) (d := fun i : Fin n => (i : ℝ) + 1)
    (x := fullGradeRhs n) (t := n) (by simp [fullGradeMatrix])
    (fullGradeMatrix_diagonal_injective n)
    (by simp [fullGradeRhs])
  simpa using hinj

/-- The grade of the full-grade system is the order. `ν = n`, so the Krylov vectors
`b, A b, …, A ^{n-1} b` span `ℝ ^ n`. For the notion of grade see [Saad2003, §6.2]. -/
theorem krylovGrade_fullGradeMatrix (n : ℕ) :
    krylovGrade (fullGradeMatrix n) (fullGradeRhs n) = n := by
  refine le_antisymm (by simpa using krylovGrade_le_card (fullGradeMatrix n) (fullGradeRhs n)) ?_
  have hinj : Function.Injective
      (krylovMatrix (fullGradeMatrix n) (fullGradeRhs n) n).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_krylovMatrix_fullGradeMatrix n))
  simpa using (krylovMatrix_mulVec_injective_iff.mp hinj)

/-- Every horizon at most the order is at most the grade of the full-grade system. -/
theorem le_krylovGrade_fullGradeMatrix {n k : ℕ} (hk : k ≤ n) :
    k ≤ krylovGrade (fullGradeMatrix n) (fullGradeRhs n) := by
  rw [krylovGrade_fullGradeMatrix]
  exact hk

/-- A positive definite matrix of order `n` with grade exactly `n`: the full-grade system. -/
theorem exists_posDef_krylovGrade_eq (n : ℕ) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ), A.PosDef ∧ krylovGrade A b = n :=
  ⟨fullGradeMatrix n, fullGradeRhs n, fullGradeMatrix_posDef n, krylovGrade_fullGradeMatrix n⟩

/-- A positive definite system of order $n$ with grade at least $k$, for every $k \le n$: the form
the fixed-horizon CG admission needs. -/
theorem exists_posDef_le_krylovGrade {n k : ℕ} (hk : k ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ), A.PosDef ∧ k ≤ krylovGrade A b :=
  ⟨fullGradeMatrix n, fullGradeRhs n, fullGradeMatrix_posDef n,
    le_krylovGrade_fullGradeMatrix hk⟩

namespace Krylov.CG

/-- Shared size domain for fixed-horizon CG and PCG. -/
def fullGradeDomain (d : Fin 2 → ℕ) : Prop := d 1 ≤ d 0

/-- The empty system witnesses inhabitance. -/
theorem fullGradeDomain_admitted : ∃ d : Fin 2 → ℕ, fullGradeDomain d :=
  ⟨![0, 0], by simp [fullGradeDomain]⟩

/-- The horizon condition is sharp. A system of the requested order and grade exists
exactly when the horizon does not exceed the order. -/
theorem fullGradeDomain_iff_exists_posDef (d : Fin 2 → ℕ) :
    fullGradeDomain d ↔ ∃ (A : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) (b : Fin (d 0) → ℝ),
      A.PosDef ∧ d 1 ≤ krylovGrade A b := by
  constructor
  · exact fun hd => ⟨_, _, fullGradeMatrix_posDef (d 0), le_krylovGrade_fullGradeMatrix hd⟩
  · rintro ⟨A, b, _, h⟩
    exact h.trans (by simpa using krylovGrade_le_card A b)

end Krylov.CG

end NLAlib
