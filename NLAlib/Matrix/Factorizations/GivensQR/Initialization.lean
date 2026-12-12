/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.StoredMatrix
public import NLAlib.Ops.Blas.Matrix

/-!
# Initialization of the stored full basis

The diagonal and off-diagonal component words written by the packed identity initializer
represent the complex identity matrix.

## Main results

* `NLAlib.holdsMatrix_one_of_holdsVec`
  identifies the packed initial basis with the identity matrix.
-/
@[expose] public section
namespace NLAlib
open Ops
open scoped Matrix

/-- **The stored identity**: words that are $1$ at the real parts of the diagonal entries and $0$
elsewhere (the output of `NLAlib.Ops.PairMatrix.identity` with exact literals) hold the identity
matrix. -/
theorem holdsMatrix_one_of_holdsVec {N : ℕ} {s : Store ℝ} {b : ℕ × ℕ}
    (h : s.HoldsVec b.1 b.2 (2 * (N * N))
      (fun q => if ∃ j < N, q = 2 * (j * N + j) then (1 : ℝ) else 0)) :
    HoldsMatrix b (1 : Matrix (Fin N) (Fin N) ℂ) s := by
  have key : ∀ (i j : Fin N), (∃ j' < N, j * N + i = j' * N + j') ↔ i = j := by
    intro i j
    constructor
    · rintro ⟨j', hj', e⟩
      have h1 := congrArg (· / N) e
      have h2 := congrArg (· % N) e
      simp only [Nat.add_comm (j.val * N), Nat.add_comm (j' * N), Nat.add_mul_div_right _ _
        (Nat.pos_of_ne_zero (by omega : N ≠ 0)), Nat.div_eq_of_lt i.isLt,
        Nat.div_eq_of_lt hj', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt,
        Nat.mod_eq_of_lt hj'] at h1 h2
      exact Fin.ext (by omega)
    · rintro rfl
      exact ⟨i, i.isLt, rfl⟩
  have hlt : ∀ (i j : Fin N), 2 * (j * N + i) + 1 < 2 * (N * N) := fun i j => by
    have := Idx.add_lt_mul j.isLt i.isLt; omega
  refine HoldsMatrix.of_get (fun i j => ?_) (fun i j => ?_)
  · rw [h _ (by have := hlt i j; omega)]
    by_cases hij : i = j
    · subst hij; dsimp only; rw [if_pos ⟨i, i.isLt, rfl⟩]; simp
    · have hne : ¬ ∃ j' < N, 2 * (j * N + i) = 2 * (j' * N + j') := fun ⟨j', hj', e⟩ =>
        hij ((key i j).mp ⟨j', hj', by omega⟩)
      dsimp only; rw [if_neg hne]; simp [Matrix.one_apply_ne hij]
  · rw [Nat.add_assoc, h _ (hlt i j)]
    have hne : ¬ ∃ j' < N, 2 * (j * N + i) + 1 = 2 * (j' * N + j') := fun ⟨j', _, e⟩ => by omega
    by_cases hij : i = j
    · subst hij; simp [hne]
    · simp [hne, Matrix.one_apply_ne hij]

end NLAlib
