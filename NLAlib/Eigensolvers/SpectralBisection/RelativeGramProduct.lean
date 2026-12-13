/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.StoredProducts

/-!
# Hermiticity of a stored Gram product

Under componentwise relative rounding, independently accumulated triangles of a Gram
product can differ. This example motivates the Hermitian completion in the Shah analysis.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.exists_not_isHermitian_matMulWord_conjTranspose`
  exhibits a relative-arithmetic product that loses Hermitian symmetry.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.RelativeAutomatic

open Ops
open scoped Matrix

/-- At every positive unit roundoff a machine satisfying the library's relative scalar model
can produce unequal off-diagonal entries in the product of a real column and its adjoint. -/
theorem exists_not_isHermitian_matMulWord_conjTranspose {u : ℝ} (hu : 0 < u) :
    ∃ (M : Machine ℝ) (X : Matrix (Fin 2) (Fin 1) ℂ),
      StdModel u id M ∧ ¬ (matMulWord M X Xᴴ).IsHermitian := by
  classical
  let M : Machine ℝ := { exactMachine with
    mul := fun a b => if a = 1 ∧ b = 2 then 2 + 2 * u else a * b }
  let X : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ => if i = 0 then 1 else 2
  refine ⟨M, X, { stdModel_exact hu.le with mul := ?_ }, ?_⟩
  · intro a b
    change |(if a = 1 ∧ b = 2 then 2 + 2 * u else a * b) - a * b| ≤ u * |a * b|
    split
    · next h =>
        obtain ⟨rfl,rfl⟩ := h
        rw [one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (by linarith)]
        linarith
    · rw [sub_self, abs_zero]
      exact mul_nonneg hu.le (abs_nonneg _)
  · intro herm
    have eq := congrArg Complex.re (herm.apply (0 : Fin 2) 1)
    have idx : List.finRange 1 = [0] := rfl
    norm_num [matMulWord,idx, linearComplex,Pair.linearWords,M,X,exactMachine,
      Matrix.conjTranspose_apply] at eq
    linarith

end NLAlib.SpectralBisection.RelativeAutomatic
