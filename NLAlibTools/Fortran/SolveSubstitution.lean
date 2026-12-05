/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SolveResidual
public import NLAlib.Matrix.FinitePrecision.CholeskyRoundingError
public import NLAlib.Matrix.Perturbation.ComponentwiseBackward

/-!
# Standard-model triangular substitution as a DTRSM backend contract

A backend that admits conventional multiply-subtract and divide traces on each right-hand
side satisfies the solve contract with $((1-u)^n)^{-1}-1$. Both increasing and decreasing
row orders are covered by the existing finite-precision substitution theorems.
A backend may also supply a different independently justified allowance.

## Main results

* `SubstitutionColumns.triangular_error` converts the executed column traces to a bound
  on every entry of the triangular residual.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

open Computation
open scoped Matrix

variable {n r : Nat}

/-- Zero extension for a represented column of rational values, decoded in the real model. -/
def decodeColumn (B : Rect n r) (j : Fin r) (i : Nat) : ℝ :=
  if h : i < n then (B ⟨i,h⟩ j : ℝ) else 0

/-- Each RHS follows a forward or reverse standard-model triangular substitution with
nonzero diagonal. The indicated triangular coefficients agree with the matrix for that
DTRSM flag, including the implicit ones. The definition only refers to individual
rounded operations and to physical column values at the start and end of this call. -/
def SubstitutionColumns (u : ℚ) (T : Rect n n) (B X : Rect n r) : Prop :=
  ∀ j : Fin r, ∃ t : ℕ → ℕ → ℝ, (∀ i < n, t i i ≠ 0) ∧
    ((lowerOf t n = T.map ((↑) : ℚ → ℝ) ∧
      IsSubstTrace (fun _ => RelErr (u : ℝ)) t (decodeColumn B j) n (decodeColumn X j)) ∨
    ((lowerOf t n).transpose = T.map ((↑) : ℚ → ℝ) ∧
      IsBackSubstTrace (u : ℝ) t (decodeColumn B j) n (decodeColumn X j)))

/-- The dimension-dependent rational coefficient of standard substitution. -/
def substitutionAllowance (n : Nat) (u : ℚ) : ℚ := ((1 - u) ^ n)⁻¹ - 1

private theorem column_error {u : ℚ} {T : Rect n n} {B X : Rect n r}
    (h : SubstitutionColumns u T B X) (hu : 0 ≤ u) (hu₁ : u < 1) (j : Fin r) :
    IsComponentwiseBackwardSolution (roundingFactor n u) 0 (T.map ((↑) : ℚ → ℝ))
      (fun i => (B i j : ℝ)) (fun i => (X i j : ℝ)) := by
  obtain ⟨t, hd, hj⟩ := h j
  have hreal : (0 : ℝ) ≤ u := by exact_mod_cast hu
  have hreal₁ : (u : ℝ) < 1 := by exact_mod_cast hu₁
  obtain ⟨D, hD, hsol⟩ :
      ∃ D, (∀ i k, |D i k| ≤ roundingFactor n u * |(T i k : ℝ)|) ∧
        (T.map ((↑) : ℚ → ℝ) + D) *ᵥ (fun i : Fin n => decodeColumn X j i) =
          fun i : Fin n => decodeColumn B j i := by
    rcases hj with ⟨hT, ht⟩ | ⟨hT, ht⟩
    · simpa only [hT, Matrix.map_apply] using ht.exists_lower_mulVec_eq hd hreal hreal₁
    · simpa only [hT, Matrix.map_apply] using ht.exists_upper_mulVec_eq hd hreal hreal₁
  refine ⟨D, fun i k => ?_, ?_⟩
  · simpa only [Real.norm_eq_abs, ite_self, add_zero, Matrix.map_apply] using hD i k
  · simpa only [decodeColumn, Fin.isLt, dif_pos, Fin.eta] using hsol

/-- For a backend with per-RHS substitution traces and unit roundoff in $[0,1)$, the
dimension-dependent allowance applies to the actual returned RHS columns. -/
theorem SubstitutionColumns.triangular_error {u : ℚ} {T : Rect n n} {B X : Rect n r}
    (h : SubstitutionColumns u T B X) (hu : 0 ≤ u) (hu₁ : u < 1) :
    TriangularError (substitutionAllowance n u) T B X := by
  intro i j
  have hh := (column_error h hu hu₁ j).norm_sub_mulVec_le i
  simp only [Real.norm_eq_abs, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    zero_mul, add_zero, roundingFactor] at hh
  change |B i j - ∑ k, T i k * X k j| ≤ _ * ∑ k, |T i k| * |X k j|
  unfold substitutionAllowance
  exact_mod_cast hh

end NLAlib.Fortran.Lu.Solve
