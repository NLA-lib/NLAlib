/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Blas.TrsmExecution
public import NLAlibTools.Fortran.BlasSubstitutionAccuracy

/-!
# Physical triangular solve under exact and standard arithmetic

The computational kernel acts on scalar words in two column-major views. The result describes
the entire returned memory and bounds the triangular residual of its updated right-hand sides.
The arithmetic hypotheses concern the multiply, subtract and optional divide of substitution.

## Main results

* `solveColumns_standard` bounds each residual entry separately.
* `solveColumns_exact` proves the triangular system on the same returned words.
-/

@[expose] public section

namespace NLAlib.Blas.Trsm

open Ops Fortran.Lu Fortran.Lu.Solve

variable {K : Type} {r : Nat} {w : Codec K ℚ} {k : Mode} {v : View} {μ : Mem K}
  {P : Rect v.order v.order} {B : Rect v.order r}

/-- The scalar solve replaces the active RHS with the computed solution. For each column,
the magnitude of its residual is at most the substitution allowance times the product
of the magnitudes of the selected triangle and the computed column. Non-unit diagonal
entries must be nonzero when a RHS is present. -/
theorem solveColumns_standard (M : Machine ℚ) (hw : w.ReadsEncoded) (h : Inputs w k v μ P B)
    {u : ℚ} (hu : 0 ≤ u) (hu₁ : u < 1) (hd : r ≠ 0 → k.unit = false → ∀ i, P i i ≠ 0)
    (hr : Simple.InRange M u k.kind (k.kind.factor P) B) :
    let X := Simple.action M k.kind (k.kind.factor P) B
    solveColumns M w k v μ r = some (v.writeRhs w μ X) ∧
      TriangularError (substitutionAllowance v.order u) (k.kind.factor P) B X := by
  refine ⟨solveColumns_run M hw h, ?_⟩
  by_cases he : r = 0
  · subst r
    exact fun _ j => j.elim0
  · have hunit : Simple.unitDiag k.kind = k.unit := by cases k <;> rfl
    exact (Simple.substitution_columns_of_nonunit M hu k.kind P B
      (fun hk => hd he (hunit.symm.trans hk)) hr).triangular_error hu hu₁

/-- Exact products, differences and quotients solve every RHS of the effective triangular
system. The complete memory result specifies its active writes and preserves the frame. -/
theorem solveColumns_exact (M : Machine ℚ) (hw : w.ReadsEncoded) (h : Inputs w k v μ P B)
    (hd : r ≠ 0 → k.unit = false → ∀ i, P i i ≠ 0)
    (hmul : ∀ a b, M.mul a b = a * b) (hsub : ∀ a b, M.sub a b = a - b)
    (hdiv : ∀ a b, M.div a b = a / b) :
    let X := Simple.action M k.kind (k.kind.factor P) B
    solveColumns M w k v μ r = some (v.writeRhs w μ X) ∧ (k.kind.factor P) * X = B := by
  obtain ⟨hrun, herr⟩ := solveColumns_standard M hw h (u := 0) le_rfl (by decide) hd
    (Simple.inRange_exact M k.kind (k.kind.factor P) B hmul hsub hdiv)
  refine ⟨hrun, Matrix.ext fun i j => ?_⟩
  have hij := herr i j
  simp only [substitutionAllowance, sub_zero, one_pow, inv_one, sub_self, zero_mul,
    abs_nonpos_iff, sub_eq_zero] at hij
  exact hij.symm

end NLAlib.Blas.Trsm
