/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.SpectralRoutines
public import NLAlib.Ops.Profiles.Prices

/-!
# Shared arithmetic and workspace accounting for dense spectral routines

Price an axpy or dot product at two operations per entry and a scaling at
one. Copying, testing, sampling and oracle work are outside this local total.

## Main results

* `NLAlib.SpectralKernels.localWork` prices the static operation count.
* `NLAlib.SpectralKernels.pseudoinverse_resources` includes the guarded divisions.
-/

@[expose] public section

namespace NLAlib.SpectralKernels

open Ops Ops.RealKernels

local notation "Op" => DenseSpectralOracleOp
local notation "Counts" => Count Op CmpTst

/-- Dense product charge, including the accumulation into zero. -/
def gemmWork (a b c : ℕ) := Price.gemmFlops a b c

@[simp] theorem gemmWeighted_scalarFlops (a b c : ℕ) :
    Price.gemmWeighted Price.scalarFlops a b c = gemmWork a b c := rfl

/-- Local prices for the dense product, thin SVD, real scalar and level-one
kernels used by the factor and solver routines. Other primitives, including
the matrix oracle and comparisons, are outside this arithmetic measure. -/
@[simp] def weightedPrice (weight : ScalarOp → ℕ) (sv : ℕ → ℕ → ℕ) : Price Op CmpTst ℕ
  | .inl (.inl (.inr .svd)), [a, b] => sv a b
  | .inl (.inl (.inl (.inl (.inr .mul)))), [a, b, c] => Price.gemmWeighted weight a b c
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl o)))))), [] => weight o
  | .inl (.inl (.inl (.inl (.inl (.inl (.inr o)))))), [n] => Price.blasWeighted weight o n
  | _, _ => 0

/-- Standard local arithmetic convention with a supplied thin SVD cost. -/
def arithmeticPrice (sv : ℕ → ℕ → ℕ) : Price Op CmpTst ℕ :=
  weightedPrice Price.scalarFlops sv

/-- Add up local arithmetic in a static call count. -/
noncomputable def localWork (sv : ℕ → ℕ → ℕ) : Counts →+ ℕ :=
  Count.lift (arithmeticPrice sv)

variable (sv : ℕ → ℕ → ℕ)

/-- Price one primitive by its dimensions. -/
theorem price_one (o : Op) (ds : List ℕ) :
    localWork sv (Count.one o ds) = arithmeticPrice sv (.inl o) ds := Price.lift_one _ _ _

/-- Tests are separate from arithmetic. -/
theorem price_test (q : CmpTst) (ds : List ℕ) :
    localWork sv (Count.test q ds) = 0 := by
  unfold localWork
  rw [Price.lift_test]
  rfl

private theorem price_guard (l : ℕ) :
    localWork sv ((l • Count.one (Has.inj (ScalarOp.lit 0) : Op) []) ⊔
      (l • Count.one (Has.inj ScalarOp.div : Op) [])) = l := by
  let x : Counts := Count.one (Has.inj (ScalarOp.lit 0)) []
  let y : Counts := Count.one (Has.inj ScalarOp.div) []
  have eq : (l • x) ⊔ (l • y) = l • x + l • y := by
    classical
    ext i
    simp only [Finsupp.sup_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      x, y, Count.one, Finsupp.single_apply]
    split_ifs with h h'
    · exact False.elim (by cases h.trans h'.symm)
    all_goals simp
  rw [eq, map_add, map_nsmul, map_nsmul]
  simp [x, y, price_one, Has.inj, arithmeticPrice]

/-- Arithmetic of the guarded inverse of a rectangular cross sketch. -/
def inverseWork (a b : ℕ) :=
  sv a b + min a b * b + gemmWork b (min a b) a

/-- Scratch cells in the guarded inverse. -/
def inverseSpace (a b : ℕ) :=
  a * min a b + min a b + b * min a b + a * min a b + b * min a b

private theorem clip (m n : ℕ) : m - (m - n) = min m n := by omega

/-- The pseudoinverse charges at most one division per retained right-frame entry. -/
theorem pseudoinverse_resources (a b i j : ℕ) :
    localWork sv (stmtCost pseudoinverse.body [a, b, i, j]) = inverseWork sv a b ∧
    stmtPeak (fun _ _ => 0) pseudoinverse.body [a, b, i, j] = inverseSpace a b := by
  simp [pseudoinverse, transpose, stmtCost, stmtPeak, useCost, testCost, IExp.evalList,
    IExp.eval, clip, Finset.sum_const, price_guard, price_one, price_test, inverseWork,
    inverseSpace, add_assoc]
  simp [Has.inj, arithmeticPrice]

end NLAlib.SpectralKernels
