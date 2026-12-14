/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.SpectralRoutines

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
def gemmWork (a b c : ℕ) := 2 * a * b * c

/-- Local arithmetic price for the primitives used by these routines. -/
def arithmeticPrice (sv : ℕ → ℕ → ℕ) : Op ⊕ CmpTst → List ℕ → ℕ
  | .inl (.inl (.inr .svd)), [a, b] => sv a b
  | .inl (.inl (.inl (.inl (.inr .mul)))), [a, b, c] => gemmWork a b c
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl .mul)))))), [] => 1
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl .div)))))), [] => 1
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl .neg)))))), [] => 1
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl .sqrt)))))), [] => 1
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl .add)))))), [] => 1
  | .inl (.inl (.inl (.inl (.inl (.inl (.inr .dot)))))), [n] => 2 * n
  | .inl (.inl (.inl (.inl (.inl (.inl (.inr .axpy)))))), [n] => 2 * n
  | .inl (.inl (.inl (.inl (.inl (.inl (.inr .scal)))))), [n] => n
  | _, _ => 0

/-- Add up local arithmetic in a static call count. -/
noncomputable def localWork (sv : ℕ → ℕ → ℕ) : Counts →+ ℕ :=
  Count.lift (arithmeticPrice sv)

variable (sv : ℕ → ℕ → ℕ)

/-- Price one primitive by its dimensions. -/
theorem price_one (o : Op) (ds : List ℕ) :
    localWork sv (Count.one o ds) = arithmeticPrice sv (.inl o) ds := by
  simp [localWork, Count.one, Count.lift_single]

/-- Tests are separate from arithmetic. -/
theorem price_test (q : CmpTst) (ds : List ℕ) :
    localWork sv (Count.test q ds) = 0 := by
  simp [localWork, Count.test, Count.lift_single, arithmeticPrice]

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
