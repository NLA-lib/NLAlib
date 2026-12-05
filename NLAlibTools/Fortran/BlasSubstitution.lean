/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.TriangularSolve.Substitution
public import NLAlibTools.Fortran.SolveAccuracy

/-!
# Scalar substitution for the left-sided BLAS triangular solve

A column is processed in increasing or decreasing row order to solve with the effective
triangle. The stored word for each row starts from the input right-hand side, undergoes a
multiply and subtraction for each preceding row, and is divided only for a non-unit diagonal.
The inner accumulator is the same scalar loop used by the triangular vector solve.

## Main definitions

* `action` applies the scalar substitution independently to each right-hand side.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve.Simple

open Ops TriangularSolve

variable {n r : Nat}

/-- The two solves with the lower packed factor have an implicit unit diagonal. -/
def unitDiag : TriKind → Bool
  | .lower | .lowerTrans => true
  | .upper | .upperTrans => false

/-- Convert an elimination index to a matrix row, reversing the order for an upper system. -/
def row (k : TriKind) (n i : Nat) : Nat :=
  match k with
  | .lower | .upperTrans => i
  | .upper | .lowerTrans => n - 1 - i

/-- On active rows, the index conversion maps into the same range. -/
theorem row_lt (k : TriKind) {i n : Nat} (hi : i < n) : row k n i < n := by
  cases k <;> simp only [row] <;> omega

/-- The active row order is its own inverse. -/
theorem row_row (k : TriKind) {i n : Nat} (hi : i < n) : row k n (row k n i) = i := by
  cases k <;> simp only [row] <;> omega

/-- Effective triangular coefficient in elimination order, zero-extended outside the matrix. -/
def coeff (k : TriKind) (T : Rect n n) (i j : Nat) : ℚ :=
  if hi : i < n then
    if hj : j < n then T ⟨_, row_lt k hi⟩ ⟨_, row_lt k hj⟩ else 0
  else 0

/-- Right-hand side in elimination order, zero-extended outside its column. -/
def column (k : TriKind) (B : Rect n r) (j : Fin r) (i : Nat) : ℚ :=
  if hi : i < n then B ⟨_, row_lt k hi⟩ j else 0

/-- The inner row loop followed by the single optional diagonal division. -/
def rowValue (M : Machine ℚ) (unit : Bool) (A : Nat → Nat → ℚ) (W : Nat → ℚ) (i : Nat) : ℚ :=
  let z := mulSubWord M (A i) W (W i) i
  if unit then z else M.div z (A i i)

/-- After `s` rows, the first `s` entries in elimination order contain solution words.
Remaining rows retain their original right-hand sides. -/
def states (M : Machine ℚ) (unit : Bool) (A : Nat → Nat → ℚ) (b : Nat → ℚ) :
    Nat → Nat → ℚ
  | 0 => b
  | s + 1 =>
    let W := states M unit A b s
    Function.update W s (rowValue M unit A W s)

/-- Solve all active right-hand sides of an effective triangular matrix. -/
def action (M : Machine ℚ) (k : TriKind) (T : Rect n n) (B : Rect n r) : Rect n r :=
  fun i j => states M (unitDiag k) (coeff k T) (column k B j) n (row k n i.val)

end NLAlib.Fortran.Lu.Solve.Simple
