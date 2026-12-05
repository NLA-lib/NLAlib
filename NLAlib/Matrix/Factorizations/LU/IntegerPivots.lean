/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.LU.CompleteResources
public import NLAlib.Matrix.Factorizations.LU.CompleteSolve
public import NLAlib.Matrix.Factorizations.LU.PartialResources
public import NLAlib.Matrix.Factorizations.LU.PivotIndices
public import NLAlib.Matrix.Factorizations.LU.RookResources
public import NLAlib.Matrix.Factorizations.LU.ScaledResources
public import NLAlib.Matrix.Factorizations.LU.ThresholdResources
public import NLAlib.Ops.Profiles.ScalarInteger

/-!
# LU with integer pivot histories

Matrices, factors and right-hand sides have the profile's scalar format. Histories and
index temporaries have its unsigned format. The factor and solve operations run the same
trees that define the abstract algorithms.

## Main definitions

* `NLAlib.LU.IntegerPivots.factor` supports partial, scaled, threshold, complete and rook pivoting.
* `NLAlib.LU.IntegerPivots.solve` performs partial or complete factorization followed by a solve.
* `NLAlib.LU.IntegerPivots.exportOneBased` exports one-based absolute swap partners.
-/

@[expose] public section

namespace NLAlib.LU.IntegerPivots

open Ops

variable {V : StorageFormat → Type} {w : ℕ}

/-- Pivot choices implemented by the LU family. -/
inductive Policy where
  /-- First maximum in the active column. -/
  | partialPivot
  /-- First maximum after scaling by the original row norm. -/
  | scaled
  /-- Threshold row pivoting with the given rational coefficient. -/
  | threshold (t : ℚ)
  /-- First maximum over the active trailing submatrix. -/
  | complete
  /-- Alternating row and column search. -/
  | rook

/-- The LAPACK-style factorization routine selected by the caller. -/
def Policy.routine : Policy → Routine ScalarIndex.Operation ScalarIndex.Queries
  | .partialPivot => factorPartial
  | .scaled => factorScaled
  | .threshold t => factorThreshold t
  | .complete => factorComplete
  | .rook => factorRook

/-- A, L and U followed by a row history and, for a two-sided policy, a column history. -/
def Policy.buffers : Policy → ℕ
  | .complete | .rook => 5
  | _ => 4

/-- Run the selected LU factorization. The first three buffers contain A, L and U, followed
by one row history for a row policy and both row and column histories for a two-sided policy. -/
def factor (P : ScalarInteger.Profile V w) (policy : Policy) (L : KernelLimits)
    (τ : Tape (TypedMemory.Word V)) (n : ℕ) (m : Mem (TypedMemory.Word V)) :=
  P.run (policy.routine.close 1 policy.buffers)
    (fun i => if i.val < 3 then P.scalar else IntegerMemory.indexFormat w) L τ ![n] m

/-- Apply the forward row swaps to a scalar vector. -/
def replay (P : ScalarInteger.Profile V w) (L : KernelLimits) (τ : Tape (TypedMemory.Word V))
    (n : ℕ) (m : Mem (TypedMemory.Word V)) :=
  P.run ((applyLog (Op := ScalarIndex.Operation) (Tst := ScalarIndex.Queries)).close 1 2)
    ![IntegerMemory.indexFormat w, P.scalar] L τ ![n] m

/-- Export a row or column history as one-based absolute swap partners. -/
def exportOneBased (P : ScalarInteger.Profile V w) (L : KernelLimits)
    (τ : Tape (TypedMemory.Word V)) (steps rows : ℕ) (m : Mem (TypedMemory.Word V)) :=
  P.run ((exportPivotIndices (Op := ScalarIndex.Operation) (Tst := ScalarIndex.Queries)).close 2 2)
    (fun _ => IntegerMemory.indexFormat w) L τ ![steps, rows] m

/-- The two implemented factor-then-solve policies. -/
inductive SolvePolicy where
  /-- Partial-pivot LU with one row history. -/
  | partialPivot
  /-- Complete-pivot LU with row and column histories. -/
  | complete

/-- Run an out-of-place solve on scalar buffers A, b and x. Factors and integer histories
are scoped allocations charged to the memory budget. -/
def solve (P : ScalarInteger.Profile V w) (policy : SolvePolicy) (L : KernelLimits)
    (τ : Tape (TypedMemory.Word V)) (n : ℕ) (m : Mem (TypedMemory.Word V)) :=
  let r : Routine ScalarIndex.Operation ScalarIndex.Queries := match policy with
    | .partialPivot => solvePartial
    | .complete => solveComplete
  P.run (r.close 1 3) (fun _ => P.scalar) L τ ![n] m

end NLAlib.LU.IntegerPivots
