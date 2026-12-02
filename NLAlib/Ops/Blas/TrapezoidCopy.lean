/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Blas.CheckedBlockCopy
public import NLAlib.Ops.BoundedScalar

/-!
# Full and trapezoidal complex matrix copies

The row ranges and column-major operand conventions follow LAPACK ZLACPY. The diagonal
belongs to both trapezoids. Each visited entry triggers exactly two scalar copy calls.
Only the selected region needs readable source entries and destination storage.

## Main results

* `NLAlib.Ops.CopyRegion.body` is the scalar tree for all three selections.
* `NLAlib.Ops.CopyRegion.run` checks the selected accesses before execution.
-/

@[expose] public section

namespace NLAlib.Ops

/-- The matrix regions selected by the three branches of ZLACPY. -/
inductive CopyRegion where
  /-- Copy all entries. -/
  | full
  /-- Copy entries on or above the diagonal. -/
  | upper
  /-- Copy entries on or below the diagonal. -/
  | lower
  deriving DecidableEq, Repr

/-- Row interval of column `j`, as a zero-based start and a number of entries. -/
def CopyRegion.column (region : CopyRegion) (rows j : ℕ) : ℕ × ℕ :=
  match region with
  | .full => (0, rows)
  | .upper => (0, min rows (j + 1))
  | .lower => (j, rows - j)

/-- The column interval is exactly LAPACK's selected set of row indices. -/
theorem CopyRegion.mem_column_iff (region : CopyRegion) (rows i j : ℕ) :
    (region.column rows j).1 ≤ i ∧ i < (region.column rows j).1 + (region.column rows j).2 ↔
      i < rows ∧ (match region with | .full => True | .upper => i ≤ j | .lower => j ≤ i) := by
  cases region <;> simp [column]
  omega

/-- Number of selected entries in column `j`. -/
abbrev CopyRegion.height (region : CopyRegion) (rows j : ℕ) : ℕ := (region.column rows j).2

/-- First word of a column's selected interval. Empty intervals are never dereferenced. -/
def CopyRegion.start (region : CopyRegion) (x : MatLayout) (j : ℕ) : ℕ :=
  x.off + 2 * (j * x.ld + (region.column x.rows j).1)

/-- Regions in the same arena are separated exactly at their selected columns. -/
def CopyRegion.separated (region : CopyRegion) (x y : MatLayout) : Bool :=
  if x.buf ≠ y.buf ∨ x.rows = 0 ∨ x.cols = 0 then true
  else scan x.cols y.cols 0 0
where
  /-- Compare the remaining selected column intervals, advancing past each disjoint interval. -/
  scan : (nx ny i j : ℕ) → Bool
    | 0, _, _, _ | _, 0, _, _ => true
    | nx + 1, ny + 1, i, j =>
      if region.height x.rows i = 0 ∨
          region.start x i + 2 * region.height x.rows i ≤ region.start y j then
        scan nx (ny + 1) (i + 1) j
      else if region.height y.rows j = 0 ∨
          region.start y j + 2 * region.height y.rows j ≤ region.start x i then
        scan (nx + 1) ny i (j + 1)
      else false
    termination_by nx ny _ _ => nx + ny

/-- Inner loop bound in column `j`. Natural subtraction implements the clipped row count. -/
def CopyRegion.countExpr (region : CopyRegion) (rows j : IExp) : IExp :=
  match region with
  | .full => rows
  | .upper => rows - (rows - (j + .const 1))
  | .lower => rows - j

/-- Logical row at position `k` in the selected part of column `j`. -/
def CopyRegion.rowExpr (region : CopyRegion) (j k : IExp) : IExp :=
  match region with
  | .lower => j + k
  | _ => k

/-- Fixed scalar tree in Reference LAPACK's column and row order. The frame convention is
the same as for the rectangular copy: rows, columns, source and destination leading dimensions,
then their two word offsets. -/
def CopyRegion.body {Op Tst : Type} [Has ScalarOp Op] (region : CopyRegion) : Stmt Op Tst :=
  let j := IExp.var 6
  let row := region.rowExpr j (.var 7)
  .loop (.var 1) (.loop (region.countExpr (.var 0) j)
    (.frame [.const 2] [⟨0, .var 4 + .const 2 * (j * .var 2 + row)⟩,
      ⟨1, .var 5 + .const 2 * (j * .var 3 + row)⟩] (unaryMap (Has.inj ScalarOp.copy))))

/-- The number of entries in the selected trapezoid, counting by columns. -/
def CopyRegion.entries (region : CopyRegion) (rows cols : ℕ) : ℕ :=
  ∑ j ∈ Finset.range cols, (region.column rows j).2

/-- The source tree calls scalar copy once per selected component. -/
theorem CopyRegion.stmtCost_body {Op Tst : Type} [Has ScalarOp Op] (region : CopyRegion)
    (m n lda ldb a b : ℕ) :
    stmtCost (region.body (Op := Op) (Tst := Tst)) [m, n, lda, ldb, a, b] =
      (region.entries m n * 2) • Count.one (Has.inj ScalarOp.copy) [] := by
  have hmin (i : ℕ) : m - (m - (i + 1)) = min m (i + 1) := by omega
  cases region <;>
    simp [body, countExpr, rowExpr, entries, column, stmtCost, unaryMap, useCost,
      IExp.evalList, IExp.eval, hmin, mul_smul, Finset.sum_smul]

/-- Execute the selected LAPACK matrix copy on two views in an arena, permitting a shared
buffer when the selected cells are disjoint. Full copies use the closed-form admission test. -/
def CopyRegion.run {K : Type} (region : CopyRegion) (M : Machine K) (τ : Tape K)
    (fmt : StorageFormat) (L : KernelLimits) (x y : MatLayout) (m : Mem K) :
    Except KernelFault (Mem K) := do
  if region = .full then return ← copyStridedChecked M τ fmt L x y m
  unless x.rows = y.rows ∧ x.cols = y.cols ∧ max 1 x.rows ≤ x.ld ∧ max 1 y.rows ≤ y.ld do
    throw .layout
  let env := Env.frame [x.rows, x.cols, x.ld, y.ld]
    [(x.buf, x.off), (y.buf, y.off)]
  unless region.separated x y do throw .overlap
  region.body.runScalarBounded M τ fmt L env m .saturating

end NLAlib.Ops
