/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle
public import NLAlib.Ops.Profiles.IndexedOracle
public import NLAlib.Krylov.CG.HSPCG.ZeroStart

/-!
# Two independently charged matrix oracles for PCG

The system uses channel `false` and the applied inverse preconditioner uses
channel `true`. Both channels share the same local scalar and vector operations.

## Main results

* `NLAlib.Krylov.Oracle.PCG.solve_meets` and
  `NLAlib.Krylov.Oracle.PCG.solve_oracleCost` certify the result and query budget.
* `NLAlib.Krylov.Oracle.PCG.zero_meets` and
  `NLAlib.Krylov.Oracle.PCG.zero_oracleCost` certify the result and query budget.
-/

@[expose] public section

namespace NLAlib.Krylov.Oracle.PCG

open Ops Ops.RealKernels Ops.SingletonOracle CG.HSPCG
open scoped MatrixOrder

/-- Keep the two matrices distinct even when they have the same dimension. -/
abbrev Target := IndexedOracle.Operation DenseSpectralOp Bool

/-- Embed the system model in the two-oracle model. -/
def system : Table DenseSpectralOracleOp Target CmpTst := IndexedOracle.select false

/-- Each matrix application uses a width-one batch on its own channel. -/
def linkTable : Table Signature Target CmpTst
  | .scalar o => system (Has.inj o)
  | .blas o => system (Has.inj o)
  | .operator => .inl (IndexedOracle.matvec false).impl
  | .preconditioner => .inl (IndexedOracle.matvec true).impl

/-- The original arithmetic budget with separately priced oracle applications. -/
noncomputable def charge : Signature → List ℕ → Count Target CmpTst
  | .scalar o, d => Count.one (IndexedOracle.embed false (Has.inj o : DenseSpectralOracleOp)) d
  | .blas o, d => Count.one (IndexedOracle.embed false (Has.inj o : DenseSpectralOracleOp)) d
  | .operator, _ => Count.one (.inr (false, .forward)) [1]
  | .preconditioner, _ => Count.one (.inr (true, .forward)) [1]

/-- Full operation bound, including scalar and vector arithmetic. -/
theorem count_le (R : Routine Signature CmpTst) (idx : List ℕ) :
    stmtCost (R.link linkTable).body idx ≤ Count.substitute charge (stmtCost R.body idx) := by
  apply stmtCost_link_le
  intro o d
  cases o with
  | scalar | blas => exact le_rfl
  | operator | preconditioner => exact fun _ => le_rfl

/-- Select passes and directional widths for either system or preconditioner. -/
noncomputable def queries (prec : Bool) : Count Target CmpTst →+ ℕ × ℕ × ℕ :=
  IndexedOracle.queries prec

/-- Resource bounds hold for every run below the static budget. -/
theorem queries_mono (prec : Bool) : Monotone (queries prec) :=
  IndexedOracle.queries_mono prec

private theorem scalar (p : Bool) (o : ScalarOp) (d : List ℕ) :
    queries p (charge (Has.inj o) d) = 0 :=
  IndexedOracle.queries_local p _ d

private theorem vector (p : Bool) (o : Blas1Op) (d : List ℕ) :
    queries p (charge (Has.inj o) d) = 0 :=
  IndexedOracle.queries_local p _ d

private theorem products (p : Bool) (d : List ℕ) :
    queries p (charge (Has.inj OperatorOp.matvec) d) +
      queries p (charge (Tagged.inj Preconditioner OperatorOp.matvec) d) = (1, 1, 0) := by
  change queries p (Count.one (.inr (false, .forward)) [1]) +
    queries p (Count.one (.inr (true, .forward)) [1]) = _
  cases p <;> simp [queries, BatchedOperatorOp.cost]

variable {I : Interp Target CmpTst ℝ} {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}

private theorem localScalar (h : Local (I.link system)) :
    IsScalar exactMachine (I.link linkTable) :=
  fun o => Interp.link_satisfies_kept rfl (h.scalar o)

private theorem localBlas (h : Local (I.link system)) :
    IsExactBlas1 id (fun _ => True) (I.link linkTable) := by
  have hb : RCLikeBlas.IsExact (I.link linkTable) :=
    fun o => Interp.link_satisfies_kept rfl (h.blas o)
  exact hb.toExactBlas1

/-- PCG with a caller-supplied initial iterate. -/
def solve : Routine Target CmpTst :=
  (solveRoutine : Routine Signature CmpTst).link linkTable

/-- The two exact forward kernels realize the original PCG recurrence. -/
theorem solve_meets (h : Local (I.link system))
    (ha : I.IsFn .total (.inr (false, .forward)) (BatchedOperatorOp.kernel A .forward) AnyOperands)
    (hp : I.IsFn .total (.inr (true, .forward)) (BatchedOperatorOp.kernel P .forward) AnyOperands)
    (a : A.PosDef) (p : P.PosDef) :
    solve.Meets I (solveSpec id A P) := by
  have hA : IsExactMatvec id A (I.link linkTable) :=
    Interp.link_satisfies rfl (satisfies ha)
  have hP : IsExactPreconditioner id P (I.link linkTable) :=
    Interp.link_satisfies rfl (satisfies hp)
  exact (solveRoutine_meets (I := I.link linkTable)
    (localScalar h) exactModel_exactMachine
    (localBlas h) hA hP a p).of_link

/-- Initialization and each subsequent round use each oracle once. -/
theorem solve_oracleCost (prec : Bool) (n k b x u r z p : ℕ) :
    queries prec (stmtCost solve.body [n, k, b, x, u, r, z, p]) ≤ (1 + k, 1 + k, 0) := by
  refine (queries_mono prec (count_le solveRoutine [n, k, b, x, u, r, z, p])).trans ?_
  simp only [
    solveRoutine, staticCost_solve, solveCount, initializeCount, stepCount, map_add, map_nsmul,
    Count.substitute_one, scalar, vector, add_zero, zero_add, smul_zero, products]
  simp

/-- PCG with a zero initial iterate. -/
def zero : Routine Target CmpTst :=
  (zeroStartRoutine : Routine Signature CmpTst).link linkTable

/-- The two exact forward kernels realize the original PCG recurrence. -/
theorem zero_meets (h : Local (I.link system))
    (ha : I.IsFn .total (.inr (false, .forward)) (BatchedOperatorOp.kernel A .forward) AnyOperands)
    (hp : I.IsFn .total (.inr (true, .forward)) (BatchedOperatorOp.kernel P .forward) AnyOperands)
    (a : A.PosDef) (p : P.PosDef) :
    zero.Meets I (zeroStartSpec id A P) := by
  have hA : IsExactMatvec id A (I.link linkTable) :=
    Interp.link_satisfies rfl (satisfies ha)
  have hP : IsExactPreconditioner id P (I.link linkTable) :=
    Interp.link_satisfies rfl (satisfies hp)
  exact (zeroStartRoutine_meets (I := I.link linkTable)
    (localScalar h) exactModel_exactMachine
    (localBlas h) hA hP a p).of_link

/-- Initialization and each subsequent round use each oracle once. -/
theorem zero_oracleCost (prec : Bool) (n k b x r z p : ℕ) :
    queries prec (stmtCost zero.body [n, k, b, x, r, z, p]) ≤ (1 + k, 1 + k, 0) := by
  refine (queries_mono prec (count_le zeroStartRoutine [n, k, b, x, r, z, p])).trans ?_
  have h : (1, 1, 0) + (k : ℕ × ℕ × ℕ) * (1, 1, 0) ≤ (1 + k, 1 + k, 0) := by
    rw [← nsmul_eq_mul]
    simp
  simp [zeroStartRoutine, zeroStart, fillRoutine, stmtCost, IExp.evalList, IExp.eval,
    stmtCost_fillMap, solveRoutine, staticCost_solve, solveCount, initializeCount,
    stepCount, scalar, vector, products, ← mul_add, h]

end NLAlib.Krylov.Oracle.PCG
