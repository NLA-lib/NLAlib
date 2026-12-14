/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.CG.HSCG.Carried.ZeroStart
public import NLAlib.Krylov.CG.HSCG.ZeroStart
public import NLAlib.Krylov.CG.Reorth.ZeroStart
public import NLAlib.Krylov.Lanczos.Reorth.Exact
public import NLAlib.Krylov.Lanczos.Exact
public import NLAlib.Matrix.Factorizations.DenseSpectralOracle
public import NLAlib.Ops.Profiles.SingletonOracle

/-!
# Krylov solvers on a batched matrix oracle

The same scalar and vector kernels used by the solver are available in
the dense spectral oracle model. The solver submits a single column per
forward pass. A capped run can exit early. The CG implementations here
compute the initial residual with a product even when starting at zero.

## Main results

* `NLAlib.Krylov.Oracle.cg_meets` and `NLAlib.Krylov.Oracle.lanczos_meets`
  reuse the recurrence specifications.
* `NLAlib.Krylov.Oracle.cg_oracleCost` and `NLAlib.Krylov.Oracle.lanczos_oracleCost`
  bound both products and passes of the linked code.
-/

@[expose] public section

namespace NLAlib.Krylov.Oracle

open Ops Ops.RealKernels Ops.SingletonOracle
open scoped MatrixOrder

local notation "TargetOp" => DenseSpectralOracleOp
local notation "Solver" => Routine TargetOp CmpTst
local notation "Source" => Routine Standard.Operation CmpTst

variable {I : Interp TargetOp CmpTst ℝ} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- The dense spectral oracle model supplies all local solver contracts. -/
theorem local_of_contracts {r a : ℕ} {D : Inputs ℝ r a}
    {u v : (Fin r → ℕ) → ℕ}
    {A : (d : Fin r → ℕ) → D.Unstored d → Matrix (Fin (u d)) (Fin (v d)) ℝ}
    {cost : Standard.Costing} {vw vs : LevelTwoOp → List ℕ → ℕ}
    {w sc : ProductOp → List ℕ → ℕ} {fw fs : FactorOp → List ℕ → ℕ}
    {sv st : SpectralOp → List ℕ → ℕ} {ow os : BatchedOperatorOp → List ℕ → ℕ}
    {d : Fin r → ℕ} {x : D.problem.Input d}
    (h : (denseSpectralOracle D A cost vw vs w sc fw fs sv st ow os).contracts d x I) :
    Local I :=
  ⟨fun o => h.1 (Has.inj o), fun o => h.1 (Has.inj o), Functional.isCmpWithAdm h⟩

private theorem noScalar (o : ScalarOp) (d : List ℕ) :
    Count.oracleCost (Count.one (Has.inj o : TargetOp) d (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

private theorem noVector (o : Blas1Op) (d : List ℕ) :
    Count.oracleCost (Count.one (Has.inj o : TargetOp) d (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

private theorem noTest (q : CmpTst) (d : List ℕ) :
    Count.oracleCost (Count.test q d (Op := TargetOp)) = 0 := by
  simp [Count.oracleCost, Count.test, Count.lift_single]

private theorem chargedScalar (o : ScalarOp) (d : List ℕ) :
    Count.oracleCost (price (Op := TargetOp) (Tst := CmpTst) (Has.inj o) d) = 0 :=
  noScalar o d

private theorem chargedVector (o : Blas1Op) (d : List ℕ) :
    Count.oracleCost (price (Op := TargetOp) (Tst := CmpTst) (Has.inj o) d) = 0 :=
  noVector o d

private theorem chargedProduct (d : List ℕ) :
    Count.oracleCost (price (Op := TargetOp) (Tst := CmpTst) (Has.inj OperatorOp.matvec) d) =
      (1, 1, 0) :=
  Count.oracleCost_one .forward [1]

variable [IsBatchedOracle I A]

/-- Fixed-horizon conjugate gradient. -/
def fixedCG : Solver :=
  (CG.HSCG.solveRoutine : Source).link table

/-- The linked solver inherits the original exact specification, including its domain. -/
theorem fixedCG_meets (h : Local I) (hp : A.PosDef) :
    fixedCG.Meets I (CG.HSCG.solveSpec id A) :=
  (CG.HSCG.solveRoutine_meets h.scalar_link exactModel_exactMachine
    h.blas_link (matvec (A := A)) hp).of_link

/-- At most one forward pass per round, plus the initial residual product. -/
theorem fixedCG_oracleCost (n k b x u r p : ℕ) :
    Count.oracleCost (stmtCost fixedCG.body [n, k, b, x, u, r, p]) ≤
      (1 + k, 1 + k, 0) := by
  refine (Count.oracleCost_mono (count_le (Op := TargetOp)
    (CG.HSCG.solveRoutine : Source) [n, k, b, x, u, r, p])).trans ?_
  simp [CG.HSCG.solveRoutine, CG.HSCG.staticCost_solve, CG.HSCG.solveCount,
    CG.HSCG.initializeCount, CG.HSCG.stepCount, chargedProduct, chargedScalar,
    chargedVector]

/-- Fixed-horizon conjugate gradient starting from zero. -/
def fixedCGZero : Solver :=
  (CG.HSCG.zeroStartRoutine : Source).link table

/-- The linked solver inherits the original exact specification, including its domain. -/
theorem fixedCGZero_meets (h : Local I) (hp : A.PosDef) :
    fixedCGZero.Meets I (CG.HSCG.zeroStartSpec id A) :=
  (CG.HSCG.zeroStartRoutine_meets h.scalar_link exactModel_exactMachine
    h.blas_link (matvec (A := A)) hp).of_link

/-- At most one forward pass per round, plus the initial residual product. -/
theorem fixedCGZero_oracleCost (n k b x r p : ℕ) :
    Count.oracleCost (stmtCost fixedCGZero.body [n, k, b, x, r, p]) ≤
      (1 + k, 1 + k, 0) := by
  refine (Count.oracleCost_mono (count_le (Op := TargetOp)
    (CG.HSCG.zeroStartRoutine : Source) [n, k, b, x, r, p])).trans ?_
  simp [CG.HSCG.zeroStartRoutine, CG.HSCG.zeroStart, CG.HSCG.solveRoutine, fillRoutine,
    stmtCost, IExp.evalList, IExp.eval, stmtCost_fillMap, CG.HSCG.staticCost_solve,
    CG.HSCG.solveCount, CG.HSCG.initializeCount, CG.HSCG.stepCount, chargedProduct,
    chargedScalar, chargedVector]

/-- Capped CG with carried residual product. -/
def cg : Solver :=
  (CG.HSCG.Carried.solveRoutine : Source).link table

/-- The linked solver inherits the original exact specification, including its domain. -/
theorem cg_meets (h : Local I) (hp : A.PosDef) :
    cg.Meets I (CG.HSCG.Carried.solveSpec id A) :=
  (CG.HSCG.Carried.solveRoutine_meets h.scalar_link exactModel_exactMachine
    h.blas_link (matvec (A := A)) h.cmp_link hp).of_link

/-- At most one forward pass per round, plus the initial residual product. -/
theorem cg_oracleCost (n k b x u r p v : ℕ) :
    Count.oracleCost (stmtCost cg.body [n, k, b, x, u, r, p, v]) ≤
      (1 + k, 1 + k, 0) := by
  refine (Count.oracleCost_mono (count_le (Op := TargetOp)
    (CG.HSCG.Carried.solveRoutine : Source) [n, k, b, x, u, r, p, v])).trans ?_
  simp [CG.HSCG.Carried.solveRoutine, CG.HSCG.Carried.staticCost_solve,
    CG.HSCG.Carried.solveCount, CG.HSCG.Carried.initializeCount,
    CG.HSCG.initializeCount, CG.HSCG.Carried.roundsCount, CG.HSCG.Carried.stepCount,
    chargedProduct, chargedScalar, chargedVector, noTest]

/-- Capped CG with carried residual product starting from zero. -/
def cgZero : Solver :=
  (CG.HSCG.Carried.zeroStartRoutine : Source).link table

/-- The linked solver inherits the original exact specification, including its domain. -/
theorem cgZero_meets (h : Local I) (hp : A.PosDef) :
    cgZero.Meets I (CG.HSCG.Carried.zeroStartSpec id A) :=
  (CG.HSCG.Carried.zeroStartRoutine_meets h.scalar_link exactModel_exactMachine
    h.blas_link (matvec (A := A)) h.cmp_link hp).of_link

/-- At most one forward pass per round, plus the initial residual product. -/
theorem cgZero_oracleCost (n k b x r p v : ℕ) :
    Count.oracleCost (stmtCost cgZero.body [n, k, b, x, r, p, v]) ≤
      (1 + k, 1 + k, 0) := by
  refine (Count.oracleCost_mono (count_le (Op := TargetOp)
    (CG.HSCG.Carried.zeroStartRoutine : Source) [n, k, b, x, r, p, v])).trans ?_
  simp [CG.HSCG.Carried.zeroStartRoutine, CG.HSCG.Carried.zeroStart,
    CG.HSCG.Carried.solveRoutine, fillRoutine, stmtCost, IExp.evalList, IExp.eval,
    stmtCost_fillMap, CG.HSCG.Carried.staticCost_solve, CG.HSCG.Carried.solveCount,
    CG.HSCG.Carried.initializeCount, CG.HSCG.initializeCount,
    CG.HSCG.Carried.roundsCount, CG.HSCG.Carried.stepCount, chargedProduct,
    chargedScalar, chargedVector, noTest]

/-- CG with residual reorthogonalization. -/
def reorthCG : Solver :=
  (CG.Reorth.solveRoutine : Source).link table

/-- The linked solver inherits the original exact specification, including its domain. -/
theorem reorthCG_meets (h : Local I) (hp : A.PosDef) :
    reorthCG.Meets I (CG.Reorth.solveSpec id A) :=
  (CG.Reorth.solveRoutine_meets h.scalar_link exactModel_exactMachine
    h.blas_link (matvec (A := A)) h.cmp_link hp).of_link

/-- At most one forward pass per round, plus the initial residual product. -/
theorem reorthCG_oracleCost (n k b x u r p : ℕ) :
    Count.oracleCost (stmtCost reorthCG.body [n, k, b, x, u, r, p]) ≤
      (1 + k, 1 + k, 0) := by
  refine (Count.oracleCost_mono (count_le (Op := TargetOp)
    (CG.Reorth.solveRoutine : Source) [n, k, b, x, u, r, p])).trans ?_
  simp [CG.Reorth.solveRoutine, CG.Reorth.staticCost_solve, CG.Reorth.solveCount,
    CG.HSCG.initializeCount, CG.HSCG.stepCount, CG.Reorth.projectionCount,
    chargedProduct, chargedScalar, chargedVector, noTest]

/-- CG with residual reorthogonalization starting from zero. -/
def reorthCGZero : Solver :=
  (CG.Reorth.zeroStartRoutine : Source).link table

/-- The linked solver inherits the original exact specification, including its domain. -/
theorem reorthCGZero_meets (h : Local I) (hp : A.PosDef) :
    reorthCGZero.Meets I (CG.Reorth.zeroStartSpec id A) :=
  (CG.Reorth.zeroStartRoutine_meets h.scalar_link exactModel_exactMachine
    h.blas_link (matvec (A := A)) h.cmp_link hp).of_link

/-- At most one forward pass per round, plus the initial residual product. -/
theorem reorthCGZero_oracleCost (n k b x r p : ℕ) :
    Count.oracleCost (stmtCost reorthCGZero.body [n, k, b, x, r, p]) ≤
      (1 + k, 1 + k, 0) := by
  refine (Count.oracleCost_mono (count_le (Op := TargetOp)
    (CG.Reorth.zeroStartRoutine : Source) [n, k, b, x, r, p])).trans ?_
  simp [CG.Reorth.zeroStartRoutine, CG.Reorth.zeroStart, CG.Reorth.solveRoutine, fillRoutine,
    stmtCost, IExp.evalList, IExp.eval, stmtCost_fillMap, CG.Reorth.staticCost_solve,
    CG.Reorth.solveCount, CG.HSCG.initializeCount, CG.HSCG.stepCount,
    CG.Reorth.projectionCount, chargedProduct, chargedScalar, chargedVector, noTest]

/-- Three-term Lanczos. -/
def lanczos : Solver :=
  (Lanczos.solveRoutine : Source).link table

/-- The linked solver inherits the original exact specification, including its domain. -/
theorem lanczos_meets (h : Local I) :
    lanczos.Meets I (Lanczos.solveSpec id A) :=
  (Lanczos.solveRoutine_meets h.scalar_link exactModel_exactMachine
    h.blas_link trivial (matvec (A := A)) h.cmp_link).of_link

/-- At most one forward pass per round. -/
theorem lanczos_oracleCost (n k b v c : ℕ) :
    Count.oracleCost (stmtCost lanczos.body [n, k, b, v, c]) ≤
      (k, k, 0) := by
  refine (Count.oracleCost_mono (count_le (Op := TargetOp)
    (Lanczos.solveRoutine : Source) [n, k, b, v, c])).trans ?_
  simp [Lanczos.solveRoutine, Lanczos.stmtCost_solve, Lanczos.solveCount,
    Lanczos.advanceCount, Lanczos.normalizeCount, Lanczos.zeroCount,
    Lanczos.updateCount, chargedProduct, chargedScalar, chargedVector, noTest]

/-- Two-pass reorthogonalized Lanczos. -/
def reorthLanczos : Solver :=
  (Lanczos.Reorth.solveRoutine : Source).link table

/-- The linked solver inherits the original exact specification, including its domain. -/
theorem reorthLanczos_meets (h : Local I) (hp : A.IsHermitian) :
    reorthLanczos.Meets I (Lanczos.Reorth.solveSpec id A) :=
  (Lanczos.Reorth.solveRoutine_meets h.scalar_link exactModel_exactMachine
    h.blas_link trivial (matvec (A := A)) h.cmp_link hp).of_link

/-- At most one forward pass per round. -/
theorem reorthLanczos_oracleCost (n k b v c : ℕ) :
    Count.oracleCost (stmtCost reorthLanczos.body [n, k, b, v, c]) ≤
      (k, k, 0) := by
  refine (Count.oracleCost_mono (count_le (Op := TargetOp)
    (Lanczos.Reorth.solveRoutine : Source) [n, k, b, v, c])).trans ?_
  simp [Lanczos.Reorth.solveRoutine, Lanczos.Reorth.stmtCost_solve,
    Lanczos.Reorth.solveCount, Lanczos.advanceCount, Lanczos.normalizeCount,
    Lanczos.zeroCount, Lanczos.updateCount, Lanczos.Reorth.preNormCount,
    chargedProduct, chargedScalar, chargedVector, noTest]

end NLAlib.Krylov.Oracle
