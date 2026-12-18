/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Catalog.Operator
public import NLAlib.Ops.Catalog.Scalar
public import NLAlib.Ops.Catalog.Blas1
public import NLAlib.Ops.Logic.Builder
public import NLAlib.Ops.Logic.Count
public import NLAlib.Ops.RoutineSyntax

/-!
# Shared Hestenes–Stiefel initialization and round costs

Both carried-residual and reorthogonalized CG initialize the residual and direction from
the supplied iterate. The reorthogonalized round adds its history sweep to the vector and
scalar costs of the Hestenes–Stiefel update. [HestenesStiefel1952, (3:1)].

## Main definitions

* `NLAlib.Krylov.CG.HSCG.initializeRoutine` computes the initial state.
* `NLAlib.Krylov.CG.HSCG.stepCount` counts a round before reorthogonalization.
* `NLAlib.Krylov.CG.HSCG.stepPeak` bounds its temporary storage.
-/

@[expose] public section

namespace NLAlib.Krylov.CG.HSCG

open Ops

variable {Op Tst : Type} [Has ScalarOp Op] [Has Blas1Op Op] [Has OperatorOp Op]

/-- The counts of one round, including the copies used by the direction update. -/
noncomputable def stepCount (n : ℕ) : Count Op Tst :=
  3 • Count.one (Has.inj Blas1Op.dot) [n] + Count.one (Has.inj OperatorOp.matvec) [n, n] +
    2 • Count.one (Has.inj ScalarOp.div) [] + 3 • Count.one (Has.inj Blas1Op.axpy) [n] +
    Count.one (Has.inj ScalarOp.neg) [] + 2 • Count.one (Has.inj Blas1Op.copy) [n]

/-- The workspace bound of one round, in addition to the caller's live buffers. -/
def stepPeak (W : Op → List ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * n + 4 + max (W (Has.inj OperatorOp.matvec) [n, n])
    (max (W (Has.inj Blas1Op.dot) [n]) (max (W (Has.inj ScalarOp.div) [])
      (max (W (Has.inj Blas1Op.axpy) [n])
        (max (W (Has.inj ScalarOp.neg) []) (W (Has.inj Blas1Op.copy) [n])))))

/-- Set the residual and direction from the right-hand side and initial iterate.
Scratch consists of one matrix-vector output and the scalar minus one. -/
def initializeState : Stmt Op Tst := ops% [n] (B, X) → (X, R, P) {
  let Q ← alloc n;
  let t ← alloc 1;
  call (Has.inj Blas1Op.copy) [n] (B) → (R);
  call (Has.inj OperatorOp.matvec) [n, n] (X) → (Q);
  call (Has.inj (ScalarOp.lit (-1))) [] () → (t);
  call (Has.inj Blas1Op.axpy) [n] (t, Q, R) → (R);
  call (Has.inj Blas1Op.copy) [n] (R) → (P)
}

/-- Initialization as a routine: the right-hand side and the iterate are read, the residual and
the direction written. -/
def initializeRoutine : Routine Op Tst :=
  routine% [n] (b : n, x : n) → (x, r : n, p : n) := initializeState

/-- Initialization uses two copies, one product, the literal minus one and one axpy. -/
noncomputable def initializeCount (n : ℕ) : Count Op Tst :=
  2 • Count.one (Has.inj Blas1Op.copy) [n] + Count.one (Has.inj OperatorOp.matvec) [n, n] +
    Count.one (Has.inj (ScalarOp.lit (-1))) [] + Count.one (Has.inj Blas1Op.axpy) [n]

/-- The vector scratch, scalar scratch and largest operation workspace bound initialization. -/
def initializePeak (W : Op → List ℕ → ℕ) (n : ℕ) : ℕ :=
  n + 1 + max (W (Has.inj Blas1Op.copy) [n])
    (max (W (Has.inj OperatorOp.matvec) [n, n])
      (max (W (Has.inj (ScalarOp.lit (-1))) []) (W (Has.inj Blas1Op.axpy) [n])))

/-- Static accounting gives the declared initialization counts. -/
theorem staticCost_initialize (n b x x' r p : ℕ) :
    stmtCost (initializeState (Op := Op) (Tst := Tst)) [n, b, x, x', r, p] =
      initializeCount n := by
  count_eval [initializeState, initializeCount]

/-- Static peak accounting is bounded by the vector, scalar and operation workspace. -/
theorem staticPeak_initialize_le (W : Op → List ℕ → ℕ) (n b x x' r p : ℕ) :
    stmtPeak W (initializeState (Op := Op) (Tst := Tst)) [n, b, x, x', r, p] ≤
      initializePeak W n := by
  simp [initializeState, stmtPeak, initializePeak]
  omega

end NLAlib.Krylov.CG.HSCG
