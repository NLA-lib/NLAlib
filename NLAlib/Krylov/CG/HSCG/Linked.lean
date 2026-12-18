/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.CG.HSCG.Alg
public import NLAlib.Ops.Profiles.BlasCert

/-!
# Shared sequential BLAS costs for CG

Sequential BLAS implements the local vector operations and keeps the matrix-vector
product as an oracle call.

## Main results

* `NLAlib.Krylov.CG.HSCG.exists_exactContracts` realizes all exact contracts jointly.
* `NLAlib.Krylov.CG.HSCG.push_stepCount_seq` prices the update before reorthogonalization.
* `NLAlib.Krylov.CG.HSCG.push_initializeCount_seq` prices initialization.
-/

@[expose] public section

namespace NLAlib.Krylov.CG.HSCG

open Ops
open scoped Matrix

variable {Op Tst : Type}
variable [Has ScalarOp Op] [Has Blas1Op Op] [Has OperatorOp Op]
variable [Apart Blas1Op ScalarOp Op] [Apart Blas1Op OperatorOp Op]

/-- The scalar counts of one round under the sequential BLAS profile, including the vector
copies and the zero literals of the three dot products. The operator call stays primitive. -/
noncomputable def seqStepCount (n : ℕ) : Count Op Tst :=
  (6 * n) • Count.one (Has.inj ScalarOp.mul) [] +
    (3 * (n - 1) + 3 * n) • Count.one (Has.inj ScalarOp.add) [] +
    (3 * (1 - (1 - n)) + 2 * n) • Count.one (Has.inj ScalarOp.copy) [] +
    3 • Count.one (Has.inj (ScalarOp.lit 0)) [] +
    2 • Count.one (Has.inj ScalarOp.div) [] + Count.one (Has.inj ScalarOp.neg) [] +
    Count.one (Has.inj OperatorOp.matvec) [n, n]

omit [Apart Blas1Op ScalarOp Op] in
/-- Sequential BLAS keeps the primitive matrix-vector operation and its call count. -/
theorem seq_cost_matvec (n : ℕ) :
    (Blas.seq (Op := Op) (Tst := Tst)).cost (Has.inj OperatorOp.matvec) [n, n] =
      Count.one (Has.inj OperatorOp.matvec) [n, n] := by
  simp [Blas.seq, Profile.over, Blas.level1, Blas.level1Cost, Blas.sumSeq,
    Blas.sumSeqCost]

/-- Pushing the abstract counts through sequential BLAS gives the stated scalar counts. -/
theorem push_stepCount_seq (n : ℕ) :
    Count.push (Blas.seq (Op := Op) (Tst := Tst)).cost (stepCount n) = seqStepCount n := by
  count_eval [stepCount, seqStepCount, seq_cost_matvec]

/-- Scalar counts of initialization under the sequential BLAS profile. -/
noncomputable def seqInitializeCount (n : ℕ) : Count Op Tst :=
  n • Count.one (Has.inj ScalarOp.mul) [] + n • Count.one (Has.inj ScalarOp.add) [] +
    (2 * n) • Count.one (Has.inj ScalarOp.copy) [] +
    Count.one (Has.inj (ScalarOp.lit (-1))) [] +
    Count.one (Has.inj OperatorOp.matvec) [n, n]

/-- The initialization count is pushed forward by the same implementation table. -/
theorem push_initializeCount_seq (n : ℕ) :
    Count.push (Blas.seq (Op := Op) (Tst := Tst)).cost (initializeCount n) =
      seqInitializeCount n := by
  count_eval [initializeCount, seqInitializeCount, seq_cost_matvec]

/-- Sequential BLAS initialization needs one vector and two cells. -/
theorem initializePeak_seq_le (n : ℕ) :
    initializePeak (Blas.ws (Op := Op) 0) n ≤ n + 2 := by
  simp [initializePeak, Blas.ws]

/-- Exact scalar arithmetic, sequential BLAS1 and the exact operator contract have a common
real interpretation for every matrix and every dimension. -/
theorem exists_exactContracts [Apart ScalarOp OperatorOp Op] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ I : Interp Op Tst ℝ, ExactModel id exactMachine ∧ IsScalar exactMachine I ∧
      IsExactBlas1 id (fun _ => True) I ∧ IsExactMatvec id A I := by
  obtain ⟨I, hS, hA⟩ := exists_isScalar_isExactMatvec (Op := Op) (Tst := Tst) A
  obtain ⟨hS', hB⟩ := (Blas.seq_certifies_exact exactModel_exactMachine
    (fun _ => True)).satisfies I hS
  have hA' : IsExactMatvec id A (I.link (Blas.seq (Op := Op) (Tst := Tst)).table) :=
    Interp.link_satisfies_kept (Blas.seq_table_kept (Apart.proj_inj OperatorOp.matvec)) hA
  exact ⟨_, exactModel_exactMachine, hS', hB, hA'⟩

end NLAlib.Krylov.CG.HSCG
