/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.GolubKahan.Band.Solve
public import NLAlib.Ops.Profiles.BatchedOracle

/-!
# Block Golub–Kahan with native forward and adjoint batches

Every step submits all columns together. The adjoint input depends on the
forward response and its basis extension, so it is a separate pass.

## Main results

* `NLAlib.Krylov.GolubKahan.Band.Oracle.solve_meets` and
  `NLAlib.Krylov.GolubKahan.Band.Oracle.solve_oracleCost` certify the result and query budget.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib.Krylov.GolubKahan.Band.Oracle

open Ops

/-- Basis extension and tape draws are local. Only the oracle sees the matrix. -/
abbrev Operation := (OrthOp ⊕ SampleOp) ⊕ BatchedOperatorOp

instance : Has OrthOp Operation := Has.sumLeft _ _ _ inferInstance
instance : Has SampleOp Operation := Has.sumLeft _ _ _ inferInstance

/-- The block interface retains both dimensions for the driver's buffer layout. -/
def batch (o : BatchedOperatorOp) : Stmt Operation CmpTst := ops% [m, n, b] (X) → (Y) {
  call (Has.inj o) [b] (X) → (Y)
}

/-- Two dependent block products in each iteration. -/
def solve (stream : ℕ) : Routine Operation CmpTst :=
  routineWith (stepWith (batch .forward) (batch .adjoint)) stream

variable {I : Interp Operation CmpTst ℝ} {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}

private theorem applies {o : BatchedOperatorOp}
    (ho : I.IsFn .total (Has.inj o) (BatchedOperatorOp.kernel A .forward) AnyOperands)
    (b : ℕ) : AppliesBlock id I (batch o) m n b (fun X Y => Y = A * X) := by
  intro τ μ x y xs _ hl hx hy
  let X := (EntryCodec.scalar ℝ).matrix n b xs
  have hX : (EntryCodec.scalar ℝ).packFinMatrix X = xs :=
    EntryCodec.packFinMatrix_matrix _ _ _ _ (by
      simpa [EntryCodec.scalar] using Store.length_of_readBlock hx)
  unfold batch
  refine (writes_call_fn1 ho (d := [b]) (a := [x]) (z := y) (l := b * m)
    (xs := [(EntryCodec.scalar ℝ).packFinMatrix X]) rfl rfl rfl rfl ?_ trivial hl ?_
    (BatchedOperatorOp.kernel_forward A X) ?_ hy).mono le_rfl ?_
  · simp [BatchedOperatorOp.kernel, Nat.mul_comm]
  · simp [BatchedOperatorOp.kernel, Mem.readBlocks, hX, Nat.mul_comm n b, hx]
  · simp [EntryCodec.scalar]
  intro t _ hp
  refine ⟨hp.1, _, hp.2, ?_⟩
  simp [decodeMatrix, X]

/-- The exact block oracle implements the full stored-run specification. -/
theorem solve_meets [h : IsBatchedOracle I A]
    (hO : I.Satisfies .total (Has.inj OrthOp.extend) ((exactExtendRel id).spec ExtendOperands))
    (hSample : IsSample I) (stream : ℕ) :
    (solve stream).Meets I (solveSpec stream id A) :=
  routineWith_meets (f := batch .forward) (g := batch .adjoint)
    (Ext := fun _ _ _ Q W Q' H R => IsBasisExtension Q W Q' H R)
    (ok := fun _ _ _ => True) (Mv := fun _ X W => W = A * X) (Rmv := fun _ X W => W = Aᴴ * X)
    (applies (A := A) (h.exact_call .forward))
    (applies (A := Aᴴ) (h.exact_call .adjoint)) hO hSample stream

private theorem localExtend (d : List ℕ) :
    Count.oracleCost (Count.one (Has.inj OrthOp.extend : Operation) d (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

private theorem localDraw (stream : ℕ) :
    Count.oracleCost (Count.one (Has.inj (SampleOp.draw stream) : Operation) []
      (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

/-- The static count separates passes from the number of submitted columns. -/
theorem solve_oracleCost (stream m n b q u v g r s : ℕ) :
    Count.oracleCost (stmtCost (solve stream).body [m, n, b, q, u, v, g, r, s]) =
      (2 * q, q * b, q * b) := by
  simp [solve, routineWith, solveWith, stepWith, batch, sampleRoutine, stmtCost_sampleVector,
    stmtCost, useCost, localExtend, localDraw, map_sum, BatchedOperatorOp.cost,
    Nat.mul_comm q 2]

end NLAlib.Krylov.GolubKahan.Band.Oracle
