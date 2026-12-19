/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Examples.HutchBatches
public import NLAlib.Ops.Profiles.Prices

/-!
# Additive costs of streamed trace probes

The same probe loop admits arbitrary scalar weights and simultaneous read
and write counts. The matrix is hidden, so traffic covers only the operands
at the oracle boundary. Probe reads from the tape are included.

## Main results

* `NLAlib.Ops.Examples.HutchBatches.arithmetic` counts local scalar operations.
* `NLAlib.Ops.Examples.HutchBatches.traffic` bounds both directions in words.
-/

@[expose] public section

namespace NLAlib.Ops.Examples.HutchBatches

open BlasBatches

/-- The streamed loop uses scalar draws, a width-one batch, a dot and an addition.
The same identity applies to any additive price, including tuples. -/
theorem routine_price {A : Type} [AddCommMonoid A]
    (f : Price Sampled CmpTst A) (N n x y : ℕ) :
    Count.lift f (stmtCost routine.body [N, n, x, y]) =
      N • (n • f (.inl (Has.inj (SampleOp.draw Stream.gauss))) [] +
        (f (.inl (Has.inj BatchedOperatorOp.forward)) [1] +
          (f (.inl (Has.inj Blas1Op.dot)) [n] + f (.inl (Has.inj ScalarOp.add)) []))) := by
  simp [routine, Routine.link, hutch, Stmt.link, Rand.gaussTable, Rand.gaussLoopRoutine,
    Rand.gaussLoopTree, table, BatchedOperatorOp.matvec, SingletonOracle.column, Routine.impl,
    routineNF, stmtCost, useCost, Impl.Fits, Price.lift_one, Finset.sum_const]

variable (p : Prices) (draw N n : ℕ)

/-- Price local arithmetic independently of tape and oracle prices. -/
theorem weightedArithmetic (w : ScalarOp → ℕ) :
    (algorithm p draw).BoundedBy ![N, n]
      ((Count.lift (Price.vectorArithmetic w)).comp Count.original)
      (N * ((w .mul + w .add) * n + w .add)) := by
  apply Algorithm.boundedBy_original
  refine (routine_price (Price.vectorArithmetic w) N n 0 0).le.trans ?_
  simp [Price.vectorArithmetic, Has.proj, Has.inj]

/-- One dot product and one addition per probe. -/
theorem arithmetic :
    (algorithm p draw).BoundedBy ![N, n]
      ((Count.lift (Price.vectorArithmetic Price.scalarFlops)).comp Count.original)
      (N * (2 * n + 1)) :=
  weightedArithmetic p draw N n Price.scalarFlops

/-- Each probe reads the tape, the oracle input, two dot operands and two
scalars. It writes the probe, its image, the dot and the updated accumulator. -/
theorem traffic :
    (algorithm p draw).BoundedBy ![N, n]
      ((Count.lift (sampledTraffic 1 n n)).comp Count.original)
      (N * (4 * n + 2), N * (2 * n + 2)) := by
  apply Algorithm.boundedBy_original
  refine (routine_price (sampledTraffic 1 n n) N n 0 0).le.trans ?_
  apply le_of_eq
  ext <;> simp [sampledTraffic, Price.operations, Price.traffic, Has.inj,
    BatchedOperatorOp.kernel, RCLikeBlas.functions, Machine.fn, BlockFn.draw] <;> ring_nf <;> simp

end NLAlib.Ops.Examples.HutchBatches
