/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import NLAlib.Estimation.Trace.HutchPlusPlus.OracleCertification

/-!
# Local arithmetic for two-pass Hutch++

Projections and normalization use the real scalar convention. Matrix products,
tape reads and dimension conversion remain separate.

## Main results

* `NLAlib.HutchPlusPlus.Oracle.Certification.arithmetic` prices the certified run.
-/

@[expose] public section

namespace NLAlib.HutchPlusPlus.Oracle.Certification

open Ops

/-- Local projection, normalization, contraction and final combination costs. -/
theorem arithmetic (p : BlasBatches.Prices) (draw stream n k ell : ℕ) :
    (algorithm p draw stream).BoundedBy ![n, k, ell]
      ((Count.lift (Price.vectorArithmetic Price.scalarFlops)).comp Count.original)
      ((k * (k - 1) / 2 + k * ell) * (4 * n + 1) + k * (3 * n + 1) +
        (k + ell) * (2 * n + 1) + 2) := by
  apply Algorithm.boundedBy_original
  change Count.lift (Price.vectorArithmetic Price.scalarFlops)
    (stmtCost (estimate stream).body [n, k, ell, 0, 0]) ≤ _
  apply le_of_eq
  simp [estimate, estimateRoutineWith, estimateWith, prepareWith, sketchWith, finishWith,
    evaluateWith, batch, sampleRoutine, stmtCost_sampleVector, projectProbes, accumulate,
    combineTrace, ColumnProducts.sum, ColumnProducts.step, MGS.factorRoutine, MGS.factor,
    MGS.factorWithScratch, MGS.factorColumn, MGS.sweepRoutine, MGS.sweep, MGS.reduce,
    MGS.normalize, MGS.normalizeGuard, stmtCost, useCost, testCost, map_sum,
    Price.lift_one, Price.lift_test]
  simp [Has.inj, Price.vectorArithmetic, Has.proj]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_id,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

end NLAlib.HutchPlusPlus.Oracle.Certification
