/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Arnoldi.OracleCertification
public import NLAlib.Krylov.Arnoldi.Resources

/-!
# Local arithmetic for the BLAS Arnoldi certificate

The vector-only implementation has the same basis cost as the spectral one.

## Main results

* `NLAlib.Krylov.Arnoldi.Certification.arithmetic` counts normalization and sweeps.
-/

@[expose] public section

namespace NLAlib.Krylov.Arnoldi.Certification

open Ops BlasBatches

/-- Charge local scalar and vector arithmetic independently of the matrix oracle. -/
theorem arithmetic (p : Prices) (n k : ℕ) :
    (algorithm p).BoundedBy ![n, k]
      ((Count.lift (Price.vectorArithmetic Price.scalarFlops)).comp Count.original)
      (basisWork n k) := by
  apply Algorithm.boundedBy_original
  change Count.lift (Price.vectorArithmetic Price.scalarFlops)
    (stmtCost (basis (Op := Operation)).body [n, k, 0, 0, 0]) ≤ _
  apply le_of_eq
  have per (i : ℕ) :
      (i + 1) * (2 * n + 1 + 2 * n) + (2 * n + (1 + n)) =
      (i + 1) * (2 * n) + (i + (1 + ((i + 1) * (2 * n) + (2 * n + (1 + n))))) := by
    ring
  simp [basis, advance, BatchedOperatorOp.matvec, SingletonOracle.column, MGS.factorColumn,
    MGS.sweepRoutine, MGS.sweep, MGS.reduce, MGS.normalize, MGS.normalizeGuard,
    stmtCost, useCost, testCost, Price.lift_one, Price.lift_test, map_sum, basisWork, per]
  simp [Has.inj, Price.vectorArithmetic, Has.proj, add_assoc]

end NLAlib.Krylov.Arnoldi.Certification
