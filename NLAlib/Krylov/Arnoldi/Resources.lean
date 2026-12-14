/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Arnoldi.GMRES
public import NLAlib.Matrix.Factorizations.SpectralResources

/-!
# Arnoldi and minimum-residual resource bounds

The basis and its images are caller outputs for Arnoldi. GMRES allocates both
as temporary blocks. Local arithmetic excludes the hidden matrix applications.

## Main results

* `NLAlib.Krylov.Arnoldi.basis_resources` prices the full orthogonalization loop.
* `NLAlib.Krylov.Arnoldi.gmres_resources` includes the image solve and lift.
-/

@[expose] public section

namespace NLAlib.Krylov.Arnoldi

open Ops Ops.RealKernels SpectralKernels

local notation "Target" => DenseSpectralOracleOp
variable (sv : ℕ → ℕ → ℕ)

/-- Normalize once at initialization and once after each sweep. -/
def basisWork (n k : ℕ) : ℕ :=
  (2 * n + (1 + n)) + ∑ i ∈ Finset.range k,
    ((i + 1) * (2 * n + 1 + 2 * n) + (2 * n + (1 + n)))

/-- Two temporary scalars suffice independently of the iteration count. -/
theorem basis_resources (n k b v y : ℕ) :
    localWork sv (stmtCost (basis (Op := Target)).body [n, k, b, v, y]) = basisWork n k ∧
    stmtPeak (fun _ _ => 0) (basis (Op := Target)).body [n, k, b, v, y] = 2 := by
  have per (i : ℕ) :
      (i + 1) * (2 * n + 1 + 2 * n) + (2 * n + (1 + n)) =
      (i + 1) * (2 * n) + (i + (1 + ((i + 1) * (2 * n) + (2 * n + (1 + n))))) := by
    ring
  simp [basis, advance, BatchedOperatorOp.matvec, SingletonOracle.column, MGS.factorColumn,
    MGS.sweepRoutine, MGS.sweep, MGS.reduce, MGS.normalize, MGS.normalizeGuard,
    stmtCost, stmtPeak, useCost, testCost, price_one, price_test, map_sum, basisWork, per]
  simp [Has.inj, arithmeticPrice, add_assoc]

/-- Invert the image block and apply two matrix-vector products locally. -/
def gmresWork (n k : ℕ) : ℕ :=
  basisWork n k + inverseWork sv n k + gemmWork k n 1 + gemmWork n k 1

/-- The two inner workspaces are used at disjoint times. -/
def gmresSpace (n k : ℕ) : ℕ :=
  (k + 1) * n + k * n + k * n + k + max 2 (inverseSpace n k)

/-- Work and explicit workspace include the solve even for a deficient image. -/
theorem gmres_resources (n k b x : ℕ) :
    localWork sv (stmtCost gmres.body [n, k, b, x]) = gmresWork sv n k ∧
    stmtPeak (fun _ _ => 0) gmres.body [n, k, b, x] = gmresSpace n k := by
  simp [gmres, stmtCost, stmtPeak, useCost, gmresWork, gmresSpace, price_one,
    (basis_resources sv n k b 0 0).1, (basis_resources sv n k b 0 0).2,
    (pseudoinverse_resources sv n k 0 0).1, (pseudoinverse_resources sv n k 0 0).2,
    add_assoc]
  simp [Has.inj, arithmeticPrice]

end NLAlib.Krylov.Arnoldi
