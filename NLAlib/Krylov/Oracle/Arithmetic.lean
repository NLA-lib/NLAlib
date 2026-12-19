/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.Certification
public import NLAlib.Krylov.Oracle.Work

/-!
# Arithmetic of certified Krylov programs

Each corollary adds an arithmetic bound to the accepted run with its original
work, span, storage and mathematical guarantee. Products with the hidden
matrix are accounted for separately.

## Main results

* `NLAlib.Krylov.OracleSolvers.Certification.gmres_arithmetic` includes the local SVD.
* `NLAlib.Krylov.OracleSolvers.Certification.lsqr_arithmetic` prices the short recurrence.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers.Certification

open Ops Ops.RealKernels SpectralKernels

variable (prices : SpectralPrices)

/-- The retained-image basis uses only scalar and level-one arithmetic locally. -/
theorem arnoldi_arithmetic (n k : ℕ) :
    (arnoldiAlgorithm prices).BoundedBy ![n, k]
      ((localWork prices.svdWork).comp Count.original) (Arnoldi.basisWork n k) := by
  apply Algorithm.boundedBy_original
  exact (Arnoldi.basis_resources prices.svdWork n k 0 0 0).1.le

/-- The projected solve is included, even for deficient images. -/
theorem gmres_arithmetic (n k : ℕ) :
    (gmresAlgorithm prices).BoundedBy ![n, k]
      ((localWork prices.svdWork).comp Count.original) (Arnoldi.gmresWork prices.svdWork n k) := by
  apply Algorithm.boundedBy_original
  exact (Arnoldi.gmres_resources prices.svdWork n k 0 0).1.le

/-- Arithmetic bound on the certified execution of `fom`. -/
theorem fom_arithmetic (n k : ℕ) :
    (fomAlgorithm prices).BoundedBy ![n, k]
      ((localWork prices.svdWork).comp Count.original)
      (Arnoldi.basisWork n k + inverseWork prices.svdWork k k + 2 * k * n * k + 4 * k * n
        + 2 * k * k) := by
  apply Algorithm.boundedBy_original
  exact (fom_localWork prices.svdWork n k 0 0).le

/-- Arithmetic bound on the certified execution of `blockCG`. -/
theorem blockCG_arithmetic (n l k : ℕ) :
    (blockCGAlgorithm prices).BoundedBy ![n, l, k]
      ((localWork prices.svdWork).comp Count.original)
      (1 + 2 * n * l ^ 2 + k * (2 * inverseWork prices.svdWork l l + 10 * n * l ^ 2 + 4 *
        l ^ 3 + 6 * n * l)) := by
  apply Algorithm.boundedBy_original
  exact (blockCG_localWork prices.svdWork n l k 0 0).le

/-- Arithmetic bound on the certified execution of `lsqr`. -/
theorem lsqr_arithmetic (m n k : ℕ) :
    (lsqrAlgorithm prices).BoundedBy ![m, n, k]
      ((localWork prices.svdWork).comp Count.original)
      (3 * (m + n) + 2 + k * (5 * m + 9 * n + 18)) := by
  apply Algorithm.boundedBy_original
  exact (lsqr_localWork prices.svdWork m n k 0 0).le

/-- Arithmetic bound on the certified execution of `lsmr`. -/
theorem lsmr_arithmetic (m n k : ℕ) :
    (lsmrAlgorithm prices).BoundedBy ![m, n, k]
      ((localWork prices.svdWork).comp Count.original)
      (3 * (m + n) + 3 + k * (5 * m + 11 * n + 31)) := by
  apply Algorithm.boundedBy_original
  exact (lsmr_localWork prices.svdWork m n k 0 0).le

/-- Arithmetic bound on the certified execution of `minres`. -/
theorem minres_arithmetic (n k : ℕ) :
    (minresAlgorithm prices).BoundedBy ![n, k]
      ((localWork prices.svdWork).comp Count.original)
      (3 * n + 1 + k * (17 * n + 24)) := by
  apply Algorithm.boundedBy_original
  exact (minres_localWork prices.svdWork n k 0 0).le

end NLAlib.Krylov.OracleSolvers.Certification
