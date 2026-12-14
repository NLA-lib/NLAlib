# Bounded stopping and work for restarted GMRES

The exact-arithmetic model in Krylov/LinearSystems reuses the cycle sequence of
GMRESRestart and the residual identity of GMRESArnoldi. Mathlib has no restarted
GMRES interface. The design uses its matrix, vector and Euclidean norm directly.

* GMRESRestartTest defines a single GMRES.storedResidual for the Givens statistic.
  For an invertible matrix the statistic equals the true residual norm even at
  breakdown. A zero starting residual gives a zero statistic. The grade test takes
  precedence, including at equality. The outcome of GMRES.restartRun records
  success or breakdown with a cycle count, or exhaustion of the supplied budget.
  A caller reads its iterate from gmresCycleIterate at that count.
* GMRESRestartCost defines GMRES.runLedger for the fixed-length schedule.
  Every cycle starts by forming a fresh residual. Each Arnoldi step adds one
  matrix-vector product. The schedule therefore charges one extra product per
  cycle, even for zero steps, but none for an empty run. Workspace is reserved
  once and reused, so a reservation with zero cycles can be positive.
* The stopping conclusions apply to the exact iterate, and the costs describe
  a schedule. The grade test is mathematical. An implementation that detects
  breakdown early may save work. A full Ops execution certificate would have
  to prove the detection mechanism and the implementation's actual counts.
  Rounded residual bounds remain in GMRESComputedDefects and ResidualTest.

The stopping and cost interfaces use the same cycle count. For a matrix over an
RCLike field with finite index type, the client-facing bounds include

```lean
(hA : IsUnit A) (h : restartRun A b x₀ k tol fuel = .converged c) :
  ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ k c)‖ ≤ tol
(runLedger k d c).matvecs = c * (k + 1)
```

The restarted iteration follows Saad and Schultz (1986, §3.2). We reuse the
library's Arnoldi and Givens identity for the residual. All cycle bounds apply
without assuming the stopping threshold is eventually reached.
