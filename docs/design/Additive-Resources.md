# Additive resource measures on certified executions

This implements the agreed five steps for derived prices. The evaluator,
`ResourceModel`, `Specification` and the hypotheses of each existing algorithm
stay unchanged. No new execution rule or algorithm interface is required.

## Vocabulary and placement

| Object | Meaning | Existing objects |
| --- | --- | --- |
| `Ops.Algorithm.BoundedBy` | The same accepted run has the additional measured bound at a given size. | `Specification.Accepts` with a stronger postcondition |
| `Ops.Price` | A dimension-dependent price per operation or query. | A function into an additive commutative monoid, extended by `Count.lift` |
| `Ops.Price.traffic` | Logical read and write volumes, including tape input. | `BlockFn.inLens`, `win`, `outLens` |
| `Ops.Price.scalarFlops`, `blasFlops`, `gemmFlops` | Real scalar, vector and dense product conventions. | Scalar prices are parameters of the weighted versions. |

Use Mathlib's additive homomorphisms and product orders directly. Mathlib
has no corresponding NLAlib program semantics. NLAlib already supplies
`Count.original`, `original_stmtCost_instrument`, `Count.lift_mono` and
`exec_static`. The generic results live in Ops. Kernels and concrete
algorithm corollaries stay in their original topics.

## Proof and use

For a certificate and a monotone additive measurement, bound the actual
count by the certified budget or the static count of the fixed tree.
Use the original projection for local arithmetic, retaining the full
work, span, scratch, memory and correctness assertions. Instantiate on the
spectral and Krylov schedules. For Gaussian programs use the wrapper
budget and price the named draws separately. SVD prices remain parameters.
Shah's rounded four-operation count continues to exclude negation and roots.

Logical traffic counts one read or write per word of each operand, including
both roles of in-place operands. A byte price can reflect a storage format.
No locality, cache, concurrency, or interconnect behavior follows from these
counts. Peak live storage still follows allocation lifetimes. Branch budgets
may include operations from mutually exclusive arms, so the execution result
is an upper bound. For sharper branch reasoning use `stmtWeightedCost`.

## Checks

Exercise a product-valued measure, a zero price, a weighted vector operation,
in-place traffic, tape draws and bookkeeping erasure. Check all existing
resource equalities and their new execution corollaries at arbitrary sizes.
No numerical theorem, trusted declaration or rounding hypothesis changes.
