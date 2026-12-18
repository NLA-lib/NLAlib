# Standard models for batched programs

**Approved design.** The [batched access model](../../NLAlib/Matrix/Factorizations/DenseSpectralOracle.lean)
supports both supplied sketches and a [tape extension](../../NLAlib/Ops/Profiles/Sampling.lean).
The [BLAS family](../../NLAlib/Ops/Profiles/BlasBatches.lean) serves clients that need
only vector operations and batches.

## Decisions

| Decision | Recommendation | Effect |
| --- | --- | --- |
| Where do draws live? | Extend an existing access model with a named tape stream. | The same certificate can reuse the deterministic core. Distributional assumptions belong to the probability theorem. |
| How much does a draw cost? | Keep a symbolic per-word price. | Show the number of draws even when a cost convention excludes sampling from local arithmetic. |
| Which operations does each routine get? | Keep the smallest required signature and prove its specialization in the shared model. | A BLAS routine can reuse the model without assuming it calls SVD. |
| How do we extend a basis? | Link exact CGS2 at threshold zero into the batched Golub–Kahan driver. | Include all extension work and scratch. Dependent columns may become zero. Preserve the two dependent batches per round. |

## Scope

The public boundary is a real hidden matrix, packed input and output blocks,
and an optional read-only tape. Keep the exact routines, including their
current behavior on zero dimensions, breakdown and rank loss. Preserve the
existing rounded interfaces for their present consumers. The first linked
block Golub–Kahan implementation uses exact two-pass classical Gram–Schmidt
(CGS2) with threshold zero. Its bounds must include both passes of local
orthogonalization. A different rounded extension needs its own error analysis.

Keep the supplied-sketch code unchanged. Let an explicit tape wrapper call it. A Gaussian claim additionally
requires the tape law and disjoint windows for independent blocks.

## Existing objects and interfaces

| Object | Meaning and reuse |
| --- | --- |
| `Ops.RealKernels.denseSpectralOracle` | Existing exact dense spectral family with the three calls of `BatchedOperatorOp`. The catalog entry for local spectral kernels remains separate. |
| `Ops.RealKernels.Family.oracleModel` | The same hidden-matrix boundary for smaller local families such as scalar arithmetic and level-one BLAS. |
| `Ops.AccessModel.withSamples` | Extension of a model by `SampleOp`. Each draw reads the next word of the named stream and advances one position. Use the existing `BlockFn.draw`, `IsSample` and `sampleStream`. |
| `Ops.Inputs.Oracles.withSamples` | Lift a witness of hidden-input confinement through the extension. Its operation list is the old list mapped by `Sum.inl`. |
| `Ops.Routine.Domain.algorithmAt` | Assemble a checked program from a fixed routine, input layout, a routine judgment for every admissible interpreter, output implications and resource bounds. |
| `IsBasisExtension` | The existing support-aware block extension including zero columns. Preserve its representation, triangularity, span and orthogonality clauses. |

Use Mathlib's real matrices and finite indices directly. Search of Mathlib for
the Ops access, batched and basis extension interfaces found no corresponding
program definitions. All matrix identities are inherited from existing NLAlib
proofs. No alternate linear algebra vocabulary or trusted execution rules are
needed.

## Sampling interface

In `NLAlib/Ops/Profiles/Sampling.lean`, use the existing `NLAlib.Ops` namespace.
Here the extra operations use the existing cell format. The base model must
admit this format when a program uses a sample destination. Preserve every
base operation, query, cost, span, workspace and structural price. One tape
read writes one cell, has work and span equal to its price, and uses zero
primitive scratch. Use a single realization for the base and all draws.

```lean
variable {K Op Tst : Type} {r b : ℕ} {P : Problem K r b}
  (M : AccessModel Op Tst P) (price : ℕ)

def AccessModel.withSamples (base : AccessModel Op Tst P) (w : ℕ) :
    AccessModel (Op ⊕ SampleOp) Tst P

def Inputs.Oracles.withSamples {D : Inputs K r b}
    {L : AccessModel Op Tst D.problem} (O : D.Oracles L) (price : ℕ) :
    D.Oracles (L.withSamples price)

def sampleInclusion : Table Op (Op ⊕ SampleOp) Tst

theorem AccessModel.contracts_of_withSamples {d : Fin r → ℕ} {x : P.Input d}
    {I : Interp (Op ⊕ SampleOp) Tst K}
    (h : (M.withSamples price).contracts d x I) :
    M.contracts d x (I.link sampleInclusion)

theorem AccessModel.isSample_of_withSamples {d : Fin r → ℕ} {x : P.Input d}
    {I : Interp (Op ⊕ SampleOp) Tst K}
    (h : (M.withSamples price).contracts d x I) : IsSample I
```

The code blocks summarize the public types.
Use the existing `LowRank.Gaussian.includeCore` as the concrete specialization.
The contracts on the restricted interpreter feed
`RealKernels.Family.isBatchedOracle`, `SpectralKernels.exactLocal_of_contracts`
and `LowRank.Oracle.exactLocal_of_contracts`. Check the tape cursor against
`Gaussian.one_writes` and `Gaussian.two_writes`. Preserve the supplied cost
of a thin SVD. Keep local arithmetic, scratch, sample draws, forward columns,
adjoint columns and passes distinct.

## Certificates and clients

For each closed routine use a namespace with the following declaration shapes,
specializing sizes, block counts and resource parameters to that routine.

```lean
variable {Op : Type} {r b : ℕ} {P : Ops.Problem ℝ r b}
  (model : Ops.AccessModel Op Ops.CmpTst P)
  (specification : Ops.Specification Op Ops.CmpTst P)

-- Shape of the concrete certificate after supplying the inputs and prices.
#check Ops.Algorithm model specification
```

The problem owns the matrix as unstored data. Preconditioners in PCG are
separate actions. A caller-supplied sketch belongs to the input layout.
In a tape program it belongs to scratch and is generated inside the program.
[Manifest](../../NLAlib/Ops/Manifest.lean) provides
`Routine.Domain.algorithmOfMeets` and `Inputs.algorithmOfWp`. Each certificate
has a matching `Inputs.Oracles` declaration. The 49 inventory lines use
dimension-dependent prices and report manifest work, span and scratch.
They carry no positivity requirement on prices. A zero price does not
remove an instruction from the count. Closed arithmetic formulas are separate
results with their own price assumptions. The tape certificates hold on every
tape and make no unconditional probability claim.
A theorem about one interpreter, a conditional write, a routine judgment or
a static count needs the remaining execution obligations before publication
as a certified algorithm. Prove the actual output relation on each input,
including the factor product for low-rank methods. Use `Count.oracleCost` and
its monotonicity on execution counts. Keep the registered cost formulas and
workspace limits, including local work at zero query cost.

* In `LowRank/Structural`, use paired input and tape certificates for the
  supplied and Gaussian variants. Share layout proofs by block arity and
  factor shape. The routine bodies and probability results stay in this topic.
* In `Krylov/Arnoldi` specialize `basis_meets` at the library model. Use
  `basis_oracleCost` for the retained-image basis, also used in GMRES.
  Close the solver certificates beside the routines in `Krylov`, preserving
  fixed-step and stopping semantics separately.
* In `Ops/Examples/HutchBatches` and `Estimation/Trace` use the streaming trace program and the
  two-batch Hutch++ driver. Implement local operations with standard scalar,
  vector, index and tape primitives. Count the actual linked operations.
  The streaming estimator uses one pass per probe even though probe choices
  are nonadaptive. Hutch++ uses the first response to construct the second
  batch. Preserve both schedules.
* In `Krylov/GolubKahan/Band` link `OrthOp.extend` in `Oracle.solve` to
  `CGS2.cgs2ExtendRoutine` using `cgs2ExtendRoutine_meets_exact`. Reuse
  `Band.Certification.inputs` and charge the linked body through its manifest.
  Keep the native block calls intact. In namespace
  `NLAlib.Krylov.GolubKahan.Band.Oracle.CGS2` the count has the shape

```lean
theorem routine_oracleCost (stream m n b q u v g r s : ℕ) :
    Count.oracleCost (stmtCost (routine stream).body
      [m, n, b, q, u, v, g, r, s]) = (2 * q, q * b, q * b)
```

The extension runs once initially and twice per round. Use the costs at the
actual basis widths. Bound scratch by the peak of successive live allocations.
Keep the abstract extension driver for theorems parametrized by error.
Single-vector adapters use `SingletonOracle`, including the adjoint action.

## Publication and checks

Register the base family and its batch prices in `docs/ops-models.toml`.
The catalog records each model constructor and any sampling extension in application order. Use the standard
model registry and the compiled certificate type for Explorer badges.
Check paired calls on unequal widths, empty blocks, zero iterations, dependent
columns, singular projected systems, and both tape windows. Reject an attempt
to specialize a Gaussian theorem to an arbitrary fixed sketch. The shared
Ops layer owns only generic model and link facts. The algorithm topics own
the concrete programs, mathematical specifications and costs.
