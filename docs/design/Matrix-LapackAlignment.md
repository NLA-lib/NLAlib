# Dense routines and LAPACK alignment

The dense core already has column-major logical views, but factor representations, index
conventions and algorithm policies were not consistently related to LAPACK in the public
documentation. This pass adds alignment primitives and routine-level correspondence notes
(2026-12-01). Existing theorem domains, operation contracts, trusted-base declarations and
certificates remain intact. This is an additive alignment of interfaces and representations,
not a claim of binary compatibility or identical rounded words.

## Decisions and shared machinery

Use the existing `Ops.MatLayout`, column-major leading dimensions, rectangular operand views,
`EntryCodec`, `Routine.Meets`, scalar BLAS lowering and exact-index contracts. The earlier
`Ops-ProgramLogic.md` design decision D8 already selected this layout. No alternative matrix
descriptor, permutation decoder, arithmetic model or execution semantics is needed.

The core does not depend on LAPACK or introduce an external call. Correspondence docstrings
identify the actual Reference-LAPACK routine and distinguish agreement in mathematics,
storage and branch policy from a different instruction tree or finite-range behavior.

## Correspondence at a glance

| Library entrypoint or component | LAPACK reference | Scope of correspondence |
| --- | --- | --- |
| Partial-pivot LU | GETF2 / GETRF | First-maximum real pivot policy; square separate factors, zero guards and status differ |
| Complete-pivot LU | GETC2 | Related two-sided pivoting; tie selection and safe-minimum pivot replacement differ |
| Pivot-history export/replay | GETRF IPIV / LASWP | One-based exchange partners and replay action; not a native integer ABI or final permutation |
| Positive-definite Cholesky | POTF2 / POTRF | Same mathematical lower factor; triangle, workspace, error reporting and blocked algorithm differ |
| Diagonal-pivoted Cholesky | PSTRF | First diagonal maximum on exact PSD residuals; no tolerance truncation, numerical rank or final PIV |
| Unpivoted LDL | SYTRF / HETRF as related tasks | No Bunch--Kaufman selection or two-by-two blocks; nonzero Gaussian pivots remain required |
| Compact reflector representation | LARFG / GEQR2 / GEQRF | Implicit unit head, stored tail and complex coefficient; not a stored QR driver |
| Real reflector generator | DLARFG | Exact matrix/sign and zero-tail conventions; no safe-minimum scalar program or coefficient-formula claim |
| Existing Givens coefficients | LARTG as a related task | Different phase and zero-tail conventions; the rotation kernels accept their explicit coefficients |
| Stored Hessenberg reduction | GEHRD as a related task | Bottom-up Givens/log versus top-down compact Householder reduction |
| Stored CGS, MGS and CGS2 | GEQRF / GEQP3 as related tasks | Projection programs, not Householder storage or column-pivoted QR; CGS2 has its own threshold rule |
| Block Golub--Kahan | GEBRD as a related task | Sampled block Krylov basis/projection coefficients, not dense Householder bidiagonalization |
| BGS/Shah stopping and deflation | HSEQR / LAHQR / LAQR2/3 as related tasks | Different proved algorithms and error budgets; no transplanted local acceptance condition |

## Implementation scope

- `LU/PivotIndices.lean` exports the actual zero-based exchange-partner history as one-based
  indices, using bounded stored-index reads and exact index literals. History length and
  row-index range are independent, covering rectangular GETRF logs and general LASWP
  histories. The precision bound applies only to nonempty histories. The numerical factor
  and the interpretation of the old history are unchanged. `decodedPivotLog_unique` is
  generalized to independent history and row dimensions; `luPivotPermutation` remains the
  existing square swap-log interpretation. See the LU source
  correspondence sections for GETF2/GETRF versus GETC2 policy differences.
- `HouseholderCompact.lean` provides the implicit-unit-head vector and complex coefficient
  representation used by GEQR2/GEQRF. Its action and adjoint laws support later ORMQR/UNMQR
  implementations. Normalization bridges to the existing mathematical reflector. See
  `QR-LapackAlignment.md` for the real/complex generator differences; a compact representation
  is not a stored GEQRF implementation.
- `Cholesky/Strided.lean` adds a genuine scalar routine on a matrix view with leading
  dimension. It packs the logical square entries through `Ops.copyMatrixRoutine`, factors
  the packed scratch through `rightLookingInPlace`, then scatters the result back through
  the same view-copy routine. Caller padding is outside the output view and is preserved.
  The numerical postcondition is reused directly from `rightLookingSpec`; no weaker
  Cholesky predicate or successful-run premise is introduced.
- Existing Cholesky, LDL, triangular-solve and pivot routine docstrings identify POTRF,
  POTF2, PSTRF, SYTRF, TRTRS and the relevant BLAS operations only where appropriate.
  Their actual tolerance, singularity, triangle and pivot policies are stated explicitly.
- Eigensolver stopping and deflation are compared in `Eigensolvers-LapackAlignment.md`.
  BGS and Shah algorithms are preserved; LAPACK local deflation cannot be transplanted
  without new numerical and progress proofs.
- Stored Hessenberg, block Golub--Kahan, MGS, CGS2 extension and classical Gram--Schmidt
  entrypoints also carry direct correspondence notes. Bottom-up Givens reduction is not
  GEHRD's compact Householder tree; a sampled block Krylov construction is not GEBRD.
  The explicit-basis projection programs are not GEQRF or column-pivoted GEQP3. In
  particular CGS2's rounded relative-threshold comparison, including equality, is its own
  deflation rule rather than a LAPACK rank/status criterion.

## Strided Cholesky statement

The runtime routine has interface
`[n, ld] (A : update n × n every ld) → (A)` with scalar operations only.
For live valid views, `n ≤ ld`, exact scalar arithmetic and a positive-definite logical
input matrix, its routine judgment states the complete postcondition of
`rightLookingSpec M dec` on the logical packed input/output words. Thus it returns the
canonical Cholesky factor, its Gram identity, positive diagonal and actual upper-zero words,
preserving all padding and cells outside the declared view and releasing scratch.

This is deliberately a full-square input/output convenience interface. LAPACK POTRF takes
only one triangle as meaningful and preserves the opposite triangle; this adapter still
requires the full logical symmetric input and writes upper zeros. It also uses scoped
packing/residual scratch and has no INFO output. The adapter removes the leading-dimension
restriction without disguising the remaining triangle, workspace or failure-policy gaps.

Proofs use `copyMatrixRoutine_meets`, the existing packed Cholesky judgment,
`Store.readView_packedMatrix`, routine allocation/framing and the existing numerical
postcondition. Searched Mathlib and NLAlib: no existing strided Cholesky routine; the
rectangular copy and packed solver are reused rather than reproved.

## Consumers and validation

The view routine supports Cholesky of padded matrices and square windows in parent buffers.
The exported histories support callers of LASWP-like replay and external LAPACK indexing.
Compact reflectors support the forthcoming packed QR driver and Q application routines.
Existing public names, input domains and certified work polynomials are unchanged.

Compile edited modules serially under `scripts/ops/lean_gated.sh`, run the source rules,
reference and notation checks, regenerate only the normal module import list for added files,
then run the complete stage check without exclusions. Exercise actual view programs on
padded/offset windows and verify sentinels; inspect exceptional and empty cases independently.

## Recorded validation (2026-12-01)

The complete stock `scripts/stage_check.sh` passed with exit 0 under
`scripts/ops/lean_gated.sh`, without exclusions. The strict build covered 1,820 proved
modules (5,540 jobs), with zero compiler warnings. The axiom audit checked 63,214
declarations with zero violations; all fourteen environment linters passed. Kernel replay
checked 63,432 constants across 1,843 modules with zero violations. Replay fixtures,
Ops certificate and trusted-base checks, reference checks, 127 Python tests, fourteen
notation tests, constants and all 56,595 docstring math spans passed. The 106-rule source
check reported zero new errors, with 73 existing baseline entries and advisory warnings
retained; neither the checks nor their baselines were changed.

Sixteen persistent execution guards cover the actual index-only exporter and Cholesky
view adapter, including rectangular histories, maximal partners, generic swap histories,
offset/padded windows, uninitialized padding, preserved source/sentinels/shape/tape and
empty inputs. A source comparison found 43 existing modules unchanged outside comments;
the remaining existing module generalizes only the pivot-log uniqueness lemma. Existing
numerical routine trees and certificate scopes are unchanged.

The companion explorer branch built successfully against the extracted working-tree data,
enriched by the existing `scripts/explore_metadata.py` procedure: 171 authored pages and
19,752 library records. The four new entrypoint pages have verified definition bodies and
module correspondence notes. Source fingerprints were checked, and the preview has no
invented commit attribution or base-revision links for unpublished definitions. This is a
local preview; explorer publication follows merging the core and website changes.
