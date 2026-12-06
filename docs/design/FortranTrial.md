# Fixed-form Fortran routine trial

The trial is a tool under `NLAlibTools.Fortran`. It constructs existing
`NLAlib.Ops.Routine` values and adds no primitive to the trusted Ops base.
The sources are pinned DTRTRS and DGETF2 from Reference LAPACK 3.12.1. A third
example starts from a program authored in Lean with signed integer inputs and an output.

`Expr` retains source expressions, `Code` describes assignments, conditional
branches, calls, counted loops and returns, and `Procedure` carries the Fortran
declarations required at the ABI. The importer resolves Fortran syntax and types.
The frontend parser and its conversion into these declarations are trusted.
`Procedure.routine` lowers the structured input. It uses separate call and
test tags for expressions and external operations, an explicit output operand for
assignments, scalar scratch for local variables and a running flag, and the
Ops bounded iteration semantics. Machine integers are signed scalar values.
The count of a one-based positive-step loop is evaluated once on entry; the
interface admits representable loop arithmetic for the selected integer kind.
Matrix arguments occupy caller-provided storage spans in column-major order;
the caller supplies their capacities as natural Ops dimensions independent of
the signed Fortran arguments. The profile requires separate argument buffers.
It makes no claim about resource use, floating-point accuracy or arbitrary
compiled binaries.

The exporter traverses an existing Ops tree under a separately supplied
Fortran interface. It checks that the tree can be regenerated with exactly its
operand bindings and statement structure; compatibility of the functional Ops
ports is a Lean equality. The theorem `lower_of_recover` gives the
soundness statement for a successful reconstruction.

```lean
recover i r = .ok c → i.scoped (c.lower i i.depth) = r.body
```

These operations live in `NLAlibTools/Fortran/Basic.lean`. The emitted declarations
for pinned sources live in `Dtrtrs.lean` and `Dgetf2.lean` and the reverse printer in `Export.lean`.
The tools use NLAlib's existing memory, offsets, allocation, bounded loops and
conditional execution directly. Future LAPACK paths require additional certified
operations, external contracts and source coverage. No library-wide public
interface or numerical certificate is proposed by the trial.


`Execution.lean` gives the scalar interpretation and the concrete
`dtrtrs_singular_trial` theorem for the generated Ops body. Every interpretation
of external calls yields a memory with just INFO changed to three on a specified
padded matrix, with no right-hand sides. This includes an interpretation that
fails on every external call. In `Scan.lean`, `dtrtrs_contains_scan` identifies the
generated IF/DO subtree. For every one-based first zero `k` within its loop bound,
`diagonal_scan_first_zero` shows that this subtree changes just INFO and the
internal return flag under hypotheses on each visited scalar, index and flag
operation. `Singular.lean` discharges the hypotheses by reading the caller’s actual
cells at `aOff + j*lda + j` for zero-based j, then proves `dtrtrs_singular` for the
entire generated routine. Its `DtrtrsCall` bundles the flags, dimensions, matrix
buffers and offsets of the canonical ten-buffer caller frame. Given valid
non-unit flags, sufficient leading dimensions, a representable loop bound and a
first zero at k, every external handler yields the original memory with only
INFO set to k. A universal source-to-Ops simulation and a solver specification
for successful calls remain open.

Further consumers include the recursive and blocked LU routines. Extending the subset requires another lowering rule for
each new source construct and an explicit interpretation or contract for each
new primitive. See the [tool README](../../tools/fortran/README.md) for the
supported input language, regeneration commands and differential tests.

## Unblocked LU extension

The second source is the pinned rectangular partial-pivoted LU kernel DGETF2.
Its pivot log is a one-based INTEGER assumed-size vector. Its packed matrix is
a caller-owned DOUBLE PRECISION array with column stride LDA. Indexed writes carry
the target base, subscript expressions and new value. Array-element actuals of
BLAS calls retain their bases and subscripts for sequence association. BLAS
operates through these strided views, including views sharing one backing buffer.
IDAMAX and DLAMCH are external functions. Integer addition/subtraction, real
division, ABS, MIN and signed comparisons are explicit in the expression tree.
The specialized execution in `LuPhysical.lean` takes distinct external functions
for IDAMAX and DLAMCH, independently of the elementary arithmetic and subroutine
effects. Its finite-rational physical backend checks cell bounds, positive
strides and disjoint footprints before strided writes. The whole-kernel examples
and the theorem about the generated first iteration have different quantifiers.
Rounded LU and a complete factorization certificate are later work.

### Exact first iteration of DGETF2

The theorem `NLAlib.Fortran.Lu.first_iteration` concerns the entire first outer
DO body, beginning with the native setter for J. A first-match traversal of the
generated Ops routine finds that expression by definitional equality
(`generated_round` in `LuBody.lean`). The entry state is taken just after
argument validation, the quick-return checks, allocation of scalar locals and
the call to DLAMCH('S'). The nonempty matrix has `m+1` rows and `n+1` columns,
a caller-supplied leading dimension, and separate backing buffers for A and
IPIV, each with its own offset. Inputs are finite exact rationals. Dimensions
and index arithmetic are bounded by the source integer kind.

At INFO=0 the selected zero-based row `p` maximizes the absolute first-column
value, with strict inequality for every earlier row. IPIV(1) receives `p+1`.
A zero pivot implies that the entire first column is zero. The iteration leaves
A unchanged, records INFO=1 and still follows the source guard for DGER. On a
nonzero pivot, let B be A with row zero and row p exchanged. The output keeps
the top row of B, places B(i,0)/B(0,0) in the rest of column zero, and writes
B(i,j) − (B(i,0)/B(0,0)) B(0,j) in the trailing rectangle. Both the reciprocal
DSCAL branch and each scalar division in the small-pivot branch lead to that
formula in exact arithmetic. The original control flow distinguishes the paths.

`LuMatrix.lean` gives the first-maximum, swap, scale, prefix and rank-one
formulas for arbitrary rectangles. The square Ops LU implementation supplied
the shape of the first-maximum specification; the packed rectangular update
uses Mathlib matrices directly. `LuPrimitives.lean` gives the exact physical
operand contracts at the single native calls and tests. `LuIteration.lean`
composes them, proving the scalar-loop invariant by induction. The final
statement equates entire physical memories. The position, capacities, row
padding, unused arguments and later IPIV entries keep their starting values.
The caller may use a different BLAS if it discharges the same single-operation
contracts. Full LU correctness, a rounded backward-error bound and compiler
correspondence remain separate milestones.

The concrete scalar and subscript bridges are in `LuScalar.lean`,
`LuDivision.lean` and `LuSave.lean`. `LuStorage.lean` proves the active
entry, offset, padding and single-word update lemmas. `LuPivot.lean` proves
first-maximum selection for the executable positive-stride IDAMAX binding.
The caller-facing `first_iteration_of_blas` in `LuFirstStep.lean` uses these
bridges and assumes a first-maximum query law for any IDAMAX binding, plus
the explicit external-call obligations of `FirstBlas` in `LuBlas.lean` for
DSWAP, DSCAL and DGER. The executable reference query satisfies the first law.

`firstBlas_viewCalls` in `LuRealization.lean` gives a constructive joint
realization of those three physical memory-result contracts. For every valid
layout, a single function works for every fully initialized rational matrix
and admissible local state on that layout. Its simple implementation snapshots
the active rectangle for each supported call, computes that BLAS operation's
action, and overlays the result while retaining padding and guard cells. The
contract concerns returned memory. The separately executable positive-stride
BLAS loop implementations in `LuPhysical.lean` have their own concrete full-run
examples. A general proof for those loop implementations, optimized backends
and operational read or write traces remains open.

## Rounded unblocked LU

The rounded trial interprets both occurrences of Fortran division and the BLAS scalar
operations on finite stored rationals. It targets the whole generated rectangular DGETF2
loop. At a zero-based diagonal index `k`, the matrix holds completed lower columns and
upper rows, together with the active Schur rectangle. The pivot exchange acts on all
columns. Each stage charges a local column or trailing-entry residual to the affected
cell. Subsequent exchanges carry previous charges with the corresponding rows. At
`min(M,N)` the active rectangle is empty and the prefix product is the ordinary matrix
product of the factors decoded from the returned packed storage.

`LuRoundedMatrix` and `LuRoundedResidual` use zero-based diagonal indices
`k < d = min(M,N)`. Let `B` denote the active matrix after exchanging rows,
`p` the computed pivot, `c` an entry below it, and `l` its stored multiplier.
Write `u ≥ 0` for the relative-error parameter and `e = 2u + u²`.
The standard relative-error hypothesis on a computed result `y` of an exact
arithmetic expression `x` is `|y − x| ≤ u |x|`. A nonzero pivot with
`|p| < SFMIN` gives `|p l − c| ≤ u |c|`. The other path gives
`|p l − c| ≤ e |c|` and evaluates the rounded `1/p` once. The local DGER
bound on `B[i,j]` with pivot-row entry `r` is
`u |B[i,j]| + e |l r|`. Both a separately rounded multiply and subtract and
a fused rounded update satisfy this contract under their respective local
standard-model hypotheses. For a zero pivot the entire remaining pivot
column is zero. DGER still follows the source control flow.

Let `Q` apply the returned one-based pivot log in chronological order and
let `L` and `U` be the rectangular factors read from the final packed array.
The componentwise error `|Q A − L U|` is bounded by the sum of those local
charges, each earlier charge transported through every later row exchange.
A simpler bound takes any `G ≥ 0` bounding all entries of the active Schur
rectangles at the starts of the computed stages. Every entry of `|Q A − L U|`
is then bounded by `d [u + e (1 + e)] G`. The bounds use the intermediate
states through their local operands or through `G`. The factor extraction,
permutation and final `INFO` use the returned physical words.

The caller supplies a valid separate-buffer ABI with representable signed
indices including loop-exit values, the initial matrix and potentially unset
pivot words. The exact-on-finite-input tests, copies, row swaps and first-maximum
selection determine the branch and pivot path on *computed* values. The
environment supplies a positive `DLAMCH('S')`. Rounded finite numbers are
modeled as rationals. A concrete floating-point backend must realize these
memory actions and meet the stated local scalar error laws on every executed
operand. The positivity of `SFMIN` alone does not ensure that arithmetic stays
in this range. Source parsing, compiler behavior, optimizations, IEEE exception
and subnormal behavior, and the correspondence to a vendor BLAS binary remain
separate from the Lean result.

`LuRoundedExample` runs the complete generated program with actual-stride BLAS
workers on a three-by-two matrix. Values are rounded to the nearest eighth.
The shared reciprocal is `3/8`, and the later scalar division stores `−7/8`.
The second pivot exchange moves a previously stored multiplier. Each arithmetic
operation in the example satisfies the specified bounds at `u = 1/8`.

For an a priori upper bound, take any `H ≥ 0` bounding all magnitudes in the
original input and write `c = u + e (1 + e)`. Each active entry at the start
of stage `j` has magnitude at most `H (2 + e + c)^j`. The resulting conservative
per-entry factorization bound is `d c H (2 + e + c)^max(d−1,0)`. Its right-hand
side uses only the input-size and input-magnitude bounds and unit roundoff.
The same actual-operation range hypothesis still applies. At zero unit roundoff
the bounds specialize to exact factorization.

## Solving from the packed factors

The solve trial connects the complete rounded square DGETF2 to the pinned DGETRS.
The caller reads INFO from the completed factorization. On success it passes both original
backing arrays for the packed coefficients and IPIV directly to DGETRS, retaining their
base offsets. The DGETRS result fixes B, the entire memory frame, and solve INFO. Checks
of the pinned source retain its own argument validation and its return on zero N or NRHS.
The wrapper stops after a nonzero factorization status. DGETRS itself examines
neither the diagonal nor a prior factorization status.

The importer emits DLASWP as a LAPACK helper, and DTRSM as a BLAS operation. A linked
call binds the RHS and pivot vector at their supplied physical addresses, executes the
standalone, source-generated DLASWP, and propagates the returned RHS buffer. Its actual
Fortran includes strided signed DO, a 32-column block loop, and a final partial strip.
The signed loop evaluates its three bounds once, including when the body can change an
operand. A zero step is rejected. The entry/start and exit indices must fit the
32-bit source profile. The integer range descriptor is internal to the Ops lowering.

The normal branch first permutes B, solves with unit lower L, then solves with non-unit
upper U. Both real transpose flags solve with transposed U then transposed L, before the
row swaps are undone. Each DTRSM call receives an independent, operand-specific domain
and triangular residual allowance. Forward substitution, backward substitution and a
change in implementation order can be distinguished by that backend contract. The model
can specialize it to the standard arithmetic trace and its gamma factor under the stated
range conditions. A fixed-layout exact triangular action witnesses the zero-error case.

For the normal branch write E = QA − LU, Y for the intermediate RHS, and X for the final
RHS. Then Q(B − AX) = (QB − LY) + L(Y − UX) − EX. The transpose branch has the
corresponding identity before the final inverse permutation. The allowance for E comes
from the full generated DGETF2 result on the caller's original A. Componentwise products
with the factors, intermediate RHS, and final X retain the dependence on the particular
solve. The certificate concerns the composition of two distinct reference routines, with
DGETRS INFO initialized by its own source. The driver DGESV uses blocked DGETRF upstream.

The per-column standard substitution specialization uses coefficient
`(1 − v)^(-n) − 1` for solve unit roundoff v in [0,1). The triangular backend and the
factorization may have different unit roundoffs. The exact triangular realization reads
the selected triangular entries from the physical packed matrix and synthesizes the
implicit unit diagonal. It gathers each current RHS and writes only its active output
view. The helper's generic row-permutation theorem covers nonempty valid pivot subranges
and arbitrary signed strides with representable loop intermediates. Its zero-increment
theorem needs no pivot reads. Compiled tests also check empty pivot subranges.

### An executable triangular BLAS implementation

The four DGETRS call sites share a scalar substitution loop. For each RHS column the
loop visits rows in forward or reverse elimination order. It starts each row with its
original RHS word, subtracts a separately rounded product with each previously computed
solution word, and divides by the diagonal for the two non-unit cases. The physical
interpreter reads the corresponding coefficient and RHS addresses directly. For unit
lower factors it uses the strict lower triangle, including in transpose mode.

The proof relates each successive physical write to the scalar row recurrence, then
applies the existing componentwise triangular-substitution bound to that recurrence.
The factor-and-solve theorem instantiates both DTRSM calls with this implementation.
Its arithmetic precondition describes the multiply, subtract and divide operands reached
on the selected solve branch. Other qualifying BLAS implementations can still use the
independent per-call contracts.

The reusable loop in `NLAlibTools/Blas/Trsm.lean` accepts scalar and word types, a scalar
machine, a word codec, and separate slot, offset and leading dimension for each operand.
The Fortran adapter in `TrsmMemory.lean` checks the generated left-sided, alpha-one ABI
and uses that loop with the current call's physical memory. The caller theorem fixes
the DGETF2 search and BLAS implementations as well. A direct executable entry accepts
only the original layouts, previous status words, tape, and primitive arithmetic.

In the concrete three-by-three example the first two pivots exchange rows 1 and 2,
then rows 2 and 3. Two RHS columns occupy offsets 2–4 and 7–9 of a buffer with stride
five. Both original and transposed solves satisfy the end-to-end bound after rounding
every triangular scalar operation to the nearest eighth. Relative accuracy is checked on
these operands at solve unit roundoff one third and factorization unit roundoff one eighth.
The fixture reads the residual back from the overwritten words of the original RHS buffer.

### Applying the triangular solve from another caller

The reusable BLAS results take an ordinary Ops memory, two strided views, and the
four-mode substitution kernel. A caller supplies its input representation and a codec
that reads its own scalar encoding at the actual address. A and B may share a backing
buffer when the stored coefficient cells are disjoint from every RHS destination.
Unused triangular cells and implicit unit diagonal cells need no data. With no RHS
columns, the factor needs no initialized cells.

Both numerical theorems identify the full result as the original memory with the active
RHS words replaced by the computed matrix X. The exact theorem gives T X = B for exact
rational multiply, subtract and divide. The standard-model theorem gives
|B − T X| ≤ ((1 − u)^(-n) − 1) |T| |X| entrywise, assuming the primitive errors on
the executed arithmetic and 0 ≤ u < 1. Non-unit solves require a nonzero diagonal
when a RHS is present. T is the selected triangle in its effective orientation.
DGETRS instantiates the same physical and numerical results for its own slots and
source flag tuples. The kernel runs directly on Ops memory and composes through its
returned-memory equality.

## Recursive DGETRF2 panel and Schur correction

The recursive branch factors the first p columns and applies its pivots to the remaining
columns before the two consecutive BLAS calls. The pinned fragment importer selects these
siblings and the two preceding dimension assignments from the parsed Fortran. The Lean
binder interprets all dimension expressions and one-based array designators. Each BLAS
implementation receives its own views into the same original array. This trial begins
immediately before DTRSM and ends after DGEMM.

The triangular kernel already supplies a physical write image and a substitution residual.
The scalar Ops correction packs its two factors before writing the destination. Its local
scratch proof exposes the physical destination-only frame even when all external handles
coincide. The specialized GEMM wrapper handles the zero-dimension BLAS quick return.
Its arithmetic result charges the scalar dot loop and final subtraction separately.
The source-level certificate passes the computed horizontal panel into this second result.
It recovers both block equations at zero roundoff and frames all padding and outside cells.
The returned matrices can serve as the represented inputs to a later recursive call.
