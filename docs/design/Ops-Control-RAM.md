# Control, flat memory and RAM execution

To follow a complete numerical example, start with the bounded-format Cholesky theorem.
It specifies when the Ops routine returns a factor and bounds its residual. For a complete
machine reduction, start with strided copy, whose theorem relates both memories and counts
the instructions through halt. Pairwise summation illustrates how to use word-RAM addition
inside an Ops procedure. Its control and memory accesses execute in Ops.
[Cholesky theorem](../../NLAlib/Matrix/Factorizations/Cholesky/BinaryRange.lean) · [Copy reduction](../../NLAlib/Ops/RAM/CopyReduction.lean) · [Pairwise execution example](../../NLAlibTools/ControlRAMSmoke.lean)

After [setting up the checkout](../../CONTRIBUTING.md#setup), run the focused regressions from
the repository root. The Lean build checks the examples as it elaborates the two modules.

```sh
lake build --wfail NLAlibTools.ControlRAMSmoke NLAlibTools.RookPivotOpsSmoke
```

## Writing loops and procedures

An Ops control program can embed an existing statement, sequence programs, branch, run a
while loop, allocate scoped scratch, and call a named procedure. Procedures share the caller's
memory. Each call checks its argument counts and constructs a frame from the evaluated
dimensions and live buffer views. A while guard sees the memory from the preceding iteration.

`Control.Executes` records a finite return or fault. An infinite loop has neither derivation.
The executable `Control.run` also reports exhaustion if it reaches a supplied unfolding height.
`executes_while_of_decreasing` takes an invariant and a decreasing measure. For named recursion,
use induction on the call arguments with `Executes.invoke`. [Control semantics](../../NLAlib/Ops/Control/Procedures.lean)

`Control.program` unfolds a program into the existing Ops tree, with an abort at the frontier.
Launch the result with `Program.execBounded` to check the values, addresses, payload and work
covered by the chosen Ops configuration. `run_of_execBounded` transfers a successful launch
back to high-level control. Unfolding height measures control depth. Inlining can increase
code size, and introduces no runtime call stack in the generated tree. [Checked control](../../NLAlib/Ops/Control/Bounded.lean)

The recursive triangular example bisects the row range, solves the first half, then solves
the second. Its leaves perform forward substitution in column-major storage with an explicit
leading dimension. This implements the mathematical action of BLAS TRSV for a lower,
non-unit, untransposed matrix and a unit vector increment. LAPACK's TRTRS interface also
accepts multiple right-hand sides and reports singular diagonals through INFO. The public runner derives its logarithmic unfolding height from the row count. For distinct
live matrix and RHS buffers, the proof gives the standard rounded substitution trace under
the scalar model and a nonzero decoded diagonal. Only the lower triangle and RHS need to
be initialized. The matrix, padding, other buffers and tape cursor are preserved. The
regression exercises padded, offset systems in rational arithmetic. [Recursive routine](../../NLAlib/Matrix/Factorizations/TriangularSolve/Recursive.lean) · [Regression](../../NLAlibTools/ControlRAMSmoke.lean) · [LAPACK DTRTRS](https://netlib.org/lapack/double/dtrtrs.f)

## RAM contract and first reduction

The standalone word RAM has modular unsigned data arithmetic and checked unsigned addressing.
The exact-real RAM has word addresses, exact real arithmetic and comparisons, and a unit-cost
square root. In both models each instruction, including a branch or halt, costs one. A load
from an uninitialized word, an invalid successor program counter or a rejected arithmetic
operation faults in that instruction. Code and data occupy separate address spaces. The width
of the data in the word model equals its address width. The instruction set and costs are
specified in the library. [Machine semantics](../../NLAlib/Ops/RAM/Machine.lean) · [MIT word-RAM introduction](https://ocw.mit.edu/courses/6-006-introduction-to-algorithms-spring-2020/477c78e0af2df61fa205bcc6cb613ceb_MIT6_006S20_lec1.pdf) · [Erickson, van der Hoog and Miltzow](https://arxiv.org/pdf/1912.02278)

The first reduction covers the full rectangular strided pair copy. The source and target may use different data
types linked by an injective one-word encoding. Packing the buffers consecutively supplies
the initial memory relation, and the theorem preserves it after execution. The calling convention
places the bases, strides, word height, and column count in six address registers. The fixed
program contains 18 instructions. For an Ops view with `r` rows and `c` columns it executes
exactly `4 + c * (5 + 22 * r)` instructions including halt, at most twice the instrumented
Ops work. The address proof includes the intermediate products and sums. The frame covers
padding, unrelated buffers and unused cells, including disjoint views into a shared buffer.
Argument preparation and source admission precede routine entry. [Assembly and exact count](../../NLAlib/Ops/RAM/StridedCopy.lean) · [Memory placement and reduction](../../NLAlib/Ops/RAM/CopyReduction.lean)

## Bounded exponents

The bounded-binary backend uses the existing finite carrier, exponent limits and quantizer.
Every successful binary operation has a defined exact target within the finite range and
returns the specified rounding. Its error bound includes both relative error and half a
subnormal spacing. Division by zero, negative square root and out-of-range targets fault.
The scalar model accepts a certified nearest-integer selector. The first executable
word-RAM addition chooses nearest with ties toward positive infinity and a single zero.
For two finite operands, a subnormal exact sum is always representable. The addition theorem
covers cancellation into that range and proves that the sum is returned exactly.
Fixed point has its own carrier, scale, and rounding law in the library.
[Bounded-binary backend](../../NLAlib/Matrix/FinitePrecision/RAM.lean) · [Fixed-point arithmetic](../../NLAlib/Matrix/FinitePrecision/FixedPoint.lean)

### Word-RAM addition

For precision `p` and exponent span `s = emax − emin`, the signed coefficient of a word
is its value in units of the least subnormal. A bias of `2^(p+s)` lets the unsigned
machine hold this coefficient. The decoder rejects gaps between representable values.
The register code adds, checks the exact range, determines the spacing by halving the
magnitude, and rounds once. Both operand registers and the heap are preserved.
[Codec, numerical refinement and exact small sums](../../NLAlib/Matrix/FinitePrecision/WordAdd.lean)

The 28-instruction program executes at most `24 + 4s` instructions once both inputs
are in registers. A common address and data width `w ≥ max(5, p+s+3)` suffices.
For binary64 parameters this gives 2,101-bit words and at most 8,204 instructions.
This is a wide-accumulator implementation. A reduction on ordinary 64-bit words needs
a different alignment algorithm or multiword intermediates. The checked entry
`BinaryAdd.addEncoded` validates external codes and the width before routine entry.
The regression exhausts a small format and runs the existing pairwise summation procedure
using this checked addition. Indexing, loads, and control in that regression still execute
under Ops. [Assembly and instruction bound](../../NLAlib/Ops/RAM/BinaryAdd.lean) · [Execution tests](../../NLAlibTools/ControlRAMSmoke.lean)

## Index bounds in downstream certificates

A finite claim specifies the number of representable index values, the live payload and
the source instruction allowance separately from numerical precision. The same preflight
works for a single scalar type, typed pivots and mixed precision. At fixed dimensions
`Inputs.checkSize` checks both arms of each branch, legal bounded query results and all
intermediate address calculations against the actual declared slot lengths.
`Inputs.indexWidth?` searches candidate bit widths at fixed resource budgets and returns
the least width that passes this preflight within the cap. A rejected candidate may reflect an
invalid shape or an insufficient budget. The index bound describes the checked source program. For a complexity or accuracy claim,
choose the width as a function of the problem dimensions and charge each index instruction.
An algorithm can use several words for integer arithmetic. Their storage, loads, arithmetic
and stores then appear in the same bounds as any other computation. The instruction log
distinguishes index multiplication, index addition, operand resolution, primitive calls and
queries. It supports breakdowns by operation as well as a weighted total. In particular,
the scalar FLOP count alone omits the work to locate a matrix entry.

The public routine claim `Inputs.ExecutionGuarantees` provides abstract execution and
successful checked execution on the selected backend. The state carries the same cost,
memory and numerical postcondition, and every reached access is safe. Its `machineBounds`
theorem bounds the actual payload and the length of the instruction log, including index
arithmetic and control. For deterministic
legal-word backends the original primitive contracts suffice. The source bounds each
data-dependent index query locally. Sampled backends can use their original contracts
when their sampled streams and final cursor fit the machine. A numerical backend with
partial operations must still satisfy the primitive hypotheses for the claimed domain.
[Finite certificate API](../../NLAlib/Ops/FiniteCertificate.lean) · [Replay of branches and index queries](../../NLAlib/Ops/BoundedReplay.lean)

Vector addition has a closed admission theorem for length `n`. With exclusive index bound
`L`, the conditions are `max n 2 < L`, at least `3*n` payload units and at least `14*n+2`
instructions. The two additive constants reflect buffer handles and loop setup. The result
includes the stored vector at arbitrary inputs, including length zero. Strided row copying
admits padded buffers using bounds on the actual accessed endpoints.
[Vector addition](../../NLAlib/Ops/Examples/VectorSum.lean) · [Strided copy](../../NLAlib/Ops/Blas/BoundedStridedCopy.lean)

## Typed memory and mixed precision

A model supplies a family `V : StorageFormat → Type`. For example, it can assign
`Float32` to binary32 buffers, `Float` to binary64 buffers and `Fin (2 ^ w)` to unsigned
integer buffers. A buffer keeps one format through allocations, frames and aliases. The
format includes both its identity and byte width, so a binary16 buffer cannot stand in for a
bfloat16 buffer. A numerical model can also use exact real or abstract rounded carriers.

A primitive reads and returns tuples of blocks indexed by the signatures already in
`ResourceModel`. Its tape samples have a declared format too. The adapter checks each input
and constructs each output tag. `TypedMemory.run` checks initialized cells in caller buffers,
resolves abstract scratch from primitive and query signatures, and runs the ordinary bounded
executor. All uses of the resolved scratch must type-check, including uses through aliases and
untaken branches. A successful run recovers the original statement's execution, its log,
the resident formats and the bounded executor's payload and source-instruction guarantees.
[Typed execution](../../NLAlib/Ops/TypedMemory.lean) · [Scratch elaboration](../../NLAlib/Ops/ScratchFormat.lean)

The operation selects where rounding occurs. The executable example adds two binary64 inputs
either directly or by narrowing both operands to binary32, adding there and widening the
result. Its dot product widens each binary32 operand explicitly and accumulates in binary64.
For three terms, two widenings per term cost 12 work units, multiplication costs 15, addition
costs 9, and initialization costs 1. The two binary64 temporaries occupy 16 bytes. The prices
are model parameters. A physical instruction-count result requires a separate machine refinement.
The library's multiply-add tree allocates separate low- and high-format temporaries.
For binary32 inputs and a binary64 addend and output, its typed numerical theorem derives
successful execution and a mixed forward-error bound from the arithmetic laws and budgets.
The six live handles fit in three index bits, resident and scratch payload total 36 bytes,
and 27 unit instructions suffice.
[Mixed-precision execution](../../NLAlibTools/MixedPrecisionSmoke.lean) · [Typed multiply-add theorem](../../NLAlib/Ops/Examples/Mixed.lean)

### Integer pivot histories

`IntegerMemory.model` adds a checked dimension store and exact load to an existing typed
backend. Scalar arithmetic, comparisons and conversions retain their declared operands.
An unsigned store accepts only a representable dimension. The separate `IndexOp.toScalar`
operation takes a dimension into the numerical format using the backend's conversion rule and
its declared price. Spectral subdivision uses this conversion for the comparison against the
trace, then writes the selected rank as an unsigned integer.
[Dense numerical and integer formats](../../NLAlib/Ops/Profiles/DenseInteger.lean) · [Spectral subdivision](../../NLAlib/Eigensolvers/SpectralSubdivision/Typed.lean)

The LU launch uses the same width for index registers and stored pivot integers. Its
factorization records zero-based swap partners, replay consumes that history directly, and
export adds one for LAPACK's IPIV convention. The payload budget accounts for each resident
and scratch format at its declared byte width.
[Integer operations](../../NLAlib/Ops/IntegerMemory.lean) · [LU entry points](../../NLAlib/Matrix/Factorizations/LU/IntegerPivots.lean) · [Pivot execution](../../NLAlibTools/IntegerPivotSmoke.lean)

The imported DGETF2 and DGETRS routines use LAPACK’s signed Fortran INTEGER convention
for one-based pivot words. Their execution checks representability in the source integer
kind. The physical TRSM backend addresses triangular and right-hand-side entries through
caller-supplied column-major views with offsets and leading dimensions.
[Fortran execution and ABI](FortranTrial.md) · [TRSM on caller-owned views](../../NLAlibTools/Blas/TrsmCertificate.lean)

Partial, scaled, threshold, complete and rook LU use this layout. Complete and rook
pivoting return a row history and a column history. Each policy has its numerical
specification on the actual native output blocks. For partial pivoting, the theorem
identifies the unsigned value of every stored pivot with the swap partner in the proved
factorization. The factor-then-solve paths for partial and complete pivoting allocate
their histories internally. Pivoted Cholesky gives its Gram factor and diagonal pivot history
on positive semidefinite inputs. It uses a swap history and computes the full exact factor.
LAPACK’s DPSTRF reports a final permutation and supports tolerance-based rank termination.
[Typed LU factorization theorem](../../NLAlib/Matrix/Factorizations/LU/IntegerPivotCorrect.lean) · [Pivoted Cholesky](../../NLAlib/Matrix/Factorizations/Cholesky/IntegerPivots.lean)

For rounded partial pivoting, an unsigned swap partner denotes its exact mathematical
integer. The compatibility hypothesis covers the scalar instructions that occur in the
factorization. This gives triangular factors and a backward-error bound at the selected unit
roundoff without requiring the floating significand to represent the entire unsigned range.
[Rounded LU on native pivots](../../NLAlib/Matrix/Factorizations/LU/RoundedIntegerPivots.lean)

### Eigensolver workspaces

The shifted QR and SmallEig worklist stores a count followed by interval starts and
sizes. A pop from an empty stack or a push to a full one faults even when extra cells
are present in the backing buffer. The active-block gather in shifted QR copies the
selected complex submatrix, preserves all other cells and uses at most
`19 + d * (3 + 45 * d)` source instructions for a block of order `d`.
[Worklist operations](../../NLAlib/Eigensolvers/ShiftedQR/IntegerWorklist.lean) · [Active-block bounds](../../NLAlib/Eigensolvers/ShiftedQR/CheckedBlockCopy.lean)

Spectral bisection stores node sizes and leaf kinds in unsigned words. Its initialization
theorem identifies each stored size from the root order, the arena capacity and a successful
launch. Scalar precision does not enter that theorem. At an internal node the algorithm takes the
floor of a clamped scalar trace to choose a rank. Its dedicated `IdxTst.scalarFloor` query
uses the numerical backend’s conversion rule and price. The index width and the bound
at the query both constrain its result. The terminal-node and bottom-level
programs read these sizes alongside the scalar basis and eigenvalue buffers.
The dense entry point also runs the complete bisection tree with explicit numerical,
sampling and floor operations.
[Spectral bisection metadata](../../NLAlib/Eigensolvers/SpectralBisection/IntegerMetadata.lean)

A recorded QR sweep stores its acceptance flag and rotation planes in unsigned words and
the two complex coefficient inputs for each rotation in scalar words. The producer extracts
the inputs from the active work matrix before applying the rotation. A multishift run initializes
the log, records each sweep in shift order and marks the completed slot valid. Row and column replay
read the same planes and scalar pairs. The agreement theorem identifies this split layout
with the rotation product used in the numerical analysis.
[Recorded QR sweep](../../NLAlib/Eigensolvers/ShiftedQR/StableStep.lean) · [Split rotation log](../../NLAlib/Matrix/FinitePrecision/GivensTypedLog.lean)

### Full probabilistic Schur driver

The public Schur, SmallEig and shifted-QR certificates give finite-index execution for
their specified packed layouts. The probability proof currently observes a homogeneous
real-word store. An end-to-end version of that proof for split storage must relate these
parts of the full driver.

| Packed storage in the full driver | Fields represented separately in a typed implementation |
| --- | --- |
| Rotation log | Each slot holds a validity flag, then a plane and four numerical words per rotation. The typed multishift producer and replay already separate these fields. |
| Worklist registers | The driver reads the interval start and size from the first two words. The scan reuses that region for three real intermediates and writes a found flag and split index into the last two words. |
| Ritz-search and iteration registers | The Ritz search stores a start, half-length and exponent beside two numerical norms. The iteration stores a flag between numerical potential, radius and shift values. SmallEig also places a candidate mark beside its numerical threshold. |
| Parameter buffers | SmallEig uses words 8–11 for four integer parameters. Rounded decoupling uses words 8 and 9 for integer parameters followed by numerical net coordinates. The dense Schur parameter block contains these subviews. |
| Status outputs | Several full drivers test their 0/1 status words with numerical predicates. Their current specifications observe these words as scalars. |

[Worklist driver](../../NLAlib/Eigensolvers/ShiftedQR/RoundedSolve.lean) · [SmallEig parameters](../../NLAlib/Eigensolvers/SmallEig/Parameters.lean) · [Rounded decoupling parameters](../../NLAlib/Eigensolvers/ShiftedQR/RoundedDecouple.lean) · [Schur parameter layout](../../NLAlib/Eigensolvers/Schur/DenseParameters.lean)
