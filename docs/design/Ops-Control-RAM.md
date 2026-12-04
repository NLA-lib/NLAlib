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
