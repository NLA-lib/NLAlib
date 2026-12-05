# Fixed-form Fortran and NLAlib routines

The importer reads the pinned LAPACK `DTRTRS`, `DGETF2`, `DGETRS`, and `DLASWP` and generates their typed Lean procedures. The exporter can also start from
`signFlag`, a routine authored directly in Ops that writes −1 or 1 according to the sign of
its integer input. Both paths use the same Fortran declarations and operation vocabulary.

## Reproduce the trial

Run from the repository root with the project's Lean toolchain, Python 3.11+ and GNU Fortran.
Install the parser in a Python virtual environment and use its interpreter for the commands below.

```sh
python -m pip install -r tools/fortran/requirements.txt
python tools/fortran/import_fortran.py tools/fortran/fixtures/dtrtrs.f \
  --lean NLAlibTools/Fortran/Dtrtrs.lean --manifest tools/fortran/fixtures/dtrtrs.json
python tools/fortran/import_fortran.py tools/fortran/fixtures/dgetf2.f \
  --lean NLAlibTools/Fortran/Dgetf2.lean --manifest tools/fortran/fixtures/dgetf2.json
python tools/fortran/test_import.py
lake build NLAlibTools.Fortran.Dtrtrs NLAlibTools.Fortran.Dgetf2 NLAlibTools.Fortran.Export
lake env lean --run tools/fortran/export.lean DTRTRS /tmp/dtrtrs-export.f
lake env lean --run tools/fortran/export.lean DGETF2 /tmp/dgetf2-export.f
lake env lean --run tools/fortran/export.lean SIGNFLAG /tmp/signflag-export.f
lake build --wfail NLAlibTools.Fortran.TrsmRoundedRun
python tools/fortran/tests/roundtrip.py
```

The final command builds temporary Lean modules that re-import each emitted file, then asks
Lean to check equality with the original Ops routine. It also compiles both sources of
`DTRTRS` with the same instrumented dependencies and checks the resulting traces, `INFO`,
active matrix entries and padding. The `DTRSM` test double writes a recognizable value to
each active right-hand-side cell so a change to which routine calls it or which region it
receives is visible. The separate `SIGNFLAG` driver tests the negative, zero and positive
cases. The driver also removes the singular-diagonal return in a scratch copy and
checks that both Lean's equality test and the compiled trace expose that change.
For `DGETF2`, 15 native cases compare every byte of packed matrix and pivot storage,
`INFO` and the ordered dependency calls. They cover tall and wide matrices, ties,
a row interchange after the first column, zero pivots and continuation after a singular
column, subnormal inputs, the safe-minimum threshold itself, empty shapes, padded storage
and invalid scalar arguments. Decreasing the DSWAP length from N to one in a scratch copy
fails both the Lean equality check and the native LU reconstruction. The driver reconstructs the active rectangular factors
and checks them against the input after the recorded row swaps. Both source versions
link to the same instrumented arithmetic operations in `tests/lu_dependencies.f90`.
Use `--compiler /path/to/gfortran` to select a compiler for the round-trip driver.

## What is represented

The Python frontend walks the fparser2 fixed-form grammar tree. It checks explicit
declarations and types, resolves array subscripts, classifies function references and
calls, and builds the `Expr`, `Code` and `Procedure` values in the generated module.
`Procedure.routine` lowers them to an `Ops.Routine`. The exporter receives a routine,
its Fortran interface and a Lean equality tying that interface to the actual Ops ports.
It decodes the executable tree and checks equality after rebuilding the operands, guards,
allocation scopes and statements. Its output is canonical fixed-form Fortran.

The accepted source profile is a single subroutine in ASCII, with statements in columns
7–72, fixed-form continuation lines and explicitly declared data. It covers assignments,
structured conditions, one-line conditions, `RETURN`, and signed counted `DO` loops. The lower and upper
bounds and step are evaluated on entry. A labeled loop ends at `CONTINUE`.
Scalars are signed default integers, logicals, single characters and double precision.
Double-precision literals use a `D` exponent. Matrix arguments are rank-two
double-precision arrays shaped like `A(LDA,*)`. Integer pivot vectors can use `IPIV(*)`. Indexed assignments update one entry in place. The leading dimension remains a read-only
scalar throughout the routine. Character assignment requires matching length one.
Named scalar constants have literal initializers. The importer rejects statements,
types, expressions and calls outside its supported subset and reports the source location.

`DTRTRS` needs four bindings. `MAX` is an integer intrinsic. `LSAME` compares flags.
`XERBLA` observes the argument error, and `DTRSM` takes the declared matrix arguments and
updates the right-hand side in place. Its computation belongs to the supplied backend.
The proof domain for a native run with the pilot integer profile requires 32-bit signed
values and representable arithmetic, including any post-loop index. The Ops caller
supplies capacities and base offsets for matrix storage. Matching a concrete run also
requires the ABI's separation assumptions, representable accessed addresses, enough
storage for those accesses, and matching external behavior.

## Evidence and scope

The fixture directory contains the upstream source and license for Reference LAPACK
v3.12.1 at commit `6ec7f2bc4ecf4c4a93496aa2fa519575bc0e39ca`. The generated manifest
records input/output hashes, parser and adapter versions, classified dependencies,
physical statement spans and paths into the generated control tree. An independent coverage
check requires each executable source line to appear in an individually parsed statement.
This catches parser error recovery that can otherwise discard a malformed labeled loop. A changed input
does not inherit the fixture's upstream identity.

The bounded execution example in `NLAlibTools/Fortran/Execution.lean` represents finite
double values as rationals for comparison, implements the pinned zero and one literals,
and uses ASCII flag comparison. This interpretation is sufficient for the exercised
singular path. Additional imported literal tokens require a corresponding interpretation. `dtrtrs_singular_trial`
evaluates the entire generated routine on a padded three-by-three matrix whose third diagonal
entry is zero, with zero right-hand sides and any external subroutine implementation. It returns
`INFO = 3` and preserves every other memory cell.

The whole-routine theorem `dtrtrs_singular` in `NLAlibTools/Fortran/Singular.lean`
starts with ten separate argument buffers in ABI order. Scalars use offset zero,
and both array offsets, both physical buffers, initial INFO and the tape position
are arbitrary. The triangle and transpose flags must be valid and DIAG must
denote non-unit under ASCII LSAME. For positive N in the 32-bit bound, nonnegative
NRHS and both leading dimensions at least N, a first finite zero diagonal at k
makes the routine return the original memory with exactly INFO set to k. Only
the diagonal prefix through k must be initialized. The proof instantiates
`diagonal_scan_first_zero` from the caller's cells and composes all argument
checks, local allocations and the return path. Every external handler yields this
result, including one that fails on every invocation, so the path calls neither
XERBLA nor DTRSM.

The source reader and its Python AST adapter are trusted. The Lean recovery theorem checks
the decoder against the Ops tree. Re-import equality tests the two concrete translations.
A native execution comparison covers the specified driver cases. An exact triangular-solve
theorem would additionally need a mathematical `DTRSM` contract and a backend that satisfies
it. A rounded solve guarantee would need numerical error and range assumptions. The LU conversion retains nested `IDAMAX` and `DLAMCH` queries, `DSWAP`, `DSCAL` and `DGER` calls, integer index arithmetic, and both scalar-division and reciprocal-scaling branches. BLAS arguments that start at a matrix element carry its base, row, column, leading dimension and the source increment where applicable. Callers supply conforming disjoint update footprints as required by each operation. The reference trials use separate backing buffers for top-level dummy arguments. `IPIV` has an update port because unsuccessful or empty calls leave it untouched and valid calls only write a prefix; its old pivot cells need no initial values. See the [trial design](../../docs/design/FortranTrial.md) for the model boundary.

## Exact LU execution

`NLAlibTools/Fortran/LuPhysical.lean` supplies a concrete, exact rational interpretation
of the two external functions and the three BLAS updates used on valid LU inputs. It
resolves the subscripted actuals to physical addresses with column stride LDA, validates
the backing footprints and preserves cells outside the updated views. DSWAP and DGER can
receive disjoint regions of a common matrix. Its positive-stride implementation of IDAMAX
chooses the first absolute maximum. Two kernel-checked examples run the entire generated
routine on offset, padded 2×2 matrices and initially unset pivot storage. Both exchange
the input rows. One scales by a reciprocal; the other executes the explicit scalar
division loop because the pivot falls below the supplied positive threshold. Each result
specifies the complete final memory, including the pivot log and unchanged padding.

The finite-rational model uses exact multiplication and division. The compiled differential
cases use the host's binary64 arithmetic and the GNU Fortran test backend. Neither establishes
a general floating-point backward-error bound. The general first-iteration theorem accepts any
IDAMAX binding that returns the earliest maximum magnitude, plus exact memory-action
contracts for DSWAP, DSCAL and DGER on their actual strided views. It derives the
scalar address, index and loop behavior from the physical inputs. The implemented
pivot search satisfies its law for every readable positive-stride first column.
The three mutating laws have a joint mathematical realization at each valid layout,
for all active matrices. That realization specifies exact memory outcomes for the
first-iteration calls. The separate physical backend exercises the primitive loops
directly in the two complete examples. [Trial design and theorem scope](../../docs/design/FortranTrial.md)

## Rounded LU execution

Build the full generated-routine bound and the executable rounding example from the repository root.

```sh
lake build --wfail NLAlibTools.Fortran.LuRoundedCertificate NLAlibTools.Fortran.LuRoundedExample
```

The arithmetic profile uses finite rational words to describe stored floating-point values.
For each pivot, the accuracy assumption applies to the operands reached on the chosen path.
The direct path rounds each quotient. The scaling path rounds one reciprocal and uses that
same value in every elementwise product. The trailing update admits fused and separately
rounded implementations. The componentwise residual follows the pivot log produced by the run.

The abstract scalar operations are total functions. Their numerical error clauses are required
only during this input's execution. Applying the result to a fixed-exponent implementation
requires finite representable data, the relative bounds or update contract for its executed
operations, and correspondence with the source interpreter and BLAS memory effects. A machine
overflow or a subnormal result that fails the relative bound falls outside those assumptions.
The three-by-two regression uses actual nearest-eighth rounding and exercises both scaling
paths with two pivot exchanges. [Proof scope](../../docs/design/FortranTrial.md)


## Solving with the imported factors

Regenerate the two additional procedures with the same Python environment.

```sh
python tools/fortran/import_fortran.py tools/fortran/fixtures/dlaswp.f \
  --lean NLAlibTools/Fortran/Dlaswp.lean --manifest tools/fortran/fixtures/dlaswp.json
python tools/fortran/import_fortran.py tools/fortran/fixtures/dgetrs.f \
  --lean NLAlibTools/Fortran/Dgetrs.lean --manifest tools/fortran/fixtures/dgetrs.json
lake build --wfail NLAlibTools.Fortran.TrsmRoundedRun NLAlibTools.Fortran.Export
python tools/fortran/test_import.py
python tools/fortran/tests/roundtrip.py
```

The round-trip driver now checks five reconstructed native routine trees. The 39 DLASWP
cases include signed and nonunit pivot strides, zero stride, nontrivial pivot subranges,
empty subranges and column counts around the 32-column strip. The 17 DGETRS cases link
the generated or original row-swap helper to the same instrumented triangular-solve
backend. Checks include both matrix orientations, all three flags, lower-case flags,
invalid arguments, quick returns, multiple RHS, and unchanged padding. Three comparisons
run original and regenerated DGETF2 followed by DGETRS using the returned buffers.
The singular-factor diagnostic deliberately feeds DGETRS an out-of-domain coefficient
and observes both DTRSM calls and INFO=0.

See `NLAlibTools/Fortran/SolveCertificate.lean` for the successful factor-and-solve theorem,
`SolvePipeline.lean` for the executable status guard and original-system residual, and
`SolveSubstitution.lean` for a standard-model specialization of a triangular solve.
[Scope and residual formulas](../../docs/design/FortranTrial.md)

The `substitution_solve_residual` theorem specializes the end-to-end error bound to
conventional triangular substitution arithmetic on the two executed passes. A mutation
that replaces the inverse pivot traversal on the transpose path with forward traversal
is rejected by both the round-trip check and the independent compiled solution check.

### Running the scalar triangular backend

`referenceFactorSolve` runs the generated DGETF2 and DGETRS from physical caller buffers.
It binds the physical pivot query and LU operations, generated DLASWP, and an in-place
triangular loop. `reference_solve_residual` proves the componentwise residual of that run
at arbitrary valid offsets and leading dimensions. Supply the input values, successful
factorization status and scalar bounds on the operations encountered in that run.
[Executable driver and residual theorem](../../NLAlibTools/Fortran/TrsmFactorSolve.lean)

The standalone BLAS loop accepts a scalar machine, a word reader/writer, the two physical
matrix views and a right-hand-side count. It implements the four left-sided, unit-scaling
modes used by DGETRS. Each column is solved in place. Every predecessor contributes a
rounded multiplication followed by a rounded subtraction. A non-unit row also divides.
The call-site proof requires only the stored coefficients in its selected triangle.
[BLAS kernel](../../NLAlibTools/Blas/Trsm.lean) ·
[Physical call refinement](../../NLAlibTools/Fortran/TrsmMemory.lean)

For a direct check of the new cases, run the following after building `TrsmRoundedRun`.
Both commands are also included in the round-trip driver.

```sh
lake env lean --run tools/fortran/tests/trsm_footprint.lean
lake env lean --run tools/fortran/tests/rounded_factor_solve.lean
```

The first check poisons unused triangular entries, covers empty shapes, and relocates the
underlying kernel to different buffer slots. The second checks complete returned memories
and every residual entry for N, T and C on two RHS columns, with values rounded to eighths.
A uses offset 1 and LDA = 4. B uses offset 2 and LDB = 5. Its solution words occupy indices
2–4 and 7–9. The pivot log `[2,3,3]` distinguishes forward and inverse permutation.
[Concrete rounded certificate](../../NLAlibTools/Fortran/TrsmRoundedRun.lean)

A caller outside DGETRS can apply `Blas.Trsm.solveColumns_exact` or
`Blas.Trsm.solveColumns_standard` to its own represented triangular and RHS operands.
Both give the complete physical result and an equation or componentwise bound on the
same returned RHS words. The views can share a buffer when the kernel's coefficient
reads and RHS writes are disjoint. DGETRS uses these results via `trsm_standard_contract`.
[Reusable BLAS result](../../NLAlibTools/Blas/TrsmCertificate.lean) ·
[Input and frame conditions](../../NLAlibTools/Blas/TrsmView.lean)

## Recursive DGETRF2 panel update

The pinned recursive branch computes `p = min(m,n)/2` using integer division. After its
first recursive factorization and row swaps, it calls unit-lower DTRSM on the upper-right
block, then DGEMM with untransposed factors, alpha −1 and beta 1 on the trailing block.
The fragment importer selects these consecutive statements and their split expressions
from the parsed parent. The source-site binding resolves every actual argument into offsets
of the original allocation. The proof starts at this point in the recursive branch.
[Reference-LAPACK source](https://github.com/Reference-LAPACK/lapack/blob/6ec7f2bc4ecf4c4a93496aa2fa519575bc0e39ca/SRC/dgetrf2.f#L219-L249)

Given the four represented blocks and valid leading dimension, `run_exact` returns the
stored horizontal panel X and trailing block Z with L11 X = B12 and Z = B22 − L21 X.
Here L11 has a synthesized unit diagonal and uses the stored strict lower triangle. With
relative roundoff at most u on the operations encountered, 0 ≤ u < 1, `run_standard` gives
the following componentwise bounds on the same returned words.

```text
|B12 − L11 X| ≤ ((1 − u)^(-p) − 1) |L11| |X|
|Z − (B22 − L21 X)| ≤ u |B22| + ((1 + u)^(2p+1) − 1) |L21| |X|
```

The two calls retain the original tape position and all storage outside B12 and B22,
including padding and the left panel. The physical GEMM backend accepts independent bases
and strides, packs both inputs before writing the destination, and returns immediately for
a zero dimension. It uses the scalar Ops matrix product and subtraction. The imported pair
uses this BLAS specialization and the existing physical triangular substitution backend.
[Composed theorem](../../NLAlibTools/Fortran/Dgetrf2Panel.lean) ·
[Physical GEMM contract](../../NLAlibTools/Blas/GemmBound.lean)

```sh
python tools/fortran/import_panel.py --check
python tools/fortran/tests/panel_native.py
lake build --wfail NLAlibTools.Fortran.Dgetrf2Panel NLAlibTools.Fortran.TrsmRoundedExample
lake env lean --run tools/fortran/tests/panel_update.lean
```

The native driver compiles the original two statements with traced BLAS implementations.
It checks the flags and dimensions, five submatrix addresses, the intermediate X and all
32 words at exit for a 5×4 matrix with leading dimension 7, base offset 2 and p=2.
The Lean fixture executes both scalar kernels using exact and nearest-eighth arithmetic
and checks the final stores including exterior buffers. The proof covers the two-call
fragment, with the earlier factorization and pivots supplied by its entry state.
