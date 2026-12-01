# Eigensolver stopping and deflation compared with LAPACK

This audit fixes the comparison at Reference-LAPACK **v3.12.1**. Its purpose is to identify
where an existing NLAlib program implements the same instructions and where two algorithms
only solve a related problem. Changing a stopping condition changes both the execution and
the proof obligation; a correspondence of routine names does not establish equivalence.

## Design decision

Preserve the BGS shifted-QR and Shah spectral-bisection programs, their operation contracts,
admitted inputs, resource counts and theorem statements. Add source references and explicit
comparisons at the existing stopping/deflation declarations. There are no new objects,
hypothesis interfaces, constants, signatures, imports or proof obligations in this change.

Searched Mathlib and NLAlib for Ahues, Tisseur, LAHQR and small-subdiagonal predicates.
NLAlib's existing `IsDecoupledAbs` is the mathematical interface consumed by the BGS proof;
Mathlib has no LAPACK acceptance predicate to reuse. Introducing an unused LAPACK predicate
would give no stored-execution guarantee. A future LAPACK program should introduce it with
its actual scalar tree, arithmetic assumptions and a consumer, rather than alias the BGS test.

## Audit

| NLAlib program or test | LAPACK comparison | Decision |
|---|---|---|
| `ShiftedQR.scanRound`, `scan` | `DLAHQR`/`ZLAHQR` find a negligible Hessenberg subdiagonal | Related role, different acceptance and arithmetic. Preserve BGS absolute threshold. |
| `ShiftedQR.acceptTrialWithScratch` | Shift selection and deflation inside `xLAHQR`/`xLAQR0` | BGS also accepts a potential reduction. No LAPACK-equivalent condition. |
| `ShiftedQR.initializeParameters`, `solve` | Machine-constant initialization in `xLAHQR` | BGS uses tolerance times original Frobenius norm; LAPACK uses precision and safe minimum. Preserve input-derived tolerance. |
| `ShiftedQR.checkComplexPivot` | Singularity checks in auxiliary solves | Exact zero classification, not a negligible-subdiagonal criterion. A tolerance replacement would invalidate singularity reporting. |
| `ShiftedQR.complexDivideWithScratch` | `DLADIV`/`ZLADIV` | Same exact quotient, different instructions and range protection. Do not claim finite-range equivalence. |
| `ShiftedQR.splitPush` and `writeAndSplit` | `xLAHQR` sets a negligible subdiagonal to zero | NLAlib retains the physical entry and accounts its mathematical removal as a perturbation. |
| `Deflation.program`, `deflateRoutine` | `DLAQR2/3`, `ZLAQR2/3` aggressive early deflation | Different meaning of deflation: Gaussian projector range extraction versus a Schur-window spike test. |
| `SpectralBisection.downLarge` | `xHSEQR` termination | Shah radius/tolerance stopping has no corresponding Hessenberg QR test. |
| `Sign.test`, `loop` | No `xLAHQR` counterpart | Preserve Newton–Schulz residual test and capped return semantics. |

### Hessenberg subdiagonal acceptance

[DLAHQR](https://github.com/Reference-LAPACK/lapack/blob/v3.12.1/SRC/dlahqr.f)
uses `SMLNUM = SAFMIN * (NH / ULP)`. It first accepts a subdiagonal no larger than `SMLNUM`.
Otherwise a diagonal-dependent relative comparison screens candidates, with neighboring
subdiagonals contributing when the diagonal scale is zero. A second scaled Ahues–Tisseur
comparison controls acceptance. [ZLAHQR](https://github.com/Reference-LAPACK/lapack/blob/v3.12.1/SRC/zlahqr.f)
has the corresponding complex implementation, including its real-subdiagonal convention and
componentwise complex magnitudes. The secondary comparison must not be dropped when describing
LAPACK's decision as a relative threshold.

NLAlib's scalar scan instead squares both components, adds them, and compares the resulting
word with a supplied squared absolute threshold. In exact arithmetic that threshold is the
square of the input tolerance times the original Frobenius norm. It contains no machine
safe-minimum floor, diagonal-dependent candidate test or Ahues–Tisseur refinement. The exact
scan visits every position in increasing order and retains the last qualifying index; LAPACK
searches downward and exits at its first accepted position. Thus the bottommost-index choices
coincide only when the acceptance sets coincide. Squaring is unscaled, so the standard relative
model theorem is not a guarantee against native floating-point overflow or underflow.

The BGS proof charges an absolute perturbation per split. Using LAPACK's local criterion would
require a new implication from every accepted local decision to that charge, and a progress
proof for the changed decoupler. Those implications are not established by the current proofs.

### Aggressive early deflation and iteration limits

[DLAQR3](https://github.com/Reference-LAPACK/lapack/blob/v3.12.1/SRC/dlaqr3.f)
and [ZLAQR3](https://github.com/Reference-LAPACK/lapack/blob/v3.12.1/SRC/zlaqr3.f)
compute a Schur form of a trailing window and test transformed spike components against a
machine-dependent bound. The real routine treats a conjugate pair as a block. This is not
NLAlib's random projection followed by QR and leading-column extraction.

[DHSEQR](https://github.com/Reference-LAPACK/lapack/blob/v3.12.1/SRC/dhseqr.f)
selects small or multishift QR paths, with workspace/tuning decisions and fallback.
[DLAQR0](https://github.com/Reference-LAPACK/lapack/blob/v3.12.1/SRC/dlaqr0.f)
coordinates window deflation, shifts and sweeps;
[DLAQR5](https://github.com/Reference-LAPACK/lapack/blob/v3.12.1/SRC/dlaqr5.f)
also tests deflation during bulge chasing. Their iteration limits and reported convergence
failure do not identify NLAlib's BGS caps or Shah recursion depth. NLAlib's terminating
program statements and numerical success/probability statements remain separate.

### Scalar safety

[DLADIV](https://github.com/Reference-LAPACK/lapack/blob/v3.12.1/SRC/dladiv.f)
rescales inputs and chooses a quotient formula to avoid unnecessary overflow and underflow.
NLAlib's eleven-operation complex quotient forms the sum of denominator squares directly.
A nonzero exact denominator justifies its exact theorem, but gives no corresponding finite
range protection. Replacing this tree changes the stored-word recurrence, instruction count,
scratch requirements and downstream rounded analysis. It needs a separately proved routine;
documenting the gap does not close it.

## Files and validation

Documentation is attached to `ShiftedQR/Scan.lean`, `Acceptance.lean`, `Pivot.lean`,
`Division.lean`, `DeflationProgram.lean`, `Deflation/Alg.lean`, `Deflation/Routine.lean`,
`SpectralBisection/Alg.lean` and `Sign/Alg.lean`. These are the homes of the compared instructions.
Existing proof machinery, certificates and trusted-base files require no change.

Run source-rule, citation and notation checks, then the serialized library validation gate.
Because the change is documentary, compare stripped-comment sources to the base revision to
verify that all Lean declarations and program bodies are byte-for-byte unchanged.
