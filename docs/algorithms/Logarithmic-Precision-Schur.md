# Randomized spectral subdivision for complex Schur form

Colbrook's algorithm splits the complex plane with alternating vertical and horizontal cuts.
NLAlib stores a full matrix and accumulated basis so that changing basis on one diagonal block
also transforms its off-diagonal couplings. This distinguishes the Schur problem from
[Shah's Hermitian diagonalization](Spectral-Bisection.md), where the target is diagonal.
[Algorithm 1, sections 6–7](https://arxiv.org/html/2611.29923v1)

## Ops interface

The fixed Ops program takes the matrix order, maximum subdivision depth and number of
inverse-Newton steps per cut. Input buffers hold a complex matrix in column-major order (real and imaginary
words interleaved) and two scalar parameters, the Ginibre perturbation amplitude and grid-offset
spacing. Output buffers hold the full basis, triangular factor and a one-word status. On a
detected failure or exhausted depth it writes the identity, zero matrix and status one. A scalar
input passes through with identity basis and status zero.
[Ops program](../../NLAlib/Eigensolvers/SpectralSubdivision/Alg.lean)

For positive order and rational requests in $(0,1/2)$, `schedule?` computes both caps and scales
using exact rational arithmetic. For example, at order 2, tolerance 3/20 and failure request 1/4,
it selects 96 levels, 69 Newton steps per cut, amplitude $2^{-11}$ and spacing $2^{-45}$.
The two scale words use the caller's scalar format. Initialization samples each grid coordinate
from the unit uniform stream and multiplies it by the spacing. Status zero records completion
of the subdivision. [Schedule selector](../../NLAlib/Eigensolvers/SpectralSubdivision/Schedule.lean)

The program uses the same dense Ops signature as Shah. Multiplication and full QR are matrix
operations. Inverse-Newton steps solve against the QR factor with scalar triangular substitutions.
Range finding consumes Gaussian words on demand. At each level a single block-diagonal basis
updates the full matrix and accumulated basis. The partition determines exactly which lower
entries to zero. The root square has half-width four on each axis.

## Checking accuracy on a run

The native entry point `checkedRun` starts from the five buffers of the Schur problem and
returns the final memory when its output passes. For words with an exact rational decoder,
`checkOutput` reads $A$ from the original input,
checks the completion flag, and reads $Q,T$ from the returned memory. It checks that every
entry below the diagonal of $T$ is exactly zero and computes both squared Frobenius norms
in rational arithmetic. If it accepts at tolerance $\delta$, Lean proves
$$
\|A-QTQ^*\|_2\le\delta,\qquad \|Q^*Q-I\|_2\le\delta .
$$
The test can reject accurate outputs because it uses the larger Frobenius norms. Float
callers can pass `Float.toRat?`, which represents finite binary values exactly and rejects
infinities and NaNs. A bound on the probability that subdivision produces an accurate result
at the selected schedule and precision remains open.
[Stored-output theorem](../../NLAlib/Eigensolvers/SpectralSubdivision/OutputCheck.lean)

The library also proves two estimates used in the subdivision analysis. For any fixed
$n$ complex points and uniform offsets on each axis, the probability that a grid line
approaches any point within $r$ finest-grid spacings is at most $4n(r+e)$ when each stored
offset differs from the ideal offset by at most $e$ spacings. For the rank decision, the
computed real trace of an approximate projector differs from the exact rank by at most
$n\|P-\widehat P\|_2$ plus the error in the rounded sum. This applies to oblique spectral
projectors of nonnormal matrices.
[Grid separation](../../NLAlib/Eigensolvers/SpectralSubdivision/Grid.lean) ·
[Rank recovery](../../NLAlib/Eigensolvers/SpectralSubdivision/Rank.lean)

## Operation count

With order $n$, depth cap $L$ and Newton cap $c$, every returned execution, including a
fallback, uses at most
$$
Lc(115n^4+814n^3+1323n^2+741n)+L(279n^3+685n^2+929n+174)+166n^2+29n+243
$$
Ops instructions. The bound charges each dense kernel call once and charges every scanned
block slot at the full order. The rational output check runs separately. The five supplied buffers occupy $6n^2+3$ abstract cells, including the initially blank outputs.
[Instruction-count theorem](../../NLAlib/Eigensolvers/SpectralSubdivision/OperationCount.lean)

## Running the native examples

The program, schedule and output check are available from the library root.

```lean
import NLAlib

#check NLAlib.SpectralSubdivision.schurProgram
#check NLAlib.SpectralSubdivision.checkedRun
#eval NLAlib.SpectralSubdivision.schedule? 2 (3/20) (1/4)
```

```sh
lake build --wfail NLAlibTools.SpectralSubdivisionOpsSmoke
```

The examples run the actual Ops tree on stored complex matrices. They check exact zeros below
the diagonal, reconstruction against the original input, orthogonality, draw counts and
exceptional returns. [Execution tests](../../NLAlibTools/SpectralSubdivisionOpsSmoke.lean)

## Sources

Matthew Colbrook gives the subdivision algorithm and its finite-precision analysis. [Paper](https://arxiv.org/html/2611.29923v1) · [Palomar proof archive](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000003&version=1)
