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

## Numerical scope

Colbrook's registered finite-bit program selects its own precision and schedule from a tolerance
and failure request. For positive order, input spectral norm at most one, and requests
$0<\delta,p<1/2$, its residual and orthogonality errors are jointly at most $\delta$ with
probability at least $1-p$. Every tape yields an upper triangular factor within
$O(n^3\log^2(n/(\delta p)))$ unit instructions, with $O(\log(n/(\delta p)))$ significand and
control bits. The native variant uses Ops sample streams and caller-selected arithmetic. The rank
and pivot guards run in Ops. The upstream program also checks post-kernel magnitudes and
constructs its samples from fair bits. The probability, precision and work bounds above
have been proved for that registered execution. A proof for the native Ops program is open. [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000003&version=1)

## Running the native examples

Both entry points are available from the library root.

```lean
import NLAlib

#check NLAlib.SpectralSubdivision.schurProgram
#eval NLAlib.SpectralSubdivision.schedule? 2 (3/20) (1/4)
```

```sh
lake build --wfail NLAlibTools.SpectralSubdivisionOpsSmoke
```

The examples run the actual Ops tree on stored complex matrices. They check exact zeros below
the diagonal, reconstruction against the original input, orthogonality, draw counts and
exceptional returns. [Execution tests](../../NLAlibTools/SpectralSubdivisionOpsSmoke.lean)
