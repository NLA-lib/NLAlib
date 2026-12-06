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
For a bounded launch, `checkedRunBounded_sound` applies when `schurProgram.execBounded`
returns a state and `checkOutput` accepts that state’s buffers. The theorem bounds the native
instruction count, the length of the returned log and the supplied payload plus peak scratch.
The rational checker’s work and storage are outside those native budgets.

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

## Work for a requested accuracy

For order $n\ge1$ and rational requests $0<\delta,p<1/2$, set
$$
B=1+\lceil\log_2 n\rceil+\lceil\log_2(1/\delta)\rceil+\lceil\log_2(1/p)\rceil.
$$
NLAlib proves that the native selector returns a depth $L\le1480B$ and a Newton cap
$c\le3344B$. If a multiplication or full QR of largest dimension $k$ costs at most
$\kappa(1+k^3)$, with $\kappa\ge1$, a returned execution costs
$O(\kappa n^3B^2)$, including a fallback. The theorem counts the scalar, sampling and
bookkeeping instructions and the declared costs of the matrix kernels. The separate
exact rational output checker has its own cost.
[Request-level theorem](../../NLAlib/Eigensolvers/SpectralSubdivision/ScheduleWork.lean)

For a concrete request the sharper bound is
$$
\kappa\big[Lc(300n^3+978n^2+117n)+L(194n^3+708n^2+612n+230)+166n^2+29n+243\big].
$$
At $n=1000$, $\delta=2^{-15}$ and $p=0.01$, the actual caps are $L=276$ and $c=174$.
The resulting ceiling is $14{,}507{,}912{,}833{,}812{,}723\,\kappa$ units of work.
The five supplied buffers hold $6n^2+3$ scalar cells.
[Native work theorem](../../NLAlib/Eigensolvers/SpectralSubdivision/Work.lean)

Each level copies its unsigned block lengths into a snapshot. The scan loads the candidate
and current maximum as indices bounded by the matrix order. It selects the largest remaining
block, breaking ties by the larger offset, and erases that entry from the snapshot. Its children live in the next level. Since the first $j$ blocks share $n$
rows, the $j$-th has at most $\lfloor n/j\rfloor$ rows. The Ops call enforces that
bound. The sum of the cubed caps is at most $2n^3$ and the selection scans cost
$O(n^2)$ per level. The new order can assign different samples to blocks for a fixed tape.

## Running the native examples

The program, schedule and output check are available from the library root.

```lean
import NLAlib

#check NLAlib.SpectralSubdivision.schurProgram_work_le_of_schedule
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
