# Randomized spectral subdivision for complex Schur form

Colbrook's algorithm splits the complex plane with alternating vertical and horizontal cuts.
NLAlib stores a full matrix and accumulated basis so that changing basis on one diagonal block
also transforms its off-diagonal couplings. This distinguishes the Schur problem from
[Shah's Hermitian diagonalization](Spectral-Bisection.md), where the target is diagonal.
[Algorithm 1, sections 6–7](https://arxiv.org/html/2611.29923v1)

## End-to-end analysis with conservative parameters

Fix a complex matrix $\mathbf A$ of positive order, rational accuracy $0<\delta<1/2$
and failure probability $0<p<1/2$. Given $R>0$ with $\|\mathbf A\|_2\le R$,
`schurWithRadius_success` gives a residual of at most $\delta R$ with probability at least
$1-p$. The automatic-scaling corollary `relativeSchur_success` computes its own radius and
gives a residual of at most $\delta\|\mathbf A\|_2$. In both statements the triangular factor
is in the original units and the Gram defect of the returned basis is at most $\delta$.
Under the stated precision and range assumptions, cubic kernel prices give
$O(n^3\log^2(n/(\delta p)))$ work.
[Theorems and drivers](../../NLAlib/Eigensolvers/SpectralSubdivision/Relative.lean) ·
[Schedule, costs and proof](Spectral-Subdivision-Analysis.md)

## Formal status of the original schedule

Fix $n\ge1$, a matrix $\mathbf A\in\mathbb C^{n\times n}$ with $\|\mathbf A\|_2\le1$,
an accuracy $0<\delta<1/2$ and a failure probability $0<p<1/2$. Take rational requests
and set $b=\lceil\log_2(n/(\delta p))\rceil$. Select the subdivision depth, Newton cap,
perturbation amplitude and grid spacing by `schedule?`. Assume rounded scalar arithmetic
with sufficient exponent range, dense multiplication, full QR and right triangular solve
with the library's numerical contracts and polynomial dimension factors, and independent
standard Gaussian and unit uniform streams rounded on input.

The intended conclusion is that $\lceil Cb\rceil$ mantissa bits suffice for the program
to return status zero and an exactly upper triangular $\mathbf T$ satisfying, jointly with
probability at least $1-p$,
$$
\|\mathbf A-\mathbf Q\mathbf T\mathbf Q^*\|_2\le\delta,
\qquad \|\mathbf Q^*\mathbf Q-\mathbf I\|_2\le\delta .
$$
The constant $C$ may depend on the kernel error factors and is uniform in $n,\delta,p$
and $\mathbf A$. The residual uses the original input, including its initial representation
error. A fallback or missing return counts as failure. Under cubic kernel prices, the
worst-case work bound is $O(n^3b^2)$, with one unit per sampled word.
[Colbrook, Theorem 1](https://arxiv.org/html/2611.29923v1)

**Proof status.** NLAlib proves the scheduled work bound. For accuracy,
`returnsApproxSchur_of_levels` proves both inequalities for an actual completed execution
given an initial perturbation of at most $\delta/4$ and per-level basis and backward errors
$a,t$ over $d$ visited levels with $2da\le\delta/8$ and $dt\le\delta/4$.
For a block separated from the cutting line, the native cut completes on every tape
under the stated precision and kernel bounds. It forms the shift, executes the capped
Newton iteration with QR and right triangular solves, and writes the true rank and a zero
status. Rank zero and full rank return the identity. An interior rank $r$ in an order-$k$
block takes exactly $2kr$ fresh Gaussian words. With failure allowance $p_s$, the
probability of reaching that cut and missing its subspace and coupling bounds is at most
$p_s$ times the probability of reaching its pre-draw state.
For the conservative selector, the checked native cut theorem includes the Newton cap,
all triangular solves, rank comparisons, kernel range limits, and the Gaussian sketch
thresholds for every possible split size.
[Native cut at conservative precision](../../NLAlib/Eigensolvers/SpectralSubdivision/ScheduledCut.lean)

A full block-triangular iterate within backward error $e$ of the regularized input has
well-conditioned diagonal blocks. If the root eigenbasis has condition at most $K$ and its
eigenvalues have gap $g$, then for $e\le g/(16nK)$ each block has an eigenbasis of condition
at most $2K$. Its eigenvalues match distinct root eigenvalues within $Ke$. Consequently one
pair of random grid offsets controls all such blocks simultaneously, even for partitions
selected after the offsets are drawn. A terminal cell of diameter less than $g$ holds
at most one distinct root label.
For the rounded perturbation the joint root and grid theorem bounds the exception
probability by $2s^{-40}+p/8+n/s^3$, with $s$ fixed from the requests.
[Native root and grid](../../NLAlib/Eigensolvers/SpectralSubdivision/RootTail.lean) ·
[Block spectra and terminal cells](../../NLAlib/Eigensolvers/SpectralSubdivision/BlockSpectrum.lean) ·
[Simultaneous grid separation](../../NLAlib/Eigensolvers/SpectralSubdivision/Grid.lean)

Each computed child eigenvalue lies near a parent eigenvalue on its side of the cut.
When the old and new errors fit inside the root gap, both eigenvalues have the same root
label. The root grid margin then puts that label in the intended half even when the
stored center is rounded. The native visit writes both centers and packs each local
basis into columns of the full matrix. The assembly theorem identifies those packed
words with the block-diagonal basis when the cross-parent entries retain their initial
zeros. It bounds the full truncation error by the largest local lower-left coupling.
[Parent witnesses](../../NLAlib/Eigensolvers/SpectralSubdivision/Newton.lean) ·
[Root label inheritance for both cut orientations](../../NLAlib/Eigensolvers/SpectralSubdivision/CellOwnership.lean) ·
[Cell geometry](../../NLAlib/Eigensolvers/SpectralSubdivision/GridGeometry.lean) ·
[Native child and basis writes](../../NLAlib/Eigensolvers/SpectralSubdivision/Visit.lean) ·
[Full basis and error bounds](../../NLAlib/Eigensolvers/SpectralSubdivision/Assembly.lean)

At a separated level, Lean bounds the probability of failure of the entire native level,
including selection, all parent visits, the three full products, truncation and the
completion flag. Given an incoming state reached on an event $E$ determined by earlier
tape positions, the bound is $\Pr(E)n/s^6$. The resulting partition, basis and sketch
lengths are those produced by the scan. The norm and compression estimates concern those
same products. Starting from the rounded root, the proof propagates its eigenvalue labels
and cell ownership through each stored random state. At the depth cap the root gap forces
every occupied block to be scalar. The proof also covers an earlier successful return.
The tighter `schedule?` selector has separate numerical obligations.
[One adaptive level](../../NLAlib/Eigensolvers/SpectralSubdivision/AdvanceTail.lean) ·
[All levels and termination](../../NLAlib/Eigensolvers/SpectralSubdivision/TraversalTail.lean) ·
[Full native level probability](../../NLAlib/Eigensolvers/SpectralSubdivision/LevelTail.lean) ·
[Rank-dependent scan and its conditional bound](../../NLAlib/Eigensolvers/SpectralSubdivision/ScanTail.lean) ·
[Stored level and numerical estimates](../../NLAlib/Eigensolvers/SpectralSubdivision/Refinement.lean) ·
[Root labels, margins and split ranks](../../NLAlib/Eigensolvers/SpectralSubdivision/ScheduledParent.lean) ·
[Conditioning on an actual returned memory](../../NLAlib/Eigensolvers/SpectralSubdivision/ReachedLevel.lean) ·
[Accuracy of the stored matrices](../../NLAlib/Eigensolvers/SpectralSubdivision/NumericalLevel.lean) ·
[Conservative accuracy budgets](../../NLAlib/Eigensolvers/SpectralSubdivision/ScheduleAccuracy.lean) ·
[Native selection and shrinking caps](../../NLAlib/Eigensolvers/SpectralSubdivision/Traversal.lean) ·
[Native truncation and completion](../../NLAlib/Eigensolvers/SpectralSubdivision/Truncation.lean) ·
[Accuracy event and accumulation](../../NLAlib/Eigensolvers/SpectralSubdivision/Accuracy.lean) ·
[Stored projector and successful triangular solves](../../NLAlib/Eigensolvers/SpectralSubdivision/NewtonKernels.lean) ·
[Rounded Newton iteration](../../NLAlib/Eigensolvers/SpectralSubdivision/NewtonStability.lean) ·
[Triangular solve contract](../../NLAlib/Matrix/FinitePrecision/TriangularSolve.lean)

## Ops interface

The fixed Ops program takes the matrix order, maximum subdivision depth and number of
inverse-Newton steps per cut. Input buffers hold a complex matrix in column-major order (real and imaginary
words interleaved) and two scalar parameters, the Ginibre perturbation amplitude and grid-offset
spacing. Output buffers hold the full basis, triangular factor and a one-word status. On a
detected failure or exhausted depth it writes the identity, zero matrix and status one. A scalar
input passes through with identity basis and status zero.
[Ops program](../../NLAlib/Eigensolvers/SpectralSubdivision/Alg.lean)

For positive order and rational requests in $(0,1/2)$, `schedule?` computes both caps and scales
using exact rational arithmetic.
The two scale words use the caller's scalar format. Initialization samples each grid coordinate
from the unit uniform stream and multiplies it by the spacing. Status zero records completion
of the subdivision. [Schedule selector](../../NLAlib/Eigensolvers/SpectralSubdivision/Schedule.lean)

The program uses the same dense Ops signature as Shah. Each inverse-Newton step uses one full QR, one checked right triangular solve and one
multiplication. For $Y=UR$, the solve computes $XR=I$ and the product forms $XU^*$. A zero
pivot triggers fallback.
Range finding consumes Gaussian words on demand. At each level a single block-diagonal basis
updates the full matrix and accumulated basis. The partition determines exactly which lower
entries to zero. The root square has half-width four on each axis.

## Scalar implementation of the dense calls

The scalar variant links the same subdivision tree through a fixed operation table. A packed
complex multiplication uses the stored, strided scalar-product loop. A full QR copies its input
to a working rectangular factor and applies adjacent complex Givens rotations from the bottom
up in each column, accumulating their adjoints into the full square basis. This handles wide,
tall and rank-deficient inputs. The linked triangular kernel stages the right-hand sides,
solves one row in increasing column order and reports any zero pivot. Scalar, unsigned index and sample calls and all queries stay
visible. The checked-output conclusion uses the same exact rational post-check on the final
words. Count and peak bounds refer to the linked tree with the backend's scratch formats.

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
Every bounded return, including fallback, fits its instruction and resident-plus-scratch
limits by `schurProgram_resources_of_execBounded`. The scalar-linked counterpart is
`runScalarTyped_resources`. On the subset passing the output check, `checkedRunBounded_sound`
adds the factor accuracy conclusion. The checker runs outside the solver’s budgets.

The test can reject accurate outputs because it uses the larger Frobenius norms. Float
callers can pass `Float.toRat?`, which represents finite binary values exactly and rejects
infinities and NaNs. [Stored-output theorem](../../NLAlib/Eigensolvers/SpectralSubdivision/OutputCheck.lean)

## Probability of an accurate cut

The first random stage perturbs the input, so the spectrum used by the grid is random.
For a measurable spectrum determined by earlier Ops tape positions, the next two uniform
draws give a probability of at most $4n(r+e)$ that either family of grid lines approaches
any spectral point within $r$ grid spacings. Here $e$ bounds the error of each stored offset
in the same units. This bound averages over the perturbation and the fresh offsets. Taking
$r=\beta/(8n)$ and $e\le\beta/(8n)$ spends at most $\beta$ of the failure budget on grid
separation. For a perturbed matrix decoded from a countable set of stored states measurable
from the earlier draws, `measureReal_exists_close_stored_spectrum_le` applies this bound directly
to its spectrum. A grid with spacing $g$ then has exclusion distance $gr$.

For the rank decision, the computed real trace of an approximate projector differs from the exact rank by at most
$n\|P-\widehat P\|_2$ plus the error in the rounded sum. This applies to oblique spectral
projectors of nonnormal matrices. On the packed words used by Ops, trace error at most $1/8$
and subtraction error at most $1/8$ make the comparison accept precisely the true rank,
provided the candidate integer is exact and the stored one-third threshold lies in $[1/4,1/2]$.
[Grid separation](../../NLAlib/Eigensolvers/SpectralSubdivision/Grid.lean) ·
[Rank recovery](../../NLAlib/Eigensolvers/SpectralSubdivision/Rank.lean)

## Work for a requested accuracy

For order $n\ge1$ and rational requests $0<\delta,p<1/2$, set
$$
B=1+\lceil\log_2 n\rceil+\lceil\log_2(1/\delta)\rceil+\lceil\log_2(1/p)\rceil.
$$
NLAlib proves that the native selector returns a depth $L\le1480B$ and a Newton cap
$c\le3344B$. If a multiplication, full QR or checked triangular solve of largest dimension $k$ costs at most
$\kappa(1+k^3)$, with $\kappa\ge1$, a returned execution costs
$O(\kappa n^3B^2)$, including a fallback. The theorem counts the scalar, sampling and
bookkeeping instructions and the declared costs of the matrix kernels. The separate
exact rational output checker has its own cost.
[Request-level theorem](../../NLAlib/Eigensolvers/SpectralSubdivision/ScheduleWork.lean)

For a concrete request the sharper bound is
$$
\kappa\big[Lc(300n^3+978n^2+117n)+L(194n^3+708n^2+612n+230)+166n^2+29n+243\big].
$$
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

Matthew Colbrook gives the subdivision algorithm and its finite-precision analysis. [Paper](https://arxiv.org/html/2611.29923v1)
