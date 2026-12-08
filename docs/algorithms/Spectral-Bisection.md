# Randomized spectral bisection

Spectral bisection approximates the diagonalization of a Hermitian matrix by repeatedly
splitting its spectrum. The implementation stores node matrices, bases and outputs in arenas,
processes one depth at a time, and assembles the children on the way back up.

For a general complex input, [Colbrook's logarithmic-precision Schur algorithm](Logarithmic-Precision-Schur.md)
returns a nearly unitary basis and an upper triangular factor.

The fixed [Ops program](../../NLAlib/Eigensolvers/SpectralBisection/Alg.lean) has a checked
[total execution theorem](../../NLAlib/Eigensolvers/SpectralBisection/Solve.lean) and
[output/resource certificate](../../NLAlib/Eigensolvers/SpectralBisection/WorkCertification.lean).
Its returned words equal the existing
[mathematical eigensolver](../../NLAlib/Matrix/FinitePrecision/SpectralBisection.lean)
using the same arithmetic,
matrix routines and tape. Numerical accuracy follows separately from the numerical reference
bound and its [transfer to the counted execution](../../NLAlib/Eigensolvers/SpectralBisection/ProbabilityTransfer.lean).

## Supplied radius

**Theorem.** Fix a stored Hermitian $\mathbf A\in\mathbb C^{n\times n}$, $n\ge2$, a
radius $R>0$ with $\|\mathbf A\|_2\le R$, an accuracy $0<\delta\le2^{-15}$ and a failure
probability $0<p\le1$. Give bisection the parameter words $(R,\delta,\beta)$ and choose
depth $L\ge\lceil\log_2(1/\delta)\rceil+5$, sign accuracy $\beta$ and iteration cap $c$
as specified below. Under Shah's arithmetic, kernel and sampling assumptions, with probability
at least $1-p$ the run returns a basis $\mathbf Q$ and a real eigenvalue vector $\mathbf d$
satisfying
$$
\|\mathbf A-\mathbf Q\operatorname{diag}(\mathbf d)\mathbf Q^*\|_2\le2\delta R,
\qquad
(1-\delta/3)^2\mathbf I\preceq\mathbf Q^*\mathbf Q\preceq(1+\delta/3)^2\mathbf I .
$$
Shah's factor of two is explicit. Calling the routine at tolerance $\delta/2$ gives the
residual target $\delta R$.
[Supplied-radius theorem and driver](../../NLAlib/Eigensolvers/SpectralBisection/Relative.lean) ·
[Native counted theorem](../../NLAlib/Eigensolvers/SpectralBisection/RunTheorem.lean)

**Corollary (automatic scaling).** Fix any Hermitian $\mathbf A$ of the same order, rational
accuracy $0<\delta\le1$ and failure probability $0<p\le1$. Use sign-symmetric input rounding,
relative-error scalar arithmetic with $(2n^2+2)u\le1/2$ and $2nu\le\delta/2$, and exact binary
exponent shifts. Set the inner tolerance to
$\varepsilon=\min\{2^{-15},\delta/[64(\lfloor\sqrt n\rfloor+1)]\}$. Under the native
conditions at radius one and tolerance $\varepsilon$, the automatic driver returns the same
Gram bounds and
$$
\|\mathbf A-\mathbf Q\operatorname{diag}(\mathbf d)\mathbf Q^*\|_2
\le\delta\|\mathbf A\|_2
$$
with probability at least $1-p$. It computes a rounded Frobenius norm of the stored input.
At zero it returns the identity and zero eigenvalues. Otherwise it runs bisection in scaled
units and restores the eigenvalues to the original units. The residual includes input rounding.
[Automatic-scaling corollary](../../NLAlib/Eigensolvers/SpectralBisection/Relative.lean) ·
[Scale and input-rounding bounds](../../NLAlib/Eigensolvers/FrobeniusScaling.lean)

## Cost and numerical conditions

For a monotone superadditive price $T$ bounding multiplication and QR, native work and
sequential span are each at most
$$
(L+1)c(362n^3+146n^2+222n)+L(1587n^3+760n^2+2429n+305)
+1599n^3+818n^2+2509n+680+(L+1)(2c+11)T(n).
$$
Scratch uses at most $6n^2L+32n^2+4nL+7n+2L+24+W(n)$ cells, where $W(n)$ is the maximum
kernel workspace through order $n$. The input and output buffers add $4n^2+n+3$ cells.
For automatic scaling evaluate this count at the schedule for $\varepsilon$. The minimum
depth becomes $5+\lceil\max\{15,\log_2(64(\lfloor\sqrt n\rfloor+1)/\delta)\}\rceil$.
The extra Frobenius pass costs at most $120n^2$ instructions. The binary shifts and output
decoding are outside the native count.
[Counted work](../../NLAlib/Eigensolvers/SpectralBisection/OperationCount.lean) ·
[Norm-stage count](../../NLAlib/Eigensolvers/Schur/NormEstimate.lean)

**Numerical conditions.** With s = `newtonSchulzSteps(p/(12nL(L+1)), β/(16n))`, the cap must
satisfy c ≥ s, and

```text
β ≤ (L−1)²·δ·√p / (52·L²·(2L−1)·√(n·min(n,L+1)·min(n,e))·(2√2·√n + √(log(96·n·min(n,L+1)/p))))
146·n·L·(L+1)·(4μ_M(n) + 10 + 10√n)·u ≤ p·β
2048·(n + s + 1)·(4μ_M(n) + 10 + 10√n)·u ≤ β
16·(4μ_Q(n) + 4√n·(c_N + 1) + 2μ_M(n) + 1)·u ≤ β
```

where μ_M, μ_Q and c_N are the accuracy constants of the machine's matrix multiplication, QR
and normal sampler. Two further conditions bound the machine's absolute-error floor and its
range bound (`hFloor`, `hBound` in the Lean).

**Scope of the counted theorem.**

- The execution and resource bounds hold on every tape. The counted theorem gives simultaneous
  success, cost and accuracy with probability at least $1-p$.
- The polynomial terms of the cost count every instruction that is not a matrix operation,
  each at unit cost, by an upper bound read off the fixed program. A loop over the blocks of a
  level is charged as if every block had order n, so the n³ there overestimates the scalar
  overhead. The last term is the matrix work and uses the actual block sizes.
- T is supplied by the caller; the statement is a bound in terms of it. No fast matrix
  multiplication exponent is asserted.
- The inner program takes a radius R with ‖A‖₂ ≤ R. The relative driver supplies R = 1 after scaling.
- "Accurate floating-point machine" is the hypothesis `FloatMachine.IsAccurate`. It is not IEEE
  arithmetic; a word holds a number of the abstract machine, and a cell is not 64 bits.
- The program is one fixed tree for all n, L and c; the covered sizes are a parameter.

**Translation notes.**

| In the theorem | In the Lean | Where |
|---|---|---|
| n, L, c | `d 0`, `d 1`, `d 2`; the covered sizes are the parameter `domain`, with `hN : 2 ≤ d 0` | |
| A | `decodeMatrix dec (inputMatrix d x)`: buffer 0, 2n² words | [`Resources.lean`](../../NLAlib/Eigensolvers/SpectralBisection/Resources.lean) |
| R, δ, β | `inputRadius dec x`, `inputTolerance dec x`, `inputBeta dec x`: the three words of buffer 1, decoded | [`RunTheorem.lean`](../../NLAlib/Eigensolvers/SpectralBisection/RunTheorem.lean) |
| probability at least 1 − p | `P.real {omega \| ¬ … } ≤ p`: the measure of the failure set is at most p | |
| joint success, costs and accuracy | `Specification.Accepts`: the run returned a state, its scratch, count, work, span and memory are within the specification, and the postcondition holds | [`Ops/Probability.lean`](../../NLAlib/Ops/Probability.lean) |
| the cost bound | the `work` and `span` fields of `countedSpecification` | [`OperationCount.lean`](../../NLAlib/Eigensolvers/SpectralBisection/OperationCount.lean) |
| the storage bounds | the `scratch` and `memory` fields of `workSpecification` | [`WorkSpecification.lean`](../../NLAlib/Eigensolvers/SpectralBisection/WorkSpecification.lean) |
| output accuracy | `StoresApproxDiagonalization dec A (2δR) (δ/3) (2,0) (3,0) m`: buffers 2 and 3 hold the basis and eigenvalues with `IsApproxDiagonalization` | [`ProbabilityTransfer.lean`](../../NLAlib/Eigensolvers/SpectralBisection/ProbabilityTransfer.lean), [`SpectralBisection.lean`](../../NLAlib/Matrix/FinitePrecision/SpectralBisection.lean) |
| the random tape | `roundTape roundUnif roundGaussian (ideal omega)` with `hTape : IsTapeLaw law P ideal` and `hStream`: the ideal tape has independent entries with the uniform and Gaussian laws on their streams, and the program reads their rounded words | [`TapeRounding.lean`](../../NLAlib/Eigensolvers/SpectralBisection/TapeRounding.lean), [`Ops/TapeLaw.lean`](../../NLAlib/Ops/TapeLaw.lean) |
| accurate floating-point machine | `hAcc : FloatMachine.IsAccurate … u floor bound muM muQ cN` | [`Machine.lean`](../../NLAlib/Matrix/FinitePrecision/Machine.lean) |
| T dominates matrix costs | `hMatrix`, `hT`, `hadd` | |
| the numerical conditions | `hDepth`, `hFuel`, `hSteps`, `hBetaMax`, `hSign`, `hStop`, `hDeflate`, `hFloor`, `hBound` | |

The theorem joins three results:
[`countedBisectionAlgorithm`](../../NLAlib/Eigensolvers/SpectralBisection/OperationCount.lean) (total
execution with the explicit work), `measureReal_not_accepts_le_of_wordSpecification` (a
reference failure bound controls the failure of the run) and
`measureReal_not_isApproxDiagonalization_tapeMachine_le` (the failure bound of the rounded
reference computation, the setting of Shah's Theorem 4.2). On every tape the stored output
equals that reference computation; this is the postcondition of `countedBisectionAlgorithm` itself.

## Algorithm and implementation

At an active node with matrix A, radius R, tolerance δ and depth counter ℓ:

```text
if the node has size one:
    return an identity basis and the real diagonal values
if its window is sufficiently small:
    return an identity basis and zero values
choose a shift using the stored uniform sample and radius R/ℓ
B = sign(A - shift I), using capped Newton–Schulz iteration
P+ = (B + I)/2; P- = -(B - I)/2
k+ = clamp(floor(rounded_trace(P+) + rounded_half), 0, size(A))
if k+ is zero or size(A):
    continue with the corresponding shifted child
otherwise:
    form bases Q+ and Q- by sampled projection and QR
    compress A onto each basis and shift the two child matrices
process the children
assemble their computed bases and shifted values
```

Each scalar operation uses the supplied word function, including the computation of one-half
and accumulation of the trace. Matrix multiplication and full QR are matrix-level primitives.
Hermitian shifts, averages, scaling, conjugate transposes, traces, copies, sampling, metadata
writes and bounded conversions remain visible in the tree. Sign and node procedures expand
through frames; neither is an opaque primitive asserting the algorithm's conclusion.

Complex entries use adjacent real and imaginary words, stored by columns. For root size n,
a size-k node owns k slots in its level, each reserving 2n words. Its square matrix uses
2k² words within that reservation. Mathematical slot intervals supply memory separation and
the checked superadditive kernel-cost lemma.

## Total execution and the operation model

[DenseOp](../../NLAlib/Ops/Catalog/Dense.lean) combines scalar arithmetic, dimension literals,
multiplication/QR and explicit draws. Queries compare decoded scalar words or take their
natural floor. A bounded conversion checks its declared bound.

The generated dense functional model gives one jointly realized collection of local contracts.
`solve_writes` assumes these primitive contracts, readable matrix/parameter blocks, live handles,
separate source blocks, writable separate outputs, and exact decoding of natural literals
through `max n 4`. Outputs may overlap the source regions because the final copies follow all
source reads. Under those premises it guarantees total execution, the mathematical word result,
exact tape advancement and release of scoped scratch. It assumes no successful run.

The canonical problem supplies four separate buffers: raw matrix words, three parameter words,
and empty basis/value output capacity. Its initial memory performs no numerical preprocessing.
`matrixWorkBisectionAlgorithm` certifies this same fixed program for every admitted raw input and tape,
with the word result, full instruction count, independent storage bound and matrix-work estimate
below. The admitted root dimensions are at least two; bounded literal exactness and the stated
matrix-cost assumptions are explicit. No premise assumes a WP or successful execution.
The general `boundedBisectionAlgorithm` adapter also supports other supplied resource bounds.

## Resources and their scope

Let n be the root dimension, L the depth parameter and cap the sign-iteration cap.
The certificate uses a monotone superadditive cost T that dominates each matrix primitive's
work at its largest dimension. Each nonleaf node of size k contributes at most
`(2cap + 9)T(k)` matrix-kernel work; reconstruction contributes at most `2T(k)`.
The actual nodes occupy disjoint slot intervals, so their costs sum to at most one root-size
cost per level. The complete bound is

```text
work, sequential span ≤ H(n,L,cap) + (L + 1)(2cap + 11)T(n)
```

Here H is the zero-matrix-work profile applied to `staticBudget`: it retains the conservative
charges for scalar arithmetic, samples, literals, queries, addressing, control flow, frames
and allocation. Matrix work is taken from the actual original-operation count of that same
instrumented execution. The full instruction budget remains conservative. This is a complete
certificate with a partition-sensitive matrix term; it does not assert an optimal total
complexity for fast matrix multiplication.

The matrix-cost domination is global over dimension lists, including empty and all-zero
lists. Superadditivity forces `T(0) = 0`, so matrix costs at those lists must vanish for this
certificate. `bisectionAlgorithm` remains available for the full static manifest without
these additional cost assumptions.

The [independent storage bound](../../NLAlib/Eigensolvers/SpectralBisection/StoragePolynomial.lean)
for n ≥ 2 is

```text
scratch  ≤ 6n²L + 32n² + 4nL + 7n + 2L + 24 + E(n)
resident ≤ 6n²L + 36n² + 4nL + 8n + 2L + 27 + E(n)
```

`E(n) = MatrixOp.workspaceEnvelope W n` is one finite maximum of the chosen matrix-workspace
function W over multiplication triples and QR pairs with dimensions at most n. The fixed
program's static-support proof covers every such call, including all bounded query choices.
W needs neither monotonicity nor a global ceiling. Supplied buffers contribute `4n² + n + 3`
abstract cells to resident capacity. Neither storage polynomial grows with cap.

## Randomness, stopping and numerical accuracy

Every downward level draws n uniform words followed by 4n² Gaussian words, including levels
with no active nodes. The complete solver consumes exactly `(L + 1)(n + 4n²)` words. The
coordinate correspondence accounts for any fixed initial tape position. Independence and
distribution belong to the tape law and are separate from functional execution.

The sign iteration returns its current iterate at its cap. At the depth boundary, the program
writes identity bases and zero values. Both cases produce defined outputs; neither alone
establishes numerical accuracy. The numerical reference theorem requires its stated positive
dimension, Hermitian input, radius, precision, depth, sign-cap, sampler and tape-law assumptions.
The probability transfer retains the same actual output and all resource bounds, and includes
execution or resource failure in its failure event without assuming success.

The numerical bridge retains the original analysis's explicit nonnegative absolute-error floor
and its smallness bound. The standard relative-error specialization uses floor zero. A
bounded-exponent model must separately establish its primitive accuracy and range assumptions.
The resource profile counts abstract scalar cells and operation units. A physical IEEE
implementation additionally needs finite encodings, exceptional-value/comparison semantics
and an interpretation/resource proof; this certificate makes no such hardware claim.
