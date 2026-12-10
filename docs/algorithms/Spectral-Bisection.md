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
as specified in [Cost and numerical conditions](#cost-and-numerical-conditions). With the scalar,
multiplication and QR error contracts and independent uniform and Gaussian tape streams, with probability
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
The scheduled entry point also chooses the depth $L=\operatorname{bisectionDepth}(\varepsilon)$,
rounds three quarters of the theorem's upper sign-threshold bound to obtain $\beta$, and takes
the ceiling of the Newton–Schulz budget for this stored value. Its external numerical requests
are $\delta$ and $p$. The host schedule uses real logarithms, square roots and ceilings outside
the native Ops count. The lower-level entry point accepts the caps and sign threshold directly.
[Scheduled driver and accuracy theorem](../../NLAlib/Eigensolvers/SpectralBisection/Schedule.lean) ·
[Automatic-scaling driver with exposed caps](../../NLAlib/Eigensolvers/SpectralBisection/Relative.lean) ·
[Scale and input-rounding bounds](../../NLAlib/Eigensolvers/FrobeniusScaling.lean)

## Cost and numerical conditions

For a monotone superadditive price $T$ bounding multiplication and QR, native work and
sequential span are each at most
$$
10^6(L+1)(c+1)(n+1)^2+(L+1)(2c+11)T(n).
$$
Scratch uses at most $6n^2L+32n^2+4nL+7n+2L+24+W(n)$ cells, where $W(n)$ is the maximum
kernel workspace through order $n$. The input and output buffers add $4n^2+n+3$ cells.
For automatic scaling evaluate this count at the schedule for $\varepsilon$. The minimum
depth becomes $5+\lceil\max\{15,\log_2(64(\lfloor\sqrt n\rfloor+1)/\delta)\}\rceil$.
The extra Frobenius pass costs at most $120n^2$ instructions. The binary shifts and output
decoding are outside the native count.
[Partition-sensitive cost certificate](../../NLAlib/Eigensolvers/SpectralBisection/PartitionCost.lean) ·
[Joint accuracy and resource claim](../../NLAlib/Eigensolvers/SpectralBisection/PartitionClaim.lean) ·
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
- Direct operations include scalar arithmetic, sampling, indexing, control flow and
  reconstruction. The occupied block orders $k_i$ at a depth satisfy $\sum_i k_i\le n$,
  giving $\sum_i k_i^2\le n^2$. This also accounts for scanning empty slots.
- $T(j)$ bounds the ops in one multiplication or full QR with dimensions at most $j$.
  A two-child split makes two full QR calls at its own order. Summing over the actual
  node orders and using superadditivity yields the root-size kernel term.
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
| the cost bound | the `work` and `span` fields of `partitionedSpecification` | [`PartitionCost.lean`](../../NLAlib/Eigensolvers/SpectralBisection/PartitionCost.lean) |
| the storage bounds | the `scratch` and `memory` fields of `workSpecification` | [`WorkSpecification.lean`](../../NLAlib/Eigensolvers/SpectralBisection/WorkSpecification.lean) |
| output accuracy | `StoresApproxDiagonalization dec A (2δR) (δ/3) (2,0) (3,0) m`: buffers 2 and 3 hold the basis and eigenvalues with `IsApproxDiagonalization` | [`ProbabilityTransfer.lean`](../../NLAlib/Eigensolvers/SpectralBisection/ProbabilityTransfer.lean), [`SpectralBisection.lean`](../../NLAlib/Matrix/FinitePrecision/SpectralBisection.lean) |
| the random tape | `roundTape roundUnif roundGaussian (ideal omega)` with `hTape : IsTapeLaw law P ideal` and `hStream`: the ideal tape has independent entries with the uniform and Gaussian laws on their streams, and the program reads their rounded words | [`TapeRounding.lean`](../../NLAlib/Eigensolvers/SpectralBisection/TapeRounding.lean), [`Ops/TapeLaw.lean`](../../NLAlib/Ops/TapeLaw.lean) |
| accurate floating-point machine | `hAcc : FloatMachine.IsAccurate … u floor bound muM muQ cN` | [`Machine.lean`](../../NLAlib/Matrix/FinitePrecision/Machine.lean) |
| T dominates matrix costs | `hMatrix`, `hT`, `hadd` | |
| the numerical conditions | `hDepth`, `hFuel`, `hSteps`, `hBetaMax`, `hSign`, `hStop`, `hDeflate`, `hFloor`, `hBound` | |

The [counted accuracy claim](../../NLAlib/Eigensolvers/SpectralBisection/RunTheorem.lean)
relates the stored execution to the rounded reference computation on the same tape. Shah’s
failure bound controls the probability of the reference event.
The [partition-sensitive claim](../../NLAlib/Eigensolvers/SpectralBisection/PartitionClaim.lean)
uses the same event with the quadratic direct work bound. Both certificates execute the same
fixed program, so they produce the same output on each tape.
[Transfer across certificates](../../NLAlib/Ops/ClaimTransfer.lean)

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
cost per level. The partition-sensitive work and span certificate uses

```text
work, sequential span ≤ 1,000,000 (L + 1)(cap + 1)(n + 1)² + (L + 1)(2cap + 11)T(n).
```

The direct term bounds instructions executed during the downward traversal, terminal scan,
reverse assembly and solver setup. The constant is conservative. The original static
instruction budget still controls finite-backend admission. Both certificates apply
to the same program and tapes.
[Execution count](../../NLAlib/Eigensolvers/SpectralBisection/SolverOperationCount.lean) ·
[Transfer of the accuracy event](../../NLAlib/Eigensolvers/SpectralBisection/PartitionClaim.lean)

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

## Automatic scaling and parameter selection

The counted automatic program takes a Hermitian matrix of stored words, a relative accuracy, a failure
probability, and a random tape. It computes the schedule, copies the input words,
computes the Frobenius scale, and runs the supplied-radius bisection on the scaled
matrix. The returned basis and rescaled eigenvalues are stored in the output buffers.
The zero-scale branch writes the identity basis and zero eigenvalues.
`AutomaticProfile.run_success` applies the relative-error and success-probability
guarantee to this counted call, with residual measured against the decoded stored input. [Accuracy theorem](../../NLAlib/Eigensolvers/SpectralBisection/AutomaticAccuracy.lean)

The operation model declares exponent limits for the two scalar inputs. If the
accuracy is at least $2^{-a}$ and the failure request is at least $2^{-b}$, the
computed depth is at most $n+a+20$ and the computed iteration cap is at most
$8a+16n+4b+200$. These are bounds used by index queries. The program computes
the actual depth and cap from the requests. The model also prices each elementary
parameter operation, including logarithms, rounding, and exponent extraction.

`AutomaticProfile.run_resources` bounds the full operation count, work, and peak
resident storage of completed runs. Its work bound uses the static count of
the full program with the model's primitive prices.
For $H=n+a+20$, `AutomaticProfile.run_peak_le` bounds peak memory by
$6n^2H+38n^2+4nH+8n+2H+33+W$ cells, where $W$ bounds the workspace of a
single active primitive.
[Program and resource bounds](../../NLAlib/Eigensolvers/SpectralBisection/AutomaticProgram.lean) ·
[Peak memory certificate](../../NLAlib/Eigensolvers/SpectralBisection/AutomaticStorage.lean) ·
[Schedule index bounds](../../NLAlib/Eigensolvers/SpectralBisection/ScheduleCapacity.lean)

The scalar-linked version uses the packed classical product and full Givens QR from the
existing dense link table. Its resource theorem bounds total work, rounded real flops, and
peak memory on the expanded program. An addition, subtraction, multiplication, or division
of rounded real words counts as one real flop. Square roots and exact parameter functions
have their own instruction counts and prices. The accuracy transfer uses the error contracts
of the linked kernels. [Scalar-linked program](../../NLAlib/Eigensolvers/SpectralBisection/AutomaticScalar.lean)
