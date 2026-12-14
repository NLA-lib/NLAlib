# Relative spectral bisection with exact kernels

[ExactKernels.lean](../../NLAlib/Eigensolvers/SpectralBisection/ExactKernels.lean)
instantiates the [spectral bisection program](Ops-Spectral-Bisection.md) at the
relative-error driver. The theorem `NLAlib.SpectralBisection.exists_relativeBisection_success`
takes an order $n\ge1$, a rational tolerance $0<\delta\le1$ and a failure probability
$0<p\le1$.

One choice of parameters, interpreter and tape law works for every Hermitian matrix of
order $n$. For each fixed input the probability of returning factors $Q,v$ with
$\|A-Q\operatorname{diag}(v)Q^H\|_2\le\delta\|A\|_2$ and basis error at most $\delta/3$
is at least $1-p$. The success event may depend on the input.

## Choosing the parameters

Set $\varepsilon$ to `bisectionTolerance n δ`. Use the depth
$L=\lceil\log_2(1/\varepsilon)\rceil+5$, take $\beta$ at the upper end of the
admissible interval in `relativeBisection_success`, and use the ceiling of
`newtonSchulzSteps` for the sign iteration budget. The expression for $\beta$ is
positive since $L\ge5$, $n\ge1$ and both tolerances are positive.

The scalar machine is `Ops.exactMachine` and the input rounding map is the identity.
`exists_floatMachine_isAccurate` supplies complex matrix multiplication and QR with zero
error constants in the required range. Both raw random streams are rounded by
`Real.roundNearest t` with unbounded exponents. This is measurable and has countable range.
The error per word is bounded by $2^{-t}$ times the magnitude of the ideal word, and
uniform words stay in $[-1,1]$. The combined sampler and arithmetic interface uses the
conservative common allowance $2\cdot 2^{-t}$ and Gaussian constant $8$ from
`Ops.StdModel.isAccurate_toFloatMachine`. Every precision constraint then holds for
all sufficiently large $t$, since its left side tends to zero and its right side is
positive. The theorem gives existence of a finite precision.

## Interpretation and scope

`Dense.functionalModel` supplies the same operation contracts at each stored input.
Its realization therefore gives a common interpreter. The dense oracle charges each
matrix primitive its largest dimension and assigns zero additional primitive workspace.
These are abstract charges. They do not estimate the cost of implementing exact QR.
`exists_law_distributionStream` and `Ops.exists_isTapeLaw` supply the independent
streams of the required distributions.

The bounded-exponent
[binary128 witness](../../NLAlib/Eigensolvers/SpectralBisection/Instance.lean)
addresses the mathematical reference theorem. It permits gradual underflow and uses
different sampling functions. A bounded-exponent implementation of the relative driver
would also need to justify its scaling and input-loading estimates in that arithmetic.
