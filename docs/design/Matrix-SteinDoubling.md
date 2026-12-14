# Doubling for the discrete Stein equation

[SteinDoubling.lean](../../NLAlib/Matrix/Spectral/SteinDoubling.lean) computes partial sums for
$X-AXA^H=Q$ by repeated squaring. It imports the
[finite and infinite Stein series](Matrix-SteinEquation.md). Both inputs are square matrices over
an `RCLike` field with the same finite index type, which may be empty. The forcing $Q$ may be
indefinite or non-Hermitian.

## State and invariant

| Vocabulary | Type | Meaning |
|---|---|---|
| `NLAlib.steinDoubling A Q k` | `Matrix n n 𝕜 × Matrix n n 𝕜` | Propagator and partial sum after $k$ doublings |

Both updates read the previous pair. Initializing the sum at $Q$ counts the first term before
any doubling.

$$
(P_0,X_0)=(A,Q),\qquad
(P_{k+1},X_{k+1})=(P_kP_k,\ X_k+P_kX_kP_k^H).
$$

For $N=2^k$, `steinDoubling_eq` gives

$$
P_k=A^N,\qquad X_k=\sum_{j=0}^{N-1} A^j Q(A^H)^j.
$$

Indeed, the old sum accounts for the first $N$ terms and conjugation by $A^N$ gives
the next $N$. The proof uses `sum_range_pow_mul_mul_conjTranspose_add` with equal lengths.
The recursion uses only matrix products, addition and conjugate transpose. The results
describe exact arithmetic and carry no floating-point or operation-count guarantee.

## Error, residual and stopping

The residual sign follows the forcing minus the Stein operator applied to the iterate.
The first identity holds for all inputs. The second requires a solution $X$.

$$
Q-X_k+AX_kA^H=P_kQP_k^H,\qquad X-X_k=P_kXP_k^H.
$$

These are `sub_steinDoubling_add_mul_steinDoubling_mul_conjTranspose` and
`sub_steinDoubling`. If $P_k=0$, the sum is already exact.
For $\rho(A)<1$, `tendsto_steinDoubling` proves convergence to the Stein series by taking the
subsequence of lengths $2^k$ in the convergent partial sums.

For a quantitative stopping test assume $\|A\|_2\le q<1$. For every symmetric gauge $\Phi$,
`SymmetricGauge.matrixNorm_tsum_sub_steinDoubling_le` bounds the error to the infinite sum.
`SymmetricGauge.matrixNorm_sub_steinDoubling_le` instead bounds the error to a solution
using the residual as forcing for the error equation. By uniqueness, both estimates apply
to the same solution.

$$
\|X-X_k\|_\Phi\le\frac{q^{2\cdot 2^k}\|Q\|_\Phi}{1-q^2},\qquad
\|X-X_k\|_\Phi\le\frac{\|P_kQP_k^H\|_\Phi}{1-q^2}.
$$

For example, with scalar $A=1/2$, $Q=1$ and $q=1/2$, one doubling gives
$P_1=1/4$ and $X_1=5/4$. The solution is $4/3$, so the error $1/12$ equals both bounds.
A stable nonnormal matrix can have spectral norm above one. In that case the convergence
theorem still applies and the displayed quantitative hypotheses may fail.

For such a matrix a [geometric envelope](SteinPowerDecay.md)
$\|A^j\|_2\le C r^j$ with $C\ge0$ and $0\le r<1$ supplies a stopping test.
`HasPowerDecay.matrixNorm_sub_steinDoubling_le` gives

$$
\|X-X_k\|_\Phi\le\frac{C^2\|P_k QP_k^H\|_\Phi}{1-r^2}.
$$

Setting $C=1$ and $r=q$ recovers the contraction estimate.
