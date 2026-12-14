# Nonnormal Krylov bounds and stable matrix equations

## GMRES

`gmresCycleIterate` composes the existing exact `gmresIterate` with a fixed cycle length.
`gmresPartialCycleIterate` adds one final partial cycle. The generic cycle bound
`norm_sub_mulVec_gmresCycleIterate_le_pow` consumes a uniform one-cycle residual estimate.
The resolvent-contour bound now supplies such an estimate alongside the field-of-values and
residual-polynomial bounds. No new residual-minimization interface is needed.

Fixed left preconditioning minimizes the transformed residual. The true-residual bound uses the
norms of the preconditioner and its inverse. Fixed right preconditioning gives an identity between
the true and transformed residual vectors. With an invertible right preconditioner, transforming
the starting guess back recovers the supplied iterate. The residual-gap theorems keep basis,
Arnoldi, initialization, least-squares and reconstruction hypotheses visible so a rounded
execution proof can discharge them.

The residual audit accepts an independently recomputed product $y$ with error bounded by
$\delta\|x\|$ and a stored residual within $\eta$ of $b-y$. For each decoded norm $\nu$ with
relative error at most $\rho<1$, the true norm is at most $\nu/(1-\rho)$. The Ops bridge
`norm_sub_mulVec_le_of_isNrm2Err` uses the residual and iterate norm contracts and a decoded
upper bound $U$ satisfying
$$\frac{\nu_r}{1-\rho_r}+\eta+\delta\frac{\nu_x}{1-\rho_x}\le U\le \tau$$
to certify $\|b-Ax\|\le\tau$. The caller must justify the product and subtraction errors,
the rounded upper bound and the comparison for the actual execution.

## Matrix equations

`IsHurwitzStable` uses the complex spectrum for both scalar fields. The exponential decay proof
uses Schur form and a discrete power bound on the sampled semigroup. The operator norm can
require a slower decay rate than the spectral radius when a Jordan block produces polynomial
growth multiplying the exponential. Hurwitz stability also gives Stein
solvability for every positive sample interval. Continuous existence and uniqueness over
`ℂ` use the Sylvester characteristic-polynomial criterion. The Bochner integral of
`lyapunovOrbit` solves the continuous equation, preserves positive semidefiniteness, and yields
the spectral-norm residual bound with factor $M^2/(2\mu)$ from the exponential envelope.
For positive definite forcing, the solution is positive definite. A null vector of the
positive semidefinite solution would have zero quadratic form against the forcing by the
Lyapunov equation. `posDef_lyapunovIntegral` uses the existing semigroup envelope, with
no additional spectral assumptions.

Orthonormal compression identifies the compressed residual of a lifted solution and preserves
the ambient dissipativity bound. Solvability of the compressed equation requires a separate
argument. For example, the Hurwitz matrix $\begin{pmatrix}-1&2\\0&-1\end{pmatrix}$ compresses to
zero along the unit vector $(1,1)/\sqrt{2}$, so identity forcing gives an inconsistent equation.

For a rectangular Sylvester equation with separated triangular factors over a field,
`IsSeparated.mul_sub_mul_solve` proves that back substitution gives zero residual.
The same separation predicate compares every diagonal entry of the first factor to every
diagonal entry of the second, even for different sizes. `Sylvester.solve` visits rows in descending
order and columns in ascending order, using `Sylvester.solveEntry` for each scalar pivot.
`IsSeparated.mul_sub_mul_solve_of_schur` transports that guarantee through supplied unitary
Schur forms. Both statements concern exact arithmetic.

## Resolvent contours

The resolvent is the matrix shifted inverse. The circle estimates use Mathlib's oriented
`circleIntegral`. The polynomial identity for complex matrices of positive size uses the analytic
resolvent, deforms the circle outward, and evaluates the normalized resolvent integral from its
large-radius estimate. The polynomial bound then applies to exact and restarted GMRES when the
open disk contains the spectrum. The least singular value on the circle must strictly exceed
the positive margin $\varepsilon$ in the pseudospectral bound. If $\lambda$ is an enclosed
eigenvalue, the boundary point nearest $\lambda$ has least singular value bounded by
$r-\lvert\lambda-c\rvert$
by testing on a unit eigenvector. Consequently $r/\varepsilon>1$ in the margin estimate.
For a unit prefactor, use `forall_specNorm_exp_smul_le_iff` with a Hermitian-part bound.

The polynomial factor can still give strict contraction, even for a defective matrix.
Take $\mathbf{A}=2\mathbf{I}+\mathbf{N}$ with $\mathbf{N}$ a two-by-two matrix whose only
nonzero entry is $1/8$ in the upper right. On $\lvert z-2\rvert=1$, the reverse triangle inequality
gives $\|(z\mathbf{I}-\mathbf{A})\mathbf{v}\|\ge 7/8$ for every unit vector. Thus
$\varepsilon=3/4$ is admissible, and $p(z)=1-z/2$ has modulus $1/2$ on this circle.
For any cycle length at least one, the resulting GMRES residual bound after $j$ cycles is
$(2/3)^j$ times the initial residual norm.

The exponential estimate currently uses scalar Cauchy formulas
transported through a diagonalization. The half-plane gain bounds the resolvent on circles contained
in the open right half-plane. Such circles cannot enclose the spectrum in positive dimension
under a finite gain bound. Approaching a right-half-plane eigenvalue through nonspectral
points would make the resolvent norm unbounded while the gain estimate stays bounded.
General exponential contour bounds and the sharp Kreiss theorem are subsequent work.
