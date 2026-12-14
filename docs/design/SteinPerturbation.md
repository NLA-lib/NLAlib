# Perturbing a discrete Stein equation

[SteinPerturbation.lean](../../NLAlib/Matrix/Spectral/SteinPerturbation.lean) compares
two solutions when both the coefficient and forcing change. Write $B=A+E$ and suppose

$$
X-AXA^{\mathsf H}=Q, \qquad
X'-BX'B^{\mathsf H}=Q'.
$$

The matrices are square over an `RCLike` field. Neither forcing needs to be Hermitian
or positive. The coefficient change is additive and can be rank deficient.

## Sign of the perturbation

Set $D=X-X'$. Expanding the difference of the two forcing terms gives

$$
Q-Q' = D-ADA^{\mathsf H}
     + EX'A^{\mathsf H}+BX'E^{\mathsf H}.
$$

Thus the forcing for $D$ at coefficient $A$ is
$R=(Q-Q')-(EX'A^{\mathsf H}+BX'E^{\mathsf H})$.
For a scalar check, take $A=0$, $B=1/2$ and $Q=Q'=1$. Then $X=1$ and $X'=4/3$,
so $D=R=-1/3$. The second mixed term contains the part quadratic in $E$.

## Two bounds

For any symmetric gauge $\Phi$, the ideal property bounds
$\|UX'V^{\mathsf H}\|_\Phi$ by $\|U\|_2\|X'\|_\Phi\|V\|_2$.
If $\|A\|_2\le q<1$, applying the
[Stein series estimate](../../NLAlib/Matrix/Spectral/SteinEquation.lean)
to $D$ yields

$$
\|D\|_\Phi \le
\frac{\|Q-Q'\|_\Phi + \|E\|_2(\|A\|_2+\|B\|_2)\|X'\|_\Phi}{1-q^2}.
$$

This estimate applies to any supplied solution $X'$, even if $B$ is expansive.
If also $\|B\|_2\le q'<1$, applying the same estimate to $X'$ gives

$$
\|D\|_\Phi \le
\frac{\|Q-Q'\|_\Phi +
\|E\|_2(\|A\|_2+\|B\|_2)\|Q'\|_\Phi/(1-(q')^2)}{1-q^2}.
$$

Both denominators are positive because the spectral norms are nonnegative. A spectral
radius below one ensures solvability but need not give the norm bounds used here.
For $E=0$ only the forcing difference remains. For $Q=Q'$ only the coefficient
change remains. At $q=0$, $A=0$ and $D=R$. Empty matrices are allowed throughout.

## Retaining cancellation

The [power-decay estimate](SteinPowerDecay.md) allows transient growth.
If $\|A^j\|_2\le C r^j$ for all $j\ge0$, with $C\ge0$ and $0\le r<1$,
`HasPowerDecay.matrixNorm_sub_le_of_stein_perturbation` gives

$$
\|D\|_\Phi\le C^2\|R\|_\Phi/(1-r^2).
$$

For example, let $A=0$, $B=1/2$, $Q=1$ and $Q'=3/4$. The two scalar
solutions both equal one. Here $R=0$ because the coefficient term $1/4$
cancels the forcing difference. The separate norm bounds lose this cancellation.
The contraction estimate above follows by taking $C=1$, $r=q$ and applying the
triangle inequality to $R$.
