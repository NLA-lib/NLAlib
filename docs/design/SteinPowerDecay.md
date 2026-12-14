# Stein residual estimates with transient growth

The discrete equation is $X-AXA^{\mathsf H}=Q$. For a tentative solution $Y$ use the
same residual as the doubling identity, $Q-Y+AYA^{\mathsf H}$. A stable matrix may grow
transiently. For example, a two-by-two matrix with its only nonzero entry equal to 2
above the diagonal has norm 2 and square zero. Its powers satisfy the bounds with
$C=4$ and $r=1/2$.

## Hypotheses and statements

[SteinPowerDecay.lean](../../NLAlib/Matrix/Spectral/SteinPowerDecay.lean) packages the
power bound from [PowerBounds.lean](../../NLAlib/Matrix/Spectral/PowerBounds.lean).
The constructor takes three scalar inequalities and the bound for all natural powers,
including zero. A positive spectral-radius margin supplies the bound via
`exists_forall_specNorm_pow_le_mul_pow`. An ordinary contraction supplies $C=1$.
The power and norm are the existing matrix operations. Mathlib search found no Stein
residual estimate or matching power-decay predicate.

```lean
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
variable {A Q X Y : Matrix n n 𝕜} {C r : ℝ}

structure HasPowerDecay (A : Matrix n n 𝕜) (C r : ℝ) : Prop where
  nonneg : 0 ≤ C
  rate_nonneg : 0 ≤ r
  rate_lt_one : r < 1
  specNorm_pow_le : ∀ k : ℕ, specNorm (A ^ k) ≤ C * r ^ k

theorem HasPowerDecay.matrixNorm_le_of_stein (h : HasPowerDecay A C r)
    (Φ : SymmetricGauge) (hX : X - A * X * Aᴴ = Q) :
    Φ.matrixNorm X ≤ C ^ 2 * Φ.matrixNorm Q / (1 - r ^ 2)

theorem HasPowerDecay.matrixNorm_sub_le_of_stein (h : HasPowerDecay A C r)
    (Φ : SymmetricGauge) (hX : X - A * X * Aᴴ = Q) (Y : Matrix n n 𝕜) :
    Φ.matrixNorm (X - Y) ≤ C ^ 2 * Φ.matrixNorm (Q - Y + A * Y * Aᴴ) / (1 - r ^ 2)
```

The ideal property controls each congruence. The finite identity
`sub_sum_range_pow_mul_mul_conjTranspose` gives a geometric sum plus a remainder
tending to zero. No contraction of the first power is used. When $A=rI$ with
$0\le r<1$, $X=I$ and $Y=0$, the factor $1/(1-r^2)$ is attained.
The top gauge gives the spectral norm via `lpGauge_top_matrixNorm`.

## Consumers

* [SteinDoubling.lean](../../NLAlib/Matrix/Spectral/SteinDoubling.lean) rewrites the
  residual as the propagated forcing and specializes to the original contraction API.
* [SteinPerturbation.lean](../../NLAlib/Matrix/Spectral/SteinPerturbation.lean) applies
  the first estimate to the exact mixed forcing with the two negative coefficient
  terms. Keeping the terms together can detect cancellation before the triangle
  inequality. The data-only contraction bound already uses the sum of the two
  coefficient norms.

These estimates reuse the finite-series and doubling interfaces. A separate iteration or
residual definition would duplicate existing algebra. No solver or arithmetic model
changes are involved.

## Shared bound for one summand

[SteinEquation.lean](../../NLAlib/Matrix/Spectral/SteinEquation.lean) exposes the
formerly private summand estimate as
`SymmetricGauge.matrixNorm_pow_mul_mul_conjTranspose_le`. It now takes a bound $b$
on the individual power $A^j$ and gives $b^2\|Q\|_\Phi$. The contraction proof uses
$b=q^j$ and the transient-growth estimate uses $b=C r^j$. Both use the same argument
for multiplication on the left and right. The spectral-radius corollary
`exists_forall_matrixNorm_sub_le_of_specRadius_lt` chooses a single $C$ before the
gauge or the data are supplied.
