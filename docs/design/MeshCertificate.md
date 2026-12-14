# Finite mesh certificates for polynomial approximation

To certify a candidate $q$ against a target $f$, suppose their difference is a real polynomial
of degree at most $n$. For $a<b$ and $n>0$,
choose <!-- value polynomialDerivativeFactor n --> $h=(b-a)/(2n^2)$ and sample $a+ih$
for $i=0,\ldots,2n^2$. If every sampled absolute error is at most $\varepsilon\ge0$,
then $\lvert f(x)-q(x)\rvert\le2\varepsilon$ throughout $[a,b]$.

`NLAlib.isUniformApproxOn_of_meshPoints` takes a finite set of inequalities and returns a
`Metric.IsUniformApproxOn` guarantee. Both inputs are polynomials. The theorem needs the
degree bound on their difference, so cancellation of high terms can reduce the sample count.
A caller using floating-point samples must justify the bounds on the exact sample values.

## Why half a step suffices

Write $p=f-q$ and let $S$ be the maximum of $\lvert p\rvert$ on $[a,b]$.
Continuity and compactness give a maximizer $x_0$. Suppose a sample $y$ in the interval
is within distance $r$ of $x_0$. The sharp interval Markov estimate
gives <!-- value polynomialDerivativeFactor n -->
$$
S\le \lvert p(y)\rvert + \frac{2n^2r}{b-a}S.
$$

For any finite grid covering the interval with radius $r$, `abs_eval_le_div_of_mesh`
therefore gives a bound of $\varepsilon/(1-\theta)$ when $\theta=2n^2r/(b-a)<1$.
For equally spaced samples including both endpoints, rounding $(x_0-a)/h$ to the nearest
index gives $r=h/2$. At the stated spacing, $\theta=1/2$.

## Grid and edge cases

* `meshPoints a h N` is the finite image of the indices $0,\ldots,N$ under $i\mapsto a+ih$.
  For nonzero $h$ it has exactly $N+1$ points by `card_meshPoints`.
* `meshSpacing a b n` is the interval length divided by `polynomialDerivativeFactor n`.
  For $n>0$, `two_mul_sq_mul_meshSpacing` proves that the final sample is $b$.
* At $n=0$ the spacing is zero and the grid consists of $a$. A single value gives the
  exact bound $\varepsilon$ for a constant error. For $b\le a$, the interval is a
  singleton or empty. `abs_eval_le_of_degree_zero_or_le` covers both cases without loss.
