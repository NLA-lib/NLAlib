# Sharp endpoint bounds for higher derivatives

Let $p$ be a real polynomial of degree at most $n$ with $\lvert p(x)\rvert\le M$
throughout $[-1,1]$. The theorem `abs_iterate_derivative_eval_le_prod_of_abs_eq_one`
in `NLAlib.Polynomial.Approximation.MarkovHigher` gives, for $s=\pm1$,

$$
\lvert p^{(k)}(s)\rvert\le M\prod_{j=0}^{k-1}\frac{n^2-j^2}{2j+1}.
$$

The hypothesis on $p$ implies $M\ge0$. When $M=0$, infinitely many roots force $p=0$.
Otherwise, applying Mathlib's Chebyshev extremal theorem to $p/M$ and $-p/M$ gives
the absolute bound at $1$. Reflecting the variable through zero preserves the absolute
derivative value at the opposite endpoint. The coefficient is the real specialization
of `Polynomial.Chebyshev.iterate_derivative_T_eval_one_eq_div`.

## A simultaneous witness

`exists_abs_iterate_derivative_eval_eq_prod` chooses $p=M T_n$ before quantifying
over the derivative order or the endpoint. The parity identity
$T_n(-x)=(-1)^n T_n(x)$ gives the same absolute values at both endpoints for every order.
For example, $T_3(x)=4x^3-3x$ gives the successive absolute values $1,9,24,24$
at both endpoints and zero thereafter.

At $k=0$ the empty product is one. At $k=1$ the coefficient is $n^2$.
For $k>n$, the term indexed by $j=n$ vanishes, as formalized by
`prod_sq_sub_sq_div_eq_zero_of_lt`. This covers constant polynomials as well.
The higher-order estimate here concerns the endpoints only.
