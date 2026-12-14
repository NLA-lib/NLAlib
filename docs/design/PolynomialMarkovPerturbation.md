# Markov perturbation bounds for Hermitian matrix polynomials

Let $\mathbf{A}$ and $\mathbf{B}$ be Hermitian matrices of the same size over the real
or complex numbers. Suppose both spectra lie in $[a,b]$ with $a<b$, and a real polynomial
$p$ of degree at most $n$ satisfies $\lvert p(t)\rvert\le M$ throughout this interval.
Then <!-- value polynomialDerivativeFactor n -->
$$
\|p(\mathbf{A})-p(\mathbf{B})\|_{\mathsf{F}}
\le \frac{2n^2 M}{b-a}\|\mathbf{A}-\mathbf{B}\|_{\mathsf{F}}.
$$

## Supplying an interval

`Matrix.IsHermitian.frobNorm_aeval_sub_aeval_le` takes Hermitian symmetry and the two
spectral inclusions directly. For inputs specified by the order bounds
$a\mathbf{I}\preceq\mathbf{A}\preceq b\mathbf{I}$ and
$a\mathbf{I}\preceq\mathbf{B}\preceq b\mathbf{I}$, use
`NLAlib.frobNorm_aeval_sub_aeval_le_of_le_smul_one`. The order bounds give
Hermitian symmetry and imply the inclusions via `NLAlib.spectrum_subset_Icc_of_le`.

## Why the coefficient is independent of dimension

`NLAlib.abs_eval_sub_eval_le_of_forall_abs_eval_le` gives the scalar Lipschitz constant
`polynomialDerivativeFactor n * M / (b - a)`. Applying
`Matrix.IsHermitian.frobNorm_cfc_sub_cfc_le_of_lipschitzOnWith` on the common interval
preserves the constant, even for matrices that do not commute. Polynomial evaluation
agrees with the functional calculus by `Matrix.IsHermitian.cfc_eq_aeval_of_forall_eval_eq`.
When $n=0$, the two matrix values coincide because the polynomial is constant.

The estimate concerns the Frobenius norm. No spectral-norm perturbation bound is claimed.
