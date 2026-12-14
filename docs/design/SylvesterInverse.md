# Inverse and residual bounds for the Hermitian Sylvester equation

For Hermitian matrices $\mathbf{A}$ and $\mathbf{B}$ of orders $m$ and $n$, consider
$\mathbf{A}\mathbf{X}-\mathbf{X}\mathbf{B}=\mathbf{C}$ with $m$-by-$n$ unknown and
right-hand side. The orders can differ, and each matrix may have repeated eigenvalues.

## Solvability

`Matrix.IsHermitian.existsUnique_mul_sub_mul_eq_of_eigenvalue_ne` assumes
$\lambda_i(\mathbf{A})\ne\lambda_j(\mathbf{B})$ for every valid pair of indices.
The homogeneous equation then has only the zero solution. The Sylvester map acts on the
finite-dimensional space of rectangular matrices, so injectivity gives surjectivity.
This argument works over both the real and complex numbers.

## Error certificate

Suppose $\lvert\lambda_i(\mathbf{A})-\lambda_j(\mathbf{B})\rvert\ge\delta>0$
for all cross pairs. For the exact solution $\mathbf{X}$ and any approximation
$\mathbf{Y}$, the separation theorem applied to their difference gives

$$
\|\mathbf{Y}-\mathbf{X}\|_{\mathsf{F}}
\le \frac{\|\mathbf{A}\mathbf{Y}-\mathbf{Y}\mathbf{B}-\mathbf{C}\|_{\mathsf{F}}}{\delta}.
$$

`Matrix.IsHermitian.frobNorm_sub_le_frobNorm_div_of_mul_sub_mul_eq` gives this error bound.
`Matrix.IsHermitian.existsUnique_mul_sub_mul_eq_and_frobNorm_le` packages solvability
with the bound $\|\mathbf{X}\|_{\mathsf{F}}\le\|\mathbf{C}\|_{\mathsf{F}}/\delta$.

The coefficient is sharp even in dimension one. With $\mathbf{A}=\delta\mathbf{I}$,
$\mathbf{B}=\mathbf{0}$ and $\mathbf{X}=\mathbf{I}$ the gap is exactly $\delta$ and
$\mathbf{C}=\delta\mathbf{I}$ attains equality. This witness is formalized in
`NLAlib.exists_frobNorm_eq_frobNorm_mul_sub_mul_div`.
