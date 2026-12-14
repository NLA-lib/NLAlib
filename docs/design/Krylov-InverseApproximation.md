# Inverse action by Krylov approximation

Suppose the Hermitian matrix $\mathbf{A}$ has spectrum in $[a,a']$ with $0<a<a'$.
The lower bound gives invertibility. The endpoints can be loose, so even a matrix with
one distinct eigenvalue admits such an interval. Write
$\rho=(\sqrt{a'}-\sqrt a)/(\sqrt{a'}+\sqrt a)$.

## Choosing an approximation

`Matrix.IsHermitian.exists_degree_lt_specNorm_inv_sub_aeval_le` supplies one real polynomial
$p$ of degree below $q$ with
$\|\mathbf{A}^{-1}-p(\mathbf{A})\|_2\le (2/a)\rho^q$.
The polynomial is chosen before the right-hand side. The proof applies the Hermitian
functional calculus to the uniform error in `NLAlib.exists_degree_lt_isUniformApproxOn_inv`.

For each right-hand side $\mathbf{b}$, the vector $p(\mathbf{A})\mathbf{b}$ belongs to
$\mathcal{K}_q(\mathbf{A},\mathbf{b})$. The theorem
`Matrix.IsHermitian.exists_mem_krylovSpace_norm_inv_mulVec_sub_le` gives a vector there
with Euclidean error at most $(2/a)\rho^q\|\mathbf{b}\|$. At $q=0$ the vector is zero.

## Zero-start conjugate gradients

`Matrix.IsHermitian.norm_inv_mulVec_sub_cgIterate_le` concerns the specific vector
$\mathsf{cgIterate}(\mathbf{A},\mathbf{b},\mathbf{0},q+1)$ in exact arithmetic. The
Lanczos functional approximation estimate bounds its Euclidean error by twice the
degree-$q$ minimax error times $\|\mathbf{b}\|$. Substitution of
`NLAlib.minimaxError_inv_le` gives $(4/a)\rho^{q+1}\|\mathbf{b}\|$. The additional factor
of two comes from bounding errors on both the original and compressed spectra. This
argument makes no optimality claim for the prefactor.

For example, with spectrum in $[1,4]$, $\rho=1/3$. At three steps the Krylov space
contains a vector with error at most $2\|\mathbf{b}\|/27$, and the zero-start iterate
has error at most $4\|\mathbf{b}\|/27$ by the second argument.
