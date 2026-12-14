# Polynomial Lipschitz estimates for finite-precision Lanczos

Design, 2026-11-04. Supporting material for the requested computed matrix-function vector bound.
No new mathematical object or hypothesis interface is introduced. Polynomial bounds use ordinary
real polynomials and `LipschitzOnWith`; matrix functions use Mathlib `cfc`.

## Statements and consumers

The derivative theorem in `Polynomial/Approximation/Markov.lean` gives
$\lvert p'(x)\rvert\le 2n^2 M/(b-a)$ if $a<b$, $M\ge0$, $\deg p\le n$ and
$\lvert p(t)\rvert\le M$ throughout $[a,b]$. The transported Chebyshev polynomial
attains the coefficient at the right endpoint. The same coefficient gives the Lipschitz
bound by the mean value theorem. This supplies the precision-dependent remainder in
`Krylov/FinitePrecision/LanczosFunctions.lean` without a Lipschitz hypothesis on the
target function.

## The unit interval

Write $x=\cos\theta$. For a degree bound $n\ge1$, the identity

$$p(\cos(\theta-t))-p(\cos(\theta+t))=2\sin(t)q(\cos t)$$

defines an odd part with $\deg q\le n-1$ and $q(1)=\sin(\theta)p'(x)$.
`BernsteinOdd` constructs the polynomial together with the even part.
At $t_i=(2i+1)\pi/(2n)$ the two values on the left have modulus at most one.
Thus $\lvert q(\cos t_i)\rvert\le 1/\sin t_i=(-1)^i U_{n-1}(\cos t_i)$,
using the nodes from `BernsteinNodes`. At one, the interpolation weights alternate in
sign. The comparison in `BernsteinComparison` now bounds $\lvert q(1)\rvert$ by
$U_{n-1}(1)=n$. Squaring gives $(1-x^2)p'(x)^2\le n^2$.

This implies Markov's bound wherever $1-x^2\ge1/n^2$. On either endpoint strip
$1-\lvert x\rvert\le 2/(3n^2)$, `MarkovStrip` uses the signs of the derivatives
of the Lagrange basis at the Chebyshev extrema and the endpoint theorem from
`MarkovEndpoint`. The regions overlap for $n\ge2$. The affine derivative argument
already handles degrees zero through two. Affine transport and scaling give the
interval result, with a separate proof for $M=0$.

## Matrix application

In `Matrix/Functions/HermitianCalculus.lean`, generalize the existing Frobenius Lipschitz
functional-calculus theorem to an arbitrary NNReal Lipschitz constant on a common set containing
both spectra:

```lean
theorem Matrix.IsHermitian.frobNorm_cfc_sub_cfc_le_of_lipschitzOnWith
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAs : spectrum ℝ A ⊆ s) (hBs : spectrum ℝ B ⊆ s)
    (hf : LipschitzOnWith ℓ f s) :
    frobNorm (cfc f A - cfc f B) ≤ (ℓ : ℝ) * frobNorm (A - B)
```

The old globally 1-Lipschitz theorem becomes a one-line specialization. This reuses its
unitary-eigenbasis proof and exposes the more general statement needed for polynomial
perturbation, with no twin proof. Both fields and arbitrary finite matrix index types remain
supported. The consumer is the physical-vector perturbation term after orthonormal dilation.

The registered irreducible coefficient `polynomialDerivativeFactor n` is now
`2*n^2`. Consumers retain their expressions in terms of this factor. The smaller
coefficient directly relaxes the precision requirement in those bounds.
