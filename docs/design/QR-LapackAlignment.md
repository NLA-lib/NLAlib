# QR and LAPACK reflector alignment

Status: reviewed first implementation, 2026-12-01. No existing theorem, certificate, operation
contract or program changes. The first slice is mathematical compact storage, not a stored QR
implementation.

## Sources and audit

The existing `Householder.lean` implements Hermitian involutions over `RCLike`, using a phase
aligned with the first coordinate. Mathlib searches for Householder/elementary reflectors found
no compact matrix representation; `Submodule.reflection` concerns subspace reflections and is
not the packed coefficient/tail format. Reuse Mathlib's `Matrix.vecMulVec`, `Function.update`,
conjugate transpose and existing NLAlib Householder/unitary theorems.

Official LAPACK sources:
- https://netlib.org/lapack/double/dlarfg.f
- https://netlib.org/lapack/complex16/zlarfg.f
- https://netlib.org/lapack/double/dgeqr2.f
- https://netlib.org/lapack/double/dgeqrf.f
- https://netlib.org/lapack/double/dormqr.f

GEQR2/GEQRF keep R on/above the diagonal, reflector tails below, and scalar coefficients in
TAU. Each vector has zeros before its pivot and an implicit unit pivot. Q is the ordered
product H(1)...H(k), k=min(m,n). GEQRF adds blocked LARFT/LARFB updates and workspace policy;
those operational details are outside this first slice. ORMQR applies that product or its
transpose on either side. Complex UNMQR uses conjugate transpose.

DLARFG chooses beta=-sign(alpha)*norm([alpha;x]), taking sign(0)=+1. It returns tau=0 when
the tail is zero. ZLARFG instead makes beta real and generally has complex tau and a
non-Hermitian H; it clears by Hᴴ. Therefore the existing phase-based Hermitian reflector is
not identical to complex LARFG, and a nonzero real vector with zero tail also has different
identity/sign behavior. Existing general QR results remain valid. LARFGP is a different routine
and is not substituted for LARFG. Safe-minimum rescaling and IEEE behavior are not proved here.

## Objects and consumers

One new topic `Matrix/Factorizations/HouseholderCompact.lean` owns:

| Name | Meaning | Bridge |
|---|---|---|
| `elementaryReflector v tau` | I-tau*v*vᴴ | Mathlib `Matrix.vecMulVec` |
| `compactReflectorVector p tail` | tail with implicit unit pivot | `Function.update` |
| `compactReflector p tail tau` | elementary reflector of implicit-unit vector | definitions above |
| `packedReflectorVector A p j` | below-diagonal column with zero prefix and unit head | Matrix columns |
| `packedReflector A p j tau` | compact GEQR2-format reflector | `elementaryReflector` |

No new mathematical predicate or runtime model. In particular arbitrary tau does not imply
unitarity. The complex adjoint conjugates tau. Future scalar Householder kernels and compact-Q
application consume these identities; the normalized-vector bridge allows existing proven
Householder clearing/unitarity results to be reused immediately.

Representative statements (all generic `[RCLike 𝕜]`, finite decidable index m):

```lean
elementaryReflector v tau *ᵥ x = x - tau • (star v ⬝ᵥ x) • v
(elementaryReflector v tau)ᴴ = elementaryReflector v (star tau)
compactReflector p tail ((2 / ‖WithLp.toLp 2
  (compactReflectorVector p tail)‖ ^ 2 : ℝ) : 𝕜) =
  householder (compactReflectorVector p tail)
```

For `v p ≠ 0`, normalize by `(v p)⁻¹ • v`, then use `householder_smul` to identify the
compact matrix with `householder v`. This is normalization of the existing reflector, not a
claim that its phase equals ZLARFG. Packed decoding uses ordered `Fin` indices because the
zero prefix/below-diagonal suffix are meaningful. Row and column positions are explicit `p : Fin m` and `j : Fin n`; GEQR2 uses matching
positions. Empty panels have no valid pivot and require no special junk theorem.

## Proof reuse and next slices

Matrix action and adjoint use Mathlib's rank-one matrix lemmas directly. Normalization uses
`householder_smul`, and unitarity uses `hasOrthonormalCols_householder`. No foundational or
ForMathlib additions are needed. New API docstrings explicitly distinguish representation,
unitarity and generator conventions.

After review/checking, a real DLARFG-style generator may use the stable beta, explicit zero-tail
identity, tau=(beta-alpha)/beta and normalized tails; it needs a clearing theorem and sign/tie
lemmas before it can support any stored QR claim. Complex LARFG requires its own real-beta
adjoint-clearing proof rather than reusing the Hermitian generator as though identical.

## Givens audit and existing-file additions

Official DLARTG/ZLARTG documentation specifies a real cosine, identity for a zero second entry,
and a phase-bearing cleared coordinate (real sign for DLARTG). Existing `givensCoeffs` instead
returns a nonnegative real cleared coordinate, allowing complex cosine. Add module-level notes
only to existing `Householder.lean` and `Givens.lean`; their mathematical definitions and all
certificates are unchanged. No assertion of LAPACK's rescaling safety is made.

https://netlib.org/lapack/explore-html/da/dd3/group__lartg.html

## Reviewed second slice

`Matrix/Factorizations/HouseholderReal.lean` defines `realHouseholderBeta x p` and
`realHouseholder x p`: explicit zero-tail identity and otherwise the existing stable-sign
reflector. Its exact clearing theorem is
`realHouseholder x p *ᵥ x = realHouseholderBeta x p • Pi.single p 1`;
its orthonormal-column theorem includes zero input. A negative head chooses positive beta;
a nonnegative head chooses negative beta, except the identity branch retains alpha.
This matrix-level correspondence does not yet establish the alternate coefficient formula
`tau=(beta-alpha)/beta` or LAPACK finite-range rescaling. No new hypothesis interface.

The second slice also proves the stable normalization denominator magnitude
`|householderVector x p p| = |x p| + ‖WithLp.toLp 2 x‖` and uses it to show that every
nonzero-tail `realHouseholder` equals its normalized `compactReflector`. These additions are
about the existing matrix generator; no generic scalar helper or model is introduced.
