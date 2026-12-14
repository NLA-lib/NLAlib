# Low-rank ADI for the continuous Lyapunov equation

The alternating direction implicit iteration approximates $AX + XA^H = -Q$.
For $Q = BB^H$, the iterate is a sum of low-rank updates. A factored residual
provides a stopping criterion under strict dissipativity. The
[spectral estimates](LyapunovAdiSpectrum.md) give an a priori budget for Hermitian matrices.

## Sweep and factors

[LyapunovAdi.lean](../../NLAlib/Matrix/Spectral/LyapunovAdi.lean) uses Mathlib matrices over
an `RCLike` field. Construct `AdiShift A` with `⟨shift, pos, isUnit⟩`, where every real shift
$p$ is positive and $A-pI$ is invertible. The adjoint system is then invertible by
`isUnit_conjTranspose_sub_smul_one`.

| Definition | Meaning |
|---|---|
| `adiCayley A p` | $C_p=(A+pI)(A-pI)^{-1}$ using the matrix inverse |
| `adiHalfStep` | Solve $(A-pI)Y=-Q-X_k(A^H+pI)$ |
| `adiSecondHalfStep` | Solve $X_{k+1}(A^H-pI)=-Q-(A+pI)Y$ |
| `adiStep`, `adiIterate` | Compose the half steps and iterate from $X_0=0$ |
| `adiCayleyProduct` | $S_0=I$ and $S_{k+1}=C_{p_k}S_k$ |
| `adiColumn` | $V_k=\sqrt{2p_k}S_k(A-p_kI)^{-1}B$ |

For real $A,B$ and $Q=BB^T$, compare [Benner, Li and Penzl (2008), §4](https://cscproxy.mpi-magdeburg.mpg.de/mpcsc/benner/pub/blp-nlaa.pdf#page=9).
Set their shift in equation (11) to $-p$ and transpose the second equation to get this sweep.
Algorithm 3 updates the column blocks recursively. Here `adiColumn` uses the full Cayley product.
`adiStep_fixed` and `adiStep_sub` give the error identity by induction.
The commutation of $S_k$ with $A$ gives the residual identity using the shared
`lyapunovResidual A X Q` from [LyapunovResidual.lean](../../NLAlib/Matrix/Spectral/LyapunovResidual.lean).
For $Q=BB^H$, `adiCayley_lyapunov_eq` and `adiIterate_succ_eq_add_adiColumn_mul_conjTranspose` give the
increment $V_kV_k^H$. The rank estimate controls growth before any compression.

Residual rank can drop. For $A=-I$, $Q=I$ and $p_0=1$, the shifted matrix $-2I$
is invertible but $C_1=0$. The first sweep gives the exact solution $I/2$ and
zero residual. Every later column block vanishes.

## Interfaces

These identities require a solution witness `hX`. A caller with a strict dissipativity
margin can obtain it from `existsUnique_mul_add_mul_conjTranspose_eq_neg`.
`rank_adiIterate_le_of_hermitianPart_le` supplies this witness directly for the rank bound.
The iteration itself uses only the coefficient, forcing and shifts.

```lean
variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

theorem adiIterate_error {A Q : Matrix n n 𝕜} (s : AdiShift A) {X : Matrix n n 𝕜}
    (hX : A * X + X * Aᴴ = -Q) (k : ℕ) :
    adiIterate A Q s k - X
      = -(adiCayleyProduct A s k * X * (adiCayleyProduct A s k)ᴴ)

theorem lyapunovResidual_adiIterate {A Q : Matrix n n 𝕜} (s : AdiShift A) {X : Matrix n n 𝕜}
    (hX : A * X + X * Aᴴ = -Q) (k : ℕ) :
    lyapunovResidual A (adiIterate A Q s k) Q
      = adiCayleyProduct A s k * Q * (adiCayleyProduct A s k)ᴴ

theorem adiIterate_eq_sum {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} (s : AdiShift A)
    {X : Matrix n n 𝕜} (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    adiIterate A (B * Bᴴ) s k
      = ∑ i ∈ Finset.range k, adiColumn A B s i * (adiColumn A B s i)ᴴ

theorem rank_adiIterate_le {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} (s : AdiShift A)
    {X : Matrix n n 𝕜} (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    (adiIterate A (B * Bᴴ) s k).rank ≤ k * B.rank
```

## A posteriori certificate

[LyapunovAdiCertificate.lean](../../NLAlib/Matrix/Spectral/LyapunovAdiCertificate.lean)
applies `SymmetricGauge.matrixNorm_sub_le_of_lyapunovResidual` to the iterate.
A stopping test can use $(S_kB)(S_kB)^H$ without forming the residual from $X_k$.
The bound holds in every unitarily invariant norm and needs no Hermitian assumption on $A$.

```lean
theorem SymmetricGauge.matrixNorm_adiIterate_sub_le (Phi : SymmetricGauge)
    {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {a : ℝ} (ha : 0 < a)
    (hA : hermitianPart A ≤ (-a) • (1 : Matrix n n 𝕜)) (s : AdiShift A)
    {X : Matrix n n 𝕜} (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    Phi.matrixNorm (adiIterate A (B * Bᴴ) s k - X)
      ≤ Phi.matrixNorm (adiCayleyProduct A s k * (B * Bᴴ) * (adiCayleyProduct A s k)ᴴ)
        / (2 * a)
```

The statements describe exact arithmetic. Complex shifts, truncation of the column
blocks and rounding errors require separate estimates.
