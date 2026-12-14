# Spectral bounds for Lyapunov ADI

[LyapunovAdiConvergence.lean](../../NLAlib/Matrix/Spectral/LyapunovAdiConvergence.lean)
specializes the [ADI iteration and certificate](LyapunovAdi.md) to Hermitian $A$
with real spectrum in $[-b,-a]$, where $0<a\le b$. The endpoints passed to
`adiContractionRatio` are signed. For a positive shift $p$ the scalar factor is

$$
\rho_p=\max\left\{\left|\frac{p-b}{p+b}\right|,
                       \left|\frac{p-a}{p+a}\right|\right\}.
$$

## From the spectrum to one sweep

`Matrix.IsHermitian.isUnit_sub_smul_one_of_spectrum` excludes positive shifts from the spectrum.
`AdiShift.ofSpectrum` turns a positive schedule into admissible shifts.
`Matrix.IsHermitian.adiCayley_eq_cfc` uses Mathlib's `cfc_mul`, `cfc_inv` and
`Matrix.nonsing_inv_eq_ringInverse` to identify the matrix transform with
the continuous functional calculus of $x\mapsto(x+p)/(x-p)$.
`abs_div_add_sub_le_adiContractionRatio` bounds this function on the interval.
`Matrix.IsHermitian.specNorm_cfc_le` transfers the bound to the spectral norm.

```lean
variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

def AdiShift.ofSpectrum {A : Matrix n n 𝕜} (hA : A.IsHermitian) {b a : ℝ} (ha : 0 < a)
    (hspec : spectrum ℝ A ⊆ Set.Icc (-b) (-a)) (p : ℕ → ℝ) (hp : ∀ k, 0 < p k) : AdiShift A

theorem _root_.Matrix.IsHermitian.specNorm_adiCayley_le_of_spectrum {A : Matrix n n 𝕜} (hA : A.IsHermitian) {b a p : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hspec : spectrum ℝ A ⊆ Set.Icc (-b) (-a)) :
    specNorm (adiCayley A p) ≤ adiContractionRatio (-b) (-a) p
```

## Residual and error after several sweeps

`specNorm_adiCayleyProduct_le` and `specNorm_lyapunovResidual_adiIterate_le` accept a
per-shift norm bound directly. Their spectral versions discharge it for each
shift. The residual has a Cayley product on each side, which squares the product
of the ratios. The upper spectral endpoint gives the dissipativity margin $a$.
Applying the two multiplication inequalities for `SymmetricGauge.matrixNorm`
to the certificate gives the following error estimate.

```lean
theorem specNorm_lyapunovResidual_adiIterate_le_of_spectrum {A : Matrix n n 𝕜} {B : Matrix n m 𝕜}
    (s : AdiShift A) (hA : A.IsHermitian) {b a : ℝ} (ha : 0 < a)
    (hspec : spectrum ℝ A ⊆ Set.Icc (-b) (-a)) {X : Matrix n n 𝕜}
    (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    specNorm (lyapunovResidual A (adiIterate A (B * Bᴴ) s k) (B * Bᴴ))
      ≤ (∏ i ∈ Finset.range k, adiContractionRatio (-b) (-a) (s.shift i)) ^ 2
        * specNorm (B * Bᴴ)

theorem matrixNorm_adiIterate_sub_le_of_spectrum (Phi : SymmetricGauge) {A : Matrix n n 𝕜}
    {B : Matrix n m 𝕜} (s : AdiShift A) (hA : A.IsHermitian) {b a : ℝ} (ha : 0 < a)
    (hspec : spectrum ℝ A ⊆ Set.Icc (-b) (-a)) {X : Matrix n n 𝕜}
    (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    Phi.matrixNorm (adiIterate A (B * Bᴴ) s k - X)
      ≤ (∏ i ∈ Finset.range k, adiContractionRatio (-b) (-a) (s.shift i)) ^ 2
        * Phi.matrixNorm (B * Bᴴ) / (2 * a)
```

The choice `lpGauge ⊤` gives `specNorm_adiIterate_sub_le_of_spectrum`.
For a fixed shift $p=\sqrt{ab}$ the two endpoint moduli coincide
by `adiContractionRatio_geometricMean`. Substituting $p=\sqrt{a}\sqrt{b}$ gives
$(\sqrt{b}-\sqrt{a})/(\sqrt{b}+\sqrt{a})$ at both endpoints after taking absolute values.
This gives an explicit bound for choosing the iteration count. It does not
assert optimality over schedules with varying shifts.

```lean
theorem specNorm_adiIterate_sub_le_geometricMean {A : Matrix n n 𝕜} {B : Matrix n m 𝕜}
    (s : AdiShift A) (hA : A.IsHermitian) {b a : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hspec : spectrum ℝ A ⊆ Set.Icc (-b) (-a))
    (hshift : ∀ k, s.shift k = Real.sqrt (a * b)) {X : Matrix n n 𝕜}
    (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    specNorm (adiIterate A (B * Bᴴ) s k - X)
      ≤ ((Real.sqrt b - Real.sqrt a) / (Real.sqrt b + Real.sqrt a)) ^ (2 * k)
        * specNorm (B * Bᴴ) / (2 * a)
```
