# Randomized extended Kaczmarz

[ExtendedKaczmarz.lean](../../NLAlib/Regression/ExtendedKaczmarz.lean) analyzes the coupled row
and column projections of [ZouziasFreris2013, Algorithm 3] for inconsistent least squares.
The [convergence note](ExtendedKaczmarzConvergence.md) explains how the one-step estimates
give a finite-iteration bound.

## State and update

The matrix has finite row and column types `m` and `n` over an `RCLike` field. The state
contains a candidate solution $x$ and a correction $z$ to the right-hand side $b$.

```lean
noncomputable def extendedKaczmarzStep (A : Matrix m n 𝕜) (b : m → 𝕜) (p : m × n)
    (s : (n → 𝕜) × (m → 𝕜)) : (n → 𝕜) × (m → 𝕜)

noncomputable def extendedKaczmarzIterate (A : Matrix m n 𝕜) (ι : ℕ → m × n) (b : m → 𝕜)
    (x₀ : n → 𝕜) (z₀ : m → 𝕜) : ℕ → (n → 𝕜) × (m → 𝕜)
```

For row $a_i$ and column $c_j$, a step uses the **incoming** correction in the row update.

$$
x' = x + \frac{b_i - z_i - (Ax)_i}{\|a_i\|^2}\overline{a_i},
\qquad
z' = z - \frac{(A^{\mathsf H} z)_j}{\|c_j\|^2}c_j.
$$

A zero row or column leaves its corresponding component unchanged because Lean defines
division by zero to be zero. The row correction changes with the iterate. The column
projection is ordinary Kaczmarz on the adjoint, as recorded by
`extendedKaczmarzIterate_snd`. For every fixed sequence, $x_q-x_0$ lies in the range of
$A^{\mathsf H}$ and $z_q-z_0$ lies in the range of $A$. These invariants allow the
convergence argument to handle rank-deficient matrices.

## Sampling and conditioning

`rowColumnNormSqDistribution A (i,j)` multiplies `rowNormSqDistribution A i` by
`rowNormSqDistribution Aᴴ j`. The weights sum to one when $A\ne 0$ and vanish when $A=0$.
For $A\ne 0$ and a random sequence `ι : Ω → ℕ → m × n` on measurable index types
with measurable singletons, the joint hypothesis

```lean
hι : HasLaw ι (iidSequence (samplingMeasure (rowColumnNormSqDistribution A))) μ
```

makes the pairs independent across steps and the two indices independent within each pair.
The state at step $q$ depends only on earlier draws. The lemma
`integral_extendedKaczmarzIterate_of_hasLaw_iidSequence` therefore averages over the next
pair with the state held fixed. The lemma works for any normalized pair weights, even if
the indices within a pair are dependent. Finite prefixes give boundedness and integrability
for continuous functions of the state under a finite measure.

## One-step estimates

Fix $A\ne 0$ and write $D=\|A\|_{\mathsf F}^2$. For $z_\star=b-Ax_\star$,
`sum_rowColumn_norm_sub_fst_extendedKaczmarzStep_sq_le` gives

$$
\mathbb E\|x_\star-x'\|^2 \le \|x_\star-x\|^2
- \|A(x_\star-x)\|^2/D + \|z_\star-z\|^2/D.
$$

Zero rows have weight zero, so their contribution to the last term can overestimate
the actual error. When $A^{\mathsf H}z_\star=0$,
`sum_rowColumn_norm_sub_snd_extendedKaczmarzStep_sq` gives the identity

$$
\mathbb E\|z_\star-z'\|^2 = \|z_\star-z\|^2
- \|A^{\mathsf H}(z_\star-z)\|^2/D.
$$

A zero column contributes zero to the last numerator. Both arguments use
`coe_rowNormSqDistribution_mul_div` and `coe_rowNormSqDistribution_mul_div_le` from
[Kaczmarz.lean](../../NLAlib/Regression/Kaczmarz.lean) to cancel squared row norms under
the sampling weights.
