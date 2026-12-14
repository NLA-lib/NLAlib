# Extended Kaczmarz convergence in mean square

[ExtendedKaczmarzConvergence.lean](../../NLAlib/Regression/ExtendedKaczmarzConvergence.lean)
turns the [fixed-state estimates](ExtendedKaczmarz.md) into a bound on the expected
squared error after any number of steps. The right-hand side can be inconsistent and the
matrix can be rank deficient.

## Assumptions and recurrence

Let $A\ne 0$ be a matrix over an `RCLike` field with finite row and column types equipped
with measurable singletons. The pairs are independent draws from the product of the two
squared-norm distributions. This law implies that the underlying measure is a probability
measure. Set

$$
D=\|A\|_{\mathsf F}^2, \qquad
\kappa_{\mathsf F}^2=D\|A^+\|_2^2, \qquad
\alpha=1-1/\kappa_{\mathsf F}^2.
$$

Here $A^+$ is `pinv A` and $0\le\alpha<1$. Write $F_q=\mathbb E\|x_\star-x_q\|^2$ and
$Z_q=\mathbb E\|z_\star-z_q\|^2$. The two estimates have separate hypotheses.

* If $z_\star=b-Ax_\star$ and $x_\star-x_0$ lies in the range of $A^{\mathsf H}$,
  `integral_norm_sub_extendedKaczmarzIterate_succ_fst_sq_le_of_hasLaw_iidSequence` gives
  $F_{q+1}\le\alpha F_q+Z_q/D$.
* If $A^{\mathsf H}z_\star=0$ and $z_\star-z_0$ lies in the range of $A$,
  `integral_norm_sub_extendedKaczmarzIterate_succ_snd_sq_le_of_hasLaw_iidSequence` gives
  $Z_{q+1}\le\alpha Z_q$. Iterating gives $Z_q\le\alpha^q\|z_\star-z_0\|^2$ in
  `integral_norm_sub_extendedKaczmarzIterate_snd_sq_le_of_hasLaw_iidSequence`.

The lemmas `integral_norm_sub_fst_succ_sq_eq_sum_of_hasLaw_iidSequence` and
`integral_norm_sub_snd_succ_sq_eq_sum_of_hasLaw_iidSequence`
condition on the previous draws. Linearity and the lower bounds on the two ranges
are proved for abstract integrands before substituting the recursive iterate. This keeps
the proof of each recurrence independent of how the other component is integrated.

## Minimum-norm least squares

Choose $x_0=0$, $z_0=b$, $x_\star=A^+b$ and $z_\star=(I-AA^+)b$. The pseudoinverse
identities give both range conditions and $A^{\mathsf H}z_\star=0$. In particular,
$Z_0=\|Ax_\star\|^2\le\|A\|_2^2\|x_\star\|^2$.
The lemma `le_pow_mul_add_of_le_mul_add` splits the recurrence at $\lfloor q/2\rfloor$ and uses
the accumulated decay of the correction in the second part. This yields the
finite-iteration estimate of [ZouziasFreris2013, Theorem 8] with natural-number division
in the exponent. The proof also covers the first two cases $q=0$ and $q=1$
where the exponent is zero.

```lean
theorem integral_norm_sub_pinv_mulVec_extendedKaczmarzIterate_fst_sq_le_of_hasLaw_iidSequence
    (hι : HasLaw ι (iidSequence (samplingMeasure (rowColumnNormSqDistribution A))) μ)
    (hA : A ≠ 0) (q : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (pinv A *ᵥ b -
        (extendedKaczmarzIterate A (ι ω) b 0 b q).1)‖ ^ 2 ∂μ ≤
      (1 - 1 / frobPseudoConditionNumber A ^ 2) ^ (q / 2) *
        (1 + 2 * (specNorm A ^ 2 * specNorm (pinv A) ^ 2)) *
          ‖WithLp.toLp 2 (pinv A *ᵥ b)‖ ^ 2
```

The conclusion controls mean-square error at a fixed iteration count. A stopping rule
based on an observed residual would require a separate argument.
