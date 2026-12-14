# Finite-range Cholesky at every order

Use the existing `Computation.CholeskyRangeConditions` predicate and the scalar error
budgets of the saved-pivot algorithm. No new definitions, interfaces or deviations
from Mathlib are needed. The only new module is
`NLAlib.Matrix.Perturbation.CholeskyRangeWitness`, next to the range conditions.

The scale and lower spectral margin both equal two. The constructor accepts unequal
roundoff and underflow budgets. Its output can be passed directly to the existing
finite-range Cholesky driver after establishing the spectral and backend hypotheses.

```lean
theorem choleskyMixedSchurErrorBound_le {u τ : ℝ} (hu : 0 ≤ u) (hτ : 0 ≤ τ)
    (h : u + τ ≤ 1 / 32) (N : ℕ) :
    choleskyMixedSchurErrorBound u τ 2 2 N ≤ 32 * (9 ^ N - 1) * (u + τ)

theorem Computation.CholeskyRangeConditions.of_mul_pow_lt {N : ℕ} {u τ Ω : ℝ}
    (hu : 0 ≤ u) (hτ : 0 ≤ τ) (h : 32 * 9 ^ N * (u + τ) < 1) (hΩ : 48 ≤ Ω) :
    CholeskyRangeConditions N u τ 2 2 Ω
```

First bound the decoded coefficient, row and update sizes by 2, 9 and 39.
Use these estimates both for the additive error and for the range fields.
The resulting additive bound is at most 256 times the combined allowance.
The existing recurrence multiplies previous errors by nine here, giving the stated
geometric upper bound. This is specific to the saved-pivot instruction sequence.
The Mathlib search found no equivalent result. Concrete corollaries use
equal allowances of 1/65536 for order three and 1/(1024·9^N) at any order.
The positivity of the allowances allows genuine arithmetic errors.
The spectral interval is a singleton. Extending to wider intervals would require
replacing the multiplier nine and the local magnitude estimates.
