# Dyadic sweeps for Lyapunov ADI

The module `NLAlib.Matrix.Spectral.LyapunovAdiDyadic` places the scalar rational
product beside its spectral-norm consumer. The new `adiDyadicProduct a x m` is
a `Finset.prod` over `Finset.range (m + 1)` of Cayley factors at the point
−x. It uses the shifts a, 2a, …, a·2^m. No new hypothesis structure is needed.
For a negative spectral interval the existing `AdiShift.ofSpectrum` constructs
the schedule from its positive shift sequence.

```lean
theorem abs_adiDyadicProduct_le {a x : ℝ} {m : ℕ} (ha : 0 < a) (hax : a ≤ x)
    (hxm : x ≤ a * 2 ^ m) : |adiDyadicProduct a x m| ≤ 1 / 9

theorem specNorm_adiCayleyProduct_le_of_dyadic {A : Matrix n n 𝕜} (s : AdiShift A)
    (hA : A.IsHermitian) {a : ℝ} {m : ℕ} (ha : 0 < a)
    (hspec : spectrum ℝ A ⊆ Set.Icc (-(a * 2 ^ m)) (-a))
    (hs : ∀ i, s.shift i = a * 2 ^ (i % (m + 1))) (k : ℕ) :
    specNorm (adiCayleyProduct A s (k * (m + 1))) ≤ (1 / 9) ^ k
```

Here 𝕜 is any RCLike field and n is any finite type with decidable equality.
The bound on a whole sweep can replace the product of separate endpoint bounds
when estimating the Lyapunov error. The latter product loses the correlation
between factors evaluated at the same eigenvalue.

Use `Nat.findGreatest` to select adjacent shifts and `Finset.mul_prod_erase`
to isolate them. The last point of the interval makes a factor zero, including
when m is zero. Mathlib has the required finite products and functional calculus,
but the search found no dyadic sweep bound. Reuse the existing Hermitian
Cayley formula and the continuous calculus multiplication law to transfer the
scalar estimate, with no alternate definition of the matrix iteration.
