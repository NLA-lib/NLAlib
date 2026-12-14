/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.Standard

/-!
# Accuracy budgets for standard operation models

For nonnegative unit roundoff, the dot-product allowance controls the other level-one
errors. At length zero the sequential dot-product model still charges a multiplication
error, so its effective exponent is $\max(n,1)$. Pairwise reduction has exponent
$\lceil\log_2 n\rceil+1$, with `Nat.clog 2 0 = 0`.

## Main results

* `NLAlib.Ops.Standard.accuracy_iff` reduces the budget to matvec, dot and smallness.
* `NLAlib.Ops.Standard.Accuracy.exact` discharges all arithmetic terms for exact operations.
* `NLAlib.Ops.Standard.Accuracy.sequential` and `NLAlib.Ops.Standard.Accuracy.pairwise`
  give sufficient linear bounds on roundoff. Pairwise depth admission remains a separate
  hypothesis of the operation model.
-/

@[expose] public section

namespace NLAlib.Ops.Standard

variable {em u E : ℝ} {n : ℕ}

/-- The dot allowance includes the scalar error even for a reduction with no additions. -/
private theorem roundoff_le_dot (s : Scheme) (hu : 0 ≤ u) (n : ℕ) :
    s.roundoff u ≤ (s.errors u).dot n := by
  have h : ∀ es : ℕ → ℝ, 0 ≤ es n → u ≤ (Blas.level1Err u es).dot n := by
    intro es hs
    change u ≤ (1 + u) * (1 + es n) - 1
    nlinarith [mul_nonneg hu hs]
  cases s with
  | exact => exact (Scheme.exact.errors_nonneg hu n).2.1
  | sequential => exact h _ (Blas.seqSumErr_nonneg hu n)
  | pairwise _ => exact h _ (Blas.pairSumErr_nonneg hu n)

/-- For any standard scheme with nonnegative unit roundoff, it suffices to check the
matvec bound, the smallness of the budget and the dot-product bound at the given length.
In particular the scalar and vector update bounds follow from these three conditions. -/
theorem accuracy_iff (s : Scheme) (hu : 0 ≤ u) :
    Accuracy em (s.roundoff u) E (s.errors u) n ↔
      em ≤ E ∧ E ≤ 1 / 100 ∧ (s.errors u).dot n ≤ E / 16 := by
  refine ⟨fun h => ⟨h.matvec, h.small, h.dot⟩, ?_⟩
  rintro ⟨hm, he, hd⟩
  have hs := (roundoff_le_dot s hu n).trans hd
  have h0 := (s.errors_nonneg hu n).1
  have ha : (s.errors u).axpy = (1 + s.roundoff u) ^ 2 - 1 := by cases s <;> rfl
  have hc : (s.errors u).scal = s.roundoff u := by cases s <;> rfl
  refine ⟨by linarith, he, hm, hs, hd, ?_, hc.trans_le hs⟩
  rw [ha]
  have h1 : s.roundoff u ≤ 1 := by linarith
  nlinarith [mul_le_of_le_one_right h0 h1]

/-- Exact scalar and BLAS arithmetic leave only the matvec contribution in a nonnegative
budget $E\le 1/100$. -/
theorem Accuracy.exact (h0 : 0 ≤ em) (hm : em ≤ E) (he : E ≤ 1 / 100) :
    Accuracy em 0 E (Scheme.exact.errors u) n := by
  have hz : Accuracy em (Scheme.exact.roundoff 0) E (Scheme.exact.errors 0) n := by
    refine (accuracy_iff Scheme.exact le_rfl).mpr ⟨hm, he, ?_⟩
    simpa [Scheme.errors, Scheme.roundoff, Blas.seq.err, Blas.level1Err, Blas.seqSumErr]
      using div_nonneg (h0.trans hm) (show (0 : ℝ) ≤ 16 by norm_num)
  exact hz

/-- The bound $x+x^2\le 17x/16$ applies at $x=mu$ under the stated budget. -/
private theorem pow_sub_one_le_div {m : ℕ} (hu : 0 ≤ u) (he : E ≤ 1 / 100)
    (hb : 17 * m * u ≤ E) : (1 + u) ^ m - 1 ≤ E / 16 := by
  have hx : (m : ℝ) * u ≤ 1 / 16 := by linarith
  refine (one_add_pow_sub_one_le hu (show (m : ℝ) * u ≤ 1 by linarith)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ (m : ℝ) * u by positivity)]

/-- For sequential BLAS, $17\max(n,1)u\le E$ suffices when $u\ge0$, the matvec allowance
is at most $E$ and $E\le1/100$. This includes the empty dot product. -/
theorem Accuracy.sequential (hu : 0 ≤ u) (hm : em ≤ E) (he : E ≤ 1 / 100)
    (hb : 17 * (max n 1 : ℕ) * u ≤ E) : Accuracy em u E (Blas.seq.err u) n := by
  refine (accuracy_iff (em := em) (E := E) (n := n) Scheme.sequential hu).mpr ⟨hm, he, ?_⟩
  change (Blas.seq.err u).dot n ≤ E / 16
  have h := pow_sub_one_le_div hu he hb
  cases n with
  | zero => simpa [Blas.seq.err, Blas.level1Err, Blas.seqSumErr] using h
  | succ j =>
    rw [Blas.seq.err_dot u (Nat.succ_pos j)]
    rwa [max_eq_left (Nat.succ_pos j)] at h

/-- For pairwise BLAS, $17(\lceil\log_2 n\rceil+1)u\le E$ suffices when $u\ge0$,
the matvec allowance is at most $E$ and $E\le1/100$. The dot exponent uses
`Nat.clog`, including at $n=0$. -/
theorem Accuracy.pairwise (hu : 0 ≤ u) (hm : em ≤ E) (he : E ≤ 1 / 100)
    (hb : 17 * ((Nat.clog 2 n + 1 : ℕ) : ℝ) * u ≤ E) :
    Accuracy em u E (Blas.pairwise.err u) n := by
  refine (accuracy_iff (em := em) (E := E) (n := n) (.pairwise (Nat.clog 2 n + 1)) hu).mpr
    ⟨hm, he, ?_⟩
  change (Blas.pairwise.err u).dot n ≤ E / 16
  rw [Blas.pairwise.err_dot]
  exact pow_sub_one_le_div hu he hb

end NLAlib.Ops.Standard
