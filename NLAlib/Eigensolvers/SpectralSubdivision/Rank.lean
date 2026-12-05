/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Subspaces.Oblique
public import NLAlib.Matrix.FinitePrecision.EntrywiseRounding

/-!
# Rank recovery at a complex spectral cut

The spectral projector for a nonnormal matrix can be oblique. Its trace still equals its
rank. This gives a sufficient precision margin for the rounded real-trace gate used in
`NLAlib.SpectralSubdivision.projectorRank`, including its last rounded subtraction.

## Main results

* `NLAlib.SpectralSubdivision.abs_rank_sub_traceRe_le` bounds the error of the accumulated trace.
* `NLAlib.SpectralSubdivision.rankGate_iff_of_trace_error` gives uniqueness of the accepted rank.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

variable {F : Type*} {M : FloatMachine F ℝ ℂ} {dec : F → ℝ} {u τ Ω : ℝ} {μM : ℕ → ℝ}

/-- Error of the rounded trace relative to the rank of an oblique projector. The first term
accounts for the approximate projector and the second for left-to-right summation. -/
theorem abs_rank_sub_traceRe_le (hM : M.IsArithAccurate dec u τ Ω μM) (hu : 0 ≤ u)
    (hτ : 0 ≤ τ) {n : ℕ} (hnu : n * u ≤ 1 / 2) {P : Matrix (Fin n) (Fin n) ℂ}
    (hp : IsIdempotentElem P) (X : Matrix (Fin n) (Fin n) (F × F))
    (hΩ : 2 * (∑ i, |dec (X i i).1| + n * τ) ≤ Ω) :
    |(P.rank : ℝ) - dec (M.traceRe X)| ≤ n * specNorm (P - decodeMatrix dec X) +
      2 * n * u * (∑ i, |dec (X i i).1| + n * τ) := by
  have htr : (P.rank : ℝ) = ∑ i, (P i i).re := by
    simpa [Matrix.trace] using (congrArg Complex.re hp.trace_eq_rank).symm
  have hs : |(P.rank : ℝ) - ∑ i, dec (X i i).1| ≤ n * specNorm (P - decodeMatrix dec X) := by
    rw [htr, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, specNorm (P - decodeMatrix dec X) := Finset.sum_le_sum fun i _ =>
        (Complex.abs_re_le_norm ((P - decodeMatrix dec X) i i)).trans
          (norm_apply_le_specNorm _ i i)
      _ = _ := by simp
  exact (abs_sub_le _ _ _).trans
    (add_le_add hs (hM.abs_sum_sub_traceRe_le hu hτ hnu X hΩ))

/-- The comparison used by the rank scan accepts exactly the true rank when the errors in
the trace and the final subtraction fit inside the stored threshold, and that threshold
plus the errors is less than one. The integer candidate must be stored exactly. -/
theorem rankGate_iff_of_trace_error (hM : M.IsArithAccurate dec u τ Ω μM)
    {t w θ : F} {r k : ℕ} {e : ℝ} (ht : |(r : ℝ) - dec t| ≤ e) (hw : dec w = k)
    (hΩ : |dec t - dec w| ≤ Ω)
    (hpass : e + u * max |dec t - dec w| τ ≤ dec θ)
    (hsep : dec θ + (e + u * max |dec t - dec w| τ) < 1) :
    (M.le (M.neg θ) (M.sub t w) = true ∧ M.le (M.sub t w) θ = true) ↔ r = k := by
  have hs := hM.sub t w hΩ
  have ha := abs_le.mp ht
  have hb := abs_le.mp hs
  rw [hM.le_iff, hM.le_iff, hM.dec_neg]
  rw [hw] at hb hpass hsep
  constructor
  · intro h
    rcases lt_trichotomy r k with hlt | he | hgt
    · have hk : (r : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      linarith
    · exact he
    · have hr : (k : ℝ) + 1 ≤ r := by exact_mod_cast hgt
      linarith
  · rintro rfl
    constructor <;> linarith

end NLAlib.SpectralSubdivision
