/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.FrobeniusNormWord
public import NLAlib.Ops.Profiles.ScalarArithmetic
public import NLAlib.Matrix.FinitePrecision.SpectralBisection

/-!
# Underflow in the automatic bisection norm pass

The norm pass squares each stored component before adding the squares. A positive
least word below one half has a square that rounds strictly closer to zero than
to any positive word. A nonzero input can therefore require a range hypothesis
even when all operations in this pass return successfully.

## Main results

* `NLAlib.SpectralBisection.round_square_least_word` identifies the rounded square.
* `NLAlib.SpectralBisection.normWord_eq_zero_of_squares` evaluates the norm pass.
* `NLAlib.SpectralBisection.not_approxDiagonalization_zero_values` rules out
  the zero branch's output for a nonzero input and relative tolerance below one.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops ScalarArithmetic FrobeniusScaling

/-- The checked square of the least positive stored word returns a decoded zero
when that word is below one half. This holds for all nearest tie policies. -/
theorem round_square_least_word {K : Type} (F : WordFormat K) (w : K)
    (hw : 0 < F.decode w) (hs : F.decode w < 1 / 2)
    (hmin : ∀ v, 0 < F.decode v → F.decode w ≤ F.decode v) :
    (F.round (F.decode w * F.decode w)).map F.decode = some 0 := by
  let a := F.decode w
  have ha : 0 < a := hw
  have hsmall : a < 1 / 2 := hs
  have h2 : 2 * (a * a) < a := by nlinarith [mul_pos ha (sub_pos.mpr hsmall)]
  have hnn : 0 ≤ a * a := mul_self_nonneg _
  have hr : ∃ v, |a * a| ≤ |F.decode v| :=
    ⟨w, by rw [abs_of_nonneg hnn, abs_of_pos hw]; change a * a ≤ a; linarith⟩
  let v := F.nearest (a * a)
  have h := F.nearest_le (a * a) F.zero
  rw [F.decode_zero, zero_sub, abs_neg, abs_of_nonneg hnn] at h
  change |F.decode v - a * a| ≤ a * a at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hz : F.decode v = 0 := by
    by_contra ne
    have pos : 0 < F.decode v := lt_of_le_of_ne (by linarith) (Ne.symm ne)
    have lower : a ≤ F.decode v := hmin v pos
    linarith
  change (F.round (a * a)).map F.decode = some 0
  rw [WordFormat.round, if_pos hr]
  exact congrArg some hz

/-- If each component square underflows to zero, sequential additions and square root
at zero yield a zero norm word. -/
theorem normWord_eq_zero_of_squares {n : ℕ} (M : Machine ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hl : M.lit 0 = 0) (ha : M.add 0 0 = 0) (hs : M.sqrt 0 = 0)
    (hm : ∀ i < 2 * (n * n),
      M.mul (vec (matrixWords A) i) (vec (matrixWords A) i) = 0) : normWord M A = 0 := by
  unfold normWord
  rw [sumSeqF_congr M hm]
  have hz (j : ℕ) : seqF M (fun _ => 0) j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => simpa [seqF, ih] using ha
  simp [sumSeqF, hz, hl, hs]

/-- Zero eigenvalues have residual exactly the norm of the original input. -/
theorem not_approxDiagonalization_zero_values {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ≠ 0) {δ κ : ℝ} (hδ : δ < 1) :
    ¬ IsApproxDiagonalization A Q (fun _ => 0) (δ * specNorm A) κ := by
  intro h
  have hpos : 0 < specNorm A :=
    (specNorm_nonneg _).lt_of_ne (Ne.symm (mt specNorm_eq_zero_iff.mp hA))
  have le : specNorm A ≤ δ * specNorm A := by simpa using h.specNorm_sub_le
  nlinarith [mul_pos (sub_pos.mpr hδ) hpos]

end NLAlib.SpectralBisection
