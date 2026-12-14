/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowerBounds.LowRank.RangeRecovery
public import NLAlib.Matrix.Basic.ComplementaryProjector
public import NLAlib.Matrix.Subspaces.ProjectorPair
public import NLAlib.Matrix.Spectral.LowRank
public import NLAlib.RandomMatrix.Gaussian.InverseMoments.Frobenius
public import NLAlib.RandomMatrix.Gaussian.ExtremeSingularValues
public import NLAlib.Probability.Tail

/-!
# Frobenius approximation of a shifted Wishart matrix

The leading space is the nullspace of the adjoint of the Gaussian factor.
Cauchy–Schwarz against its pseudoinverse controls the entire missed mass using
one inverse Frobenius moment.

## Main results

* `NLAlib.measureReal_frobNorm_shiftedGram_le_and_trace_lt_le_of_hasLaw_gaussianMatrix`
  shows that small relative error forces large nullspace overlap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace NLAlib

variable {d m : Type*} [Fintype d] [Fintype m] [DecidableEq d]

/-- The matrix used for the Frobenius lower bound, with the scale on the identity. -/
def shiftedGram (L : ℝ) (X : Matrix d m ℝ) : Matrix d d ℝ :=
  L • (1 : Matrix d d ℝ) - X * Xᴴ

private theorem energy_le {L : ℝ} {X : Matrix d m ℝ} (hX : specNorm X ^ 2 ≤ L)
    (P : Matrix d d ℝ) :
    frobNorm (shiftedGram L X * P) ^ 2 + L * frobNorm (Xᴴ * P) ^ 2 ≤ L ^ 2 * frobNorm P ^ 2 := by
  have hb := pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_mul_le_specNorm_mul_frobNorm X
    (Xᴴ * P)) 2
  rw [mul_pow] at hb
  have he : frobInner (X * (Xᴴ * P)) P = frobNorm (Xᴴ * P) ^ 2 := by
    rw [frobInner_mul_left, frobInner_self]
  rw [shiftedGram, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
    ← frobInner_self, frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
    frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
    frobInner_smul_left, frobInner_comm P (X * _), he, frobInner_self, frobInner_self]
  linarith [hb.trans (mul_le_mul_of_nonneg_right hX (sq_nonneg _))]

private theorem missed_mass_le (X : Matrix d m ℝ) {P : Matrix d d ℝ} (hP : IsStarProjection P) :
    (P.rank : ℝ) - (P * (1 - rangeProjector X)).trace ≤
      frobNorm (Xᴴ * P) * frobNorm (pinv X) := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hP.trace_eq_rank.symm, sub_sub_cancel]
  have he : frobInner (Xᴴ * P) (pinv X) = (P * rangeProjector X).trace := by
    rw [frobInner_mul_left, Matrix.conjTranspose_conjTranspose, mul_pinv,
      frobInner_eq_re_trace, hP.conjTranspose_eq]
    rfl
  rw [← he]
  exact frobInner_le _ _

private theorem shiftedGram_mul_kernel (X : Matrix d m ℝ) (L : ℝ) :
    shiftedGram L X * (1 - rangeProjector X) = L • (1 - rangeProjector X) := by
  rw [shiftedGram, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
    conjTranspose_mul_one_sub_rangeProjector, Matrix.mul_zero, sub_zero]

private theorem energy_deficit_le {L ε : ℝ} {X : Matrix d m ℝ} (hX : specNorm X ^ 2 ≤ L)
    {P : Matrix d d ℝ} (hP : IsStarProjection P)
    (hk : P.rank = (1 - rangeProjector X).rank) (hε : 0 ≤ ε)
    (hs : frobNorm (shiftedGram L X - shiftedGram L X * P) ^ 2 ≤
      (1 + ε) * frobNorm (shiftedGram L X - truncatedSVD (shiftedGram L X) P.rank) ^ 2) :
    L * frobNorm (Xᴴ * P) ^ 2 ≤ ε * (L ^ 2 * Fintype.card d) := by
  let H := shiftedGram L X
  let K := 1 - rangeProjector X
  have hK : IsStarProjection K := isStarProjection_one_sub_rangeProjector X
  have hbest := frobNorm_sub_truncatedSVD_le_of_rank_le H
    ((Matrix.rank_mul_le_right H K).trans hk.ge)
  have hb := hs.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (frobNorm_nonneg _) hbest 2) (by positivity))
  have h1 := hP.frobNorm_sq_eq_add_mul_right H
  have h2 := hK.frobNorm_sq_eq_add_mul_right H
  have h3 := energy_le hX P
  rw [hP.frobNorm_sq_eq_rank, hk] at h3
  have h4 := energy_le hX 1
  rw [Matrix.mul_one, (show IsStarProjection (1 : Matrix d d ℝ) from
    IsStarProjection.one _).frobNorm_sq_eq_rank, Matrix.rank_one] at h4
  have hl : 0 ≤ L := (sq_nonneg _).trans hX
  have h5 : frobNorm (H * K) ^ 2 = L ^ 2 * K.rank := by
    rw [shiftedGram_mul_kernel X L, frobNorm_real_smul, mul_pow, sq_abs, hK.frobNorm_sq_eq_rank]
  simp only [Matrix.mul_sub, Matrix.mul_one] at h1 h2
  change frobNorm (H - H * P) ^ 2 ≤ (1 + ε) * frobNorm (H - H * K) ^ 2 at hb
  have h6 : frobNorm (H - H * K) ^ 2 ≤ L ^ 2 * Fintype.card d := by
    linarith [mul_nonneg hl (sq_nonneg (frobNorm (Xᴴ * (1 : Matrix d d ℝ)))),
      sq_nonneg (frobNorm (H * K))]
  linarith [mul_le_mul_of_nonneg_left h6 hε]

/-- Frobenius version of [ZhangEtAl2026, Lemma 5.3]. If the shift dominates the squared
spectral norm and the rank is the nullity, the missed nullspace mass squared is at most
the relative squared-error tolerance times the dimension, shift and inverse energy. -/
theorem sq_sub_trace_mul_one_sub_rangeProjector_le_of_frobNorm_shiftedGram_le
    {L ε : ℝ} {X : Matrix d m ℝ} (hL : 0 < L) (hX : specNorm X ^ 2 ≤ L)
    {P : Matrix d d ℝ} (hP : IsStarProjection P)
    (hk : P.rank = (1 - rangeProjector X).rank) (hε : 0 ≤ ε)
    (hs : frobNorm (shiftedGram L X - shiftedGram L X * P) ^ 2 ≤
      (1 + ε) * frobNorm (shiftedGram L X - truncatedSVD (shiftedGram L X) P.rank) ^ 2) :
    ((P.rank : ℝ) - (P * (1 - rangeProjector X)).trace) ^ 2 ≤
      ε * L * Fintype.card d * frobNorm (pinv X) ^ 2 := by
  have he := energy_deficit_le hX hP hk hε hs
  have hb : frobNorm (Xᴴ * P) ^ 2 ≤ ε * L * Fintype.card d := by
    apply le_of_mul_le_mul_left _ hL
    linarith
  have hnn : 0 ≤ (P.rank : ℝ) - (P * (1 - rangeProjector X)).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hP.trace_eq_rank.symm, sub_sub_cancel]
    have hR := isStarProjection_rangeProjector X
    have hid : frobNorm (P * rangeProjector X) ^ 2 = (P * rangeProjector X).trace := by
      rw [frobNorm_sq_eq_re_trace, Matrix.conjTranspose_mul, hP.conjTranspose_eq,
        hR.conjTranspose_eq, ← Matrix.mul_assoc, Matrix.mul_assoc (rangeProjector X) P,
        hP.mul_self, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR.mul_self,
        Matrix.trace_mul_comm]
      rfl
    rw [← hid]
    exact sq_nonneg _
  refine (pow_le_pow_left₀ hnn (missed_mass_le X hP) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Matrix d m ℝ}
  {k : ℕ}

omit [DecidableEq d] in
private theorem measureReal_large_inverse (hX : HasLaw X (gaussianMatrix d m) μ)
    (hd : Fintype.card m + k = Fintype.card d) (hk : 2 ≤ k) :
    μ.real {ω | 40 * (Fintype.card d : ℝ) / k ≤ frobNorm (pinv (X ω)) ^ 2} ≤ 1 / 20 := by
  have hY := hasLaw_conjTranspose_of_hasLaw_gaussianMatrix hX
  have hr : Fintype.card m + 2 ≤ Fintype.card d := by omega
  have hd' : (Fintype.card m : ℝ) + k = Fintype.card d := by exact_mod_cast hd
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) < k := by linarith
  have hd0 : (0 : ℝ) < Fintype.card d := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card m)]
  have hi := integrable_frobNorm_pinv_sq_of_hasLaw_gaussianMatrix hY hr
  have ht := measureReal_ge_le_integral_div (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    hi (show 0 < 40 * (Fintype.card d : ℝ) / k by positivity)
  rw [integral_frobNorm_pinv_sq_of_hasLaw_gaussianMatrix hY hr] at ht
  simp only [pinv_conjTranspose, frobNorm_conjTranspose] at ht
  refine ht.trans ?_
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by linarith)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hk' hd0.le]

omit [DecidableEq d] in
/-- Gaussian spectral tail at six times the square root of the ambient dimension. -/
theorem measureReal_specNorm_sq_gt_le_of_hasLaw_gaussianMatrix
    (hX : HasLaw X (gaussianMatrix d m) μ)
    (hd : Fintype.card m + k = Fintype.card d) (hk : 2 ≤ k) :
    μ.real {ω | 36 * (Fintype.card d : ℝ) < specNorm (X ω) ^ 2} ≤ 1 / 20 := by
  have := hX.isProbabilityMeasure
  have hd2 : (2 : ℝ) ≤ Fintype.card d := by exact_mod_cast (show 2 ≤ Fintype.card d by omega)
  have hr := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card d))
  have he := measureReal_specNorm_ge_le_of_hasLaw_gaussianMatrix hX
    (show 0 ≤ 4 * √(Fintype.card d : ℝ) by positivity)
  refine le_trans (measureReal_mono ?_) (he.trans ?_)
  · intro ω hω
    change 36 * (Fintype.card d : ℝ) < specNorm (X ω) ^ 2 at hω
    have hm := Real.sqrt_le_sqrt (show (Fintype.card m : ℝ) ≤ Fintype.card d by
      exact_mod_cast (show Fintype.card m ≤ Fintype.card d by omega))
    simp only [Set.mem_ofPred_eq]
    nlinarith [specNorm_nonneg (X ω), Real.sqrt_nonneg (Fintype.card d : ℝ)]
  · rw [neg_div, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have ha := Real.add_one_le_exp ((4 * √(Fintype.card d : ℝ)) ^ 2 / 4)
    rw [show (4 * √(Fintype.card d : ℝ)) ^ 2 / 2 =
      2 * ((4 * √(Fintype.card d : ℝ)) ^ 2 / 4) by ring, two_mul, Real.exp_add]
    nlinarith [sq_nonneg (Real.exp ((4 * √(Fintype.card d : ℝ)) ^ 2 / 4) - 9)]

private theorem overlap_of_small_inverse {ε : ℝ} (hε : 0 ≤ ε) (hk : 2 ≤ k)
    (hd : Fintype.card m + k = Fintype.card d)
    (hc : 23040 * ε * (Fintype.card d : ℝ) ^ 3 ≤ (k : ℝ) ^ 3)
    {Y : Matrix d m ℝ} (hr : Y.rank = Fintype.card m)
    (hn : specNorm Y ^ 2 ≤ 36 * Fintype.card d)
    (hi : frobNorm (pinv Y) ^ 2 ≤ 40 * (Fintype.card d : ℝ) / k)
    {P : Matrix d d ℝ} (hP : IsStarProjection P) (hp : P.rank = k)
    (hs : let H := shiftedGram (36 * Fintype.card d) Y
          frobNorm (H - H * P) ^ 2 ≤ (1 + ε) * frobNorm (H - truncatedSVD H k) ^ 2) :
    3 * (k : ℝ) / 4 ≤ (P * (1 - rangeProjector Y)).trace := by
  have h0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h1 : (0 : ℝ) < Fintype.card d := by exact_mod_cast (show 0 < Fintype.card d by omega)
  have hpk : P.rank = (1 - rangeProjector Y).rank := by
    have := rank_one_sub_rangeProjector_add_rank Y
    omega
  have hb := sq_sub_trace_mul_one_sub_rangeProjector_le_of_frobNorm_shiftedGram_le
    (by positivity) hn hP hpk hε (by rwa [hp])
  rw [hp] at hb
  have hu := hb.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  have hq : ε * (36 * (Fintype.card d : ℝ)) * Fintype.card d * (40 * Fintype.card d / k) ≤
      ((k : ℝ) / 4) ^ 2 := by
    field_simp
    linarith
  nlinarith [hu.trans hq]

/-- On an unscaled Gaussian factor with nullity $k$ at least two, a squared Frobenius
relative approximation by a rank-$k$ right projector captures at least three quarters of
the nullspace, except on a set of probability at most one tenth. The condition on the
dimension is cubic. The projector may depend arbitrarily on the input. -/
theorem measureReal_frobNorm_shiftedGram_le_and_trace_lt_le_of_hasLaw_gaussianMatrix
    (hX : HasLaw X (gaussianMatrix d m) μ) {ε : ℝ} (hε : 0 ≤ ε) (hk : 2 ≤ k)
    (hd : Fintype.card m + k = Fintype.card d)
    (hc : 23040 * ε * (Fintype.card d : ℝ) ^ 3 ≤ (k : ℝ) ^ 3)
    (P : Ω → Matrix d d ℝ) :
    μ.real {ω | let H := shiftedGram (36 * Fintype.card d) (X ω)
      IsStarProjection (P ω) ∧ (P ω).rank = k ∧
      frobNorm (H - H * P ω) ^ 2 ≤ (1 + ε) * frobNorm (H - truncatedSVD H k) ^ 2 ∧
      (P ω * (1 - rangeProjector (X ω))).trace < 3 * (k : ℝ) / 4} ≤ 1 / 10 := by
  have := hX.isProbabilityMeasure
  have hr := ae_rank_eq_min_of_hasLaw_gaussianMatrix hX
  rw [min_eq_right (by omega)] at hr
  have hn := measureReal_specNorm_sq_gt_le_of_hasLaw_gaussianMatrix hX hd hk
  have hi := measureReal_large_inverse hX hd hk
  refine le_trans (measureReal_mono_ae ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hn hi).trans (by norm_num)))
  filter_upwards [hr] with ω hω
  rintro ⟨hP, hp, hs, ht⟩
  by_cases h : specNorm (X ω) ^ 2 ≤ 36 * Fintype.card d
  · right
    exact le_of_not_ge fun hi' =>
      (not_lt.mpr (overlap_of_small_inverse hε hk hd hc hω h hi' hP hp hs)) ht
  · exact Or.inl (not_le.mp h)

end NLAlib
