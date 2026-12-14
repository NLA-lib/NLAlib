/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowerBounds.LowRank.RangeRecovery
public import NLAlib.RandomMatrix.Haar.Moments
public import NLAlib.RandomMatrix.Haar.Transfer
public import NLAlib.Matrix.Basic.ComplementaryProjector
public import NLAlib.Matrix.Subspaces.ProjectorPair
public import NLAlib.Probability.Tail

/-!
# Posterior nullspace mass under adaptive Gram queries

For each fixed transcript we choose frames only inside the integral over an independent
Gaussian copy. This avoids any joint measurability assumption on the choice of frames.

## Main results

* `NLAlib.QueryAlgorithm.IsMeasurable.integral_frobNorm_one_sub_rangeProjector_mul_sq_le`
  controls any fresh block outside the span of previous queries.
* `NLAlib.QueryAlgorithm.IsMeasurable.measureReal_le_trace_mul_one_sub_rangeProjector_le`
  bounds the probability of recovering three quarters of the hidden space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace NLAlib

variable {d m b s t : Type*} [Fintype d] [Fintype m] [Fintype b] [Fintype s] [Fintype t]
  [DecidableEq d] [DecidableEq m] [DecidableEq s] [DecidableEq t]

omit [DecidableEq d] in
private theorem frame_energy (U : Matrix d t ℝ) (hU : HasOrthonormalCols U)
    (C : Matrix d b ℝ) :
    frobNorm (rangeProjector U * C) ^ 2 = (Uᴴ * (C * Cᴴ) * U).trace := by
  rw [hU.rangeProjector_eq, Matrix.mul_assoc, hU.frobNorm_mul_left,
    frobNorm_sq_eq_re_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rfl

private theorem integral_residual_frame
    (V : Matrix d s ℝ) (hV : HasOrthonormalCols V)
    (C : Matrix d b ℝ) (hC : V * Vᴴ * C = C)
    (ht : Fintype.card t ≤ Fintype.card s) :
    ∫ U, frobNorm ((1 - rangeProjector (V * U)) * C) ^ 2 ∂haarFrame s t =
      (1 - (Fintype.card t : ℝ) / Fintype.card s) * frobNorm C ^ 2 := by
  let A := Vᴴ * (C * Cᴴ) * V
  have htr : A.trace = frobNorm C ^ 2 := by
    unfold A
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hC,
      Matrix.trace_mul_comm, frobNorm_sq_eq_re_trace]
    rfl
  have he : ∀ᵐ U ∂haarFrame s t, frobNorm ((1 - rangeProjector (V * U)) * C) ^ 2 =
      frobNorm C ^ 2 - (Uᴴ * A * U).trace := by
    filter_upwards [ae_hasOrthonormalCols_of_hasLaw_haarFrame HasLaw.id ht] with U hU
    change HasOrthonormalCols U at hU
    have h := (isStarProjection_rangeProjector (V * U)).frobNorm_sq_eq_add C
    rw [frame_energy _ (hV.mul hU)] at h
    rw [eq_sub_iff_add_eq, add_comm]
    simpa only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h.symm
  have hi : Integrable (fun U : Matrix s t ℝ => (Uᴴ * A * U).trace) (haarFrame s t) := by
    refine (integrable_const (frobNorm C ^ 2)).mono' (by fun_prop) ?_
    filter_upwards [ae_hasOrthonormalCols_of_hasLaw_haarFrame HasLaw.id ht] with U hU
    change HasOrthonormalCols U at hU
    have hh : (Uᴴ * A * U).trace = frobNorm (rangeProjector (V * U) * C) ^ 2 := by
      rw [frame_energy _ (hV.mul hU)]
      simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hh, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (frobNorm_nonneg _)
      ((isStarProjection_rangeProjector _).frobNorm_mul_le _) 2
  have hav := integral_trace_conjTranspose_mul_mul_of_hasLaw_haarFrame
    (HasLaw.id (μ := haarFrame s t)) ht A
  simp only [id_eq, htr] at hav
  rw [integral_congr_ae he, integral_sub (integrable_const _) hi,
    integral_const, probReal_univ, one_smul, hav]
  ring

omit [DecidableEq d] in
private theorem exists_frame_projection {P : Matrix d d ℝ} (hP : IsStarProjection P) :
    ∃ V : Matrix d (Fin P.rank) ℝ, HasOrthonormalCols V ∧ V * Vᴴ = P := by
  obtain ⟨V, hV, he⟩ := exists_hasOrthonormalCols_range_eq P (Fintype.card_fin P.rank)
  exact ⟨V, hV, by rw [← hV.rangeProjector_eq, rangeProjector_inj.mpr he,
    hP.rangeProjector_eq]⟩

omit [DecidableEq m] in
/-- Average energy left in the complement of a Gaussian block sampled in two fixed frames. -/
theorem HasOrthonormalCols.integral_frobNorm_one_sub_rangeProjector_mul_frame_sq
    {V : Matrix d s ℝ} (hV : HasOrthonormalCols V)
    {B : Matrix m t ℝ} (hB : HasOrthonormalCols B)
    (C : Matrix d b ℝ) (hC : V * Vᴴ * C = C)
    (ht : Fintype.card t ≤ Fintype.card s) :
    ∫ Y, frobNorm ((1 - rangeProjector (V * (Vᴴ * Y * B))) * C) ^ 2 ∂gaussianMatrix d m =
      (1 - (Fintype.card t : ℝ) / Fintype.card s) * frobNorm C ^ 2 := by
  have hG := hasLaw_mul_mul_of_hasLaw_gaussianMatrix (HasLaw.id (μ := gaussianMatrix d m))
    (U := Vᴴ) (by rwa [Matrix.conjTranspose_conjTranspose]) hB
  exact (integral_comp_rangeProjector_mul_of_hasLaw_haarFrame V
    (f := fun R => frobNorm ((1 - R) * C) ^ 2)
    (by exact (measurable_frobNorm.comp (by fun_prop)).pow_const 2 |>.stronglyMeasurable)
    (HasLaw.id (μ := haarFrame s t)) hG).symm.trans (integral_residual_frame V hV C hC ht)

omit [DecidableEq m] in
private theorem integrable_residual {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → Matrix d m ℝ} (hY : Measurable Y)
    {C : Ω → Matrix d b ℝ} (hC : Measurable C) {a : ℝ}
    (ha : ∀ᵐ ω ∂μ, frobNorm (C ω) ^ 2 ≤ a) :
    Integrable (fun ω => frobNorm ((1 - rangeProjector (Y ω)) * C ω) ^ 2) μ := by
  refine (integrable_const a).mono' ?_ ?_
  · exact ((measurable_frobNorm.comp ((measurable_const.matrix_sub
      (measurable_rangeProjector.comp hY)).matrix_mul hC)).pow_const 2).aestronglyMeasurable
  filter_upwards [ha] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (frobNorm_nonneg _)
    (frobNorm_one_sub_rangeProjector_mul_le _ _) 2).trans hω

omit [DecidableEq m] in
/-- Bottom covariance bound in energy form [ZhangEtAl2026, Lemma 4.3].
For fixed past observations, replace the unseen Gaussian block by an independent copy.
A test matrix in the remaining row space sees at most the fractional nullity of that block. -/
theorem integral_frobNorm_one_sub_rangeProjector_resample_mul_sq_le
    {E : Matrix d d ℝ} {F : Matrix m m ℝ} (hE : IsStarProjection E)
    (hF : IsStarProjection F) (ht : F.rank ≤ E.rank)
    {X : Matrix d m ℝ} (hX : E * X * F = X * F)
    {C : Matrix d b ℝ} (hC : E * C = C) :
    ∫ Y, frobNorm ((1 - rangeProjector (X - E * X * F + E * Y * F)) * C) ^ 2
      ∂gaussianMatrix d m ≤ (1 - (F.rank : ℝ) / E.rank) * frobNorm C ^ 2 := by
  obtain ⟨V, hV, hv⟩ := exists_frame_projection hE
  obtain ⟨B, hB, hb⟩ := exists_frame_projection hF
  have he := hV.integral_frobNorm_one_sub_rangeProjector_mul_frame_sq hB C
    (by rwa [hv]) (by simpa)
  simp only [Fintype.card_fin] at he
  rw [← he]
  refine integral_mono
    (integrable_residual (by fun_prop) measurable_const (Filter.Eventually.of_forall
      fun _ => le_rfl)) (integrable_residual (by fun_prop) measurable_const
        (Filter.Eventually.of_forall fun _ => le_rfl)) ?_
  intro Y
  refine pow_le_pow_left₀ (frobNorm_nonneg _)
    (frobNorm_one_sub_rangeProjector_mul_le_of_range_le ?_ _ ) 2
  refine range_le_iff_exists_mul.mpr ⟨B, ?_⟩
  have hf : F * B = B := by
    exact (congrArg (fun R : Matrix m m ℝ => R * B) hb.symm).trans
      (by rw [← hB.rangeProjector_eq, rangeProjector_mul_self])
  rw [Matrix.add_mul, Matrix.sub_mul, hX, Matrix.mul_assoc X F, hf, sub_self,
    zero_add, Matrix.mul_assoc _ F, hf, ← Matrix.mul_assoc V, ← Matrix.mul_assoc V, hv]

namespace QueryAlgorithm

variable {β : Type*} {q : ℕ} (alg : QueryAlgorithm (d → ℝ) (d → ℝ) q β)

/-- The query matrix on the Gram input, in the order of the transcript. -/
def gramProbes (X : Matrix d m ℝ) := alg.queryMatrix (alg.transcript (X * Xᴴ).mulVec)

omit [DecidableEq d] [DecidableEq m] in
private theorem gramProbes_col (X : Matrix d m ℝ) :
    (alg.gramProbes X).col = fun j : Fin q => alg.queryAt (X * Xᴴ).mulVec j := by
  funext j i
  rw [queryAt_eq_queries_transcript]
  rfl

omit [DecidableEq d] [DecidableEq m] in
private theorem left_span (X : Matrix d m ℝ) :
    LinearMap.range ((alg.gramSimulation m).leftQueryMatrix
      ((alg.gramSimulation m).transcript (twoSidedMulVec X))).mulVecLin =
      LinearMap.range (alg.gramProbes X).mulVecLin := by
  rw [range_leftQueryMatrix_gramSimulation, Matrix.range_mulVecLin, gramProbes_col]

omit [DecidableEq d] [DecidableEq m] in
private theorem right_span (X : Matrix d m ℝ) :
    LinearMap.range ((alg.gramSimulation m).rightQueryMatrix
      ((alg.gramSimulation m).transcript (twoSidedMulVec X))).mulVecLin =
      LinearMap.range (Xᴴ * alg.gramProbes X).mulVecLin := by
  rw [range_rightQueryMatrix_gramSimulation, Matrix.range_mulVecLin]
  congr 2
  funext j
  change _ = Xᴴ *ᵥ (alg.gramProbes X).col j
  rw [gramProbes_col]

private theorem resample_gram (X Y : Matrix d m ℝ) :
    let E := 1 - rangeProjector (alg.gramProbes X)
    let F := 1 - rangeProjector (Xᴴ * alg.gramProbes X)
    (alg.gramSimulation m).resample X Y = X - E * X * F + E * Y * F := by
  simp only [resample, rangeProjector_inj.mpr (left_span alg X),
    rangeProjector_inj.mpr (right_span alg X)]

variable [MeasurableSpace β] {alg}

omit [DecidableEq d] [DecidableEq m] in
theorem IsMeasurable.measurable_gramTranscript (h : alg.IsMeasurable) :
    Measurable fun X : Matrix d m ℝ => alg.transcript (X * Xᴴ).mulVec := by
  exact h.measurable_transcript (O := fun X : Matrix d m ℝ => (X * Xᴴ).mulVec)
    (by unfold Function.uncurry; fun_prop)

omit [DecidableEq d] [DecidableEq m] in
theorem IsMeasurable.measurable_gramProbes (h : alg.IsMeasurable) :
    Measurable (alg.gramProbes (m := m)) :=
  h.measurable_queryMatrix.comp h.measurable_gramTranscript

omit [DecidableEq d] [DecidableEq m] in
private theorem rank_probes (h : alg.IsMeasurable) (hq : q ≤ Fintype.card m) :
    ∀ᵐ X ∂gaussianMatrix d m, (Xᴴ * alg.gramProbes X).rank = (alg.gramProbes X).rank := by
  filter_upwards [h.ae_rank_conjTranspose_mul_leftQueryMatrix_gramSimulation HasLaw.id hq]
    with X hX
  simp only [id_eq] at hX
  rw [← rank_rangeProjector, ← rank_rangeProjector (alg.gramProbes X),
    ← rangeProjector_inj.mpr (range_mul_eq_of_range_eq Xᴴ (left_span alg X)),
    ← rangeProjector_inj.mpr (left_span alg X), rank_rangeProjector, rank_rangeProjector, hX]

omit [MeasurableSpace β] in
private theorem fixed_probes {X : Matrix d m ℝ} (hr : (Xᴴ * alg.gramProbes X).rank =
    (alg.gramProbes X).rank) (hq : q < Fintype.card d) {C : Matrix d b ℝ}
    (hC : (1 - rangeProjector (alg.gramProbes X)) * C = C) (a : ℝ)
    (ha : frobNorm C ^ 2 ≤ a) {k : ℕ} (hd : Fintype.card m + k = Fintype.card d) :
    ∫ Y, frobNorm ((1 - rangeProjector ((alg.gramSimulation m).resample X Y)) * C) ^ 2
      ∂gaussianMatrix d m ≤ (k : ℝ) / (Fintype.card d - (q : ℝ)) * a := by
  let V := alg.gramProbes X
  let E := 1 - rangeProjector V
  let F := 1 - rangeProjector (Xᴴ * V)
  have he : E.rank + V.rank = Fintype.card d := rank_one_sub_rangeProjector_add_rank V
  have hf : F.rank + V.rank = Fintype.card m := by
    rw [← hr]
    exact rank_one_sub_rangeProjector_add_rank _
  have hv : V.rank ≤ q := by simpa using Matrix.rank_le_card_width V
  have hx : E * X * F = X * F := by
    have hz : rangeProjector V * (X * F) = 0 := by
      rw [rangeProjector_mul_eq_zero_iff, ← Matrix.mul_assoc]
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        using conjTranspose_mul_one_sub_rangeProjector (Xᴴ * V)
    rw [Matrix.mul_assoc, show E = 1 - rangeProjector V from rfl,
      Matrix.sub_mul, Matrix.one_mul, hz, sub_zero]
  simp only [resample_gram]
  refine (integral_frobNorm_one_sub_rangeProjector_resample_mul_sq_le
    (isStarProjection_one_sub_rangeProjector V)
    (isStarProjection_one_sub_rangeProjector (Xᴴ * V)) (show F.rank ≤ E.rank by omega)
    hx hC).trans ?_
  have he0 : (0 : ℝ) < E.rank := by exact_mod_cast (show 0 < E.rank by omega)
  have hd0 : (0 : ℝ) < Fintype.card d - (q : ℝ) := sub_pos.mpr (by exact_mod_cast hq)
  have hdiff : (E.rank : ℝ) = F.rank + (k : ℝ) := by
    exact_mod_cast (show E.rank = F.rank + k by omega)
  have hle : Fintype.card d - (q : ℝ) ≤ E.rank := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show Fintype.card d ≤ E.rank + q by omega)
  rw [show 1 - (F.rank : ℝ) / E.rank = k / (E.rank : ℝ) by field_simp; linarith]
  exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hd0 hle) ha
    (sq_nonneg _) (by positivity)

omit [DecidableEq m] in
/-- For any measurable test block supported outside the past Gram query span, the
expected energy in the nullspace is bounded by its squared norm budget times the
fractional nullity. Queries may repeat and may depend on all previous answers. -/
theorem IsMeasurable.integral_frobNorm_one_sub_rangeProjector_mul_sq_le
    (h : alg.IsMeasurable) {k : ℕ} (hd : Fintype.card m + k = Fintype.card d)
    (hq : q ≤ Fintype.card m) (hlt : q < Fintype.card d)
    {C : (Fin q → d → ℝ) → Matrix d b ℝ} (hm : Measurable C) {a : ℝ}
    (ha : ∀ u, frobNorm (C u) ^ 2 ≤ a)
    (hc : ∀ u, (1 - rangeProjector (alg.queryMatrix u)) * C u = C u) :
    ∫ X, frobNorm ((1 - rangeProjector X) * C (alg.transcript (X * Xᴴ).mulVec)) ^ 2
      ∂gaussianMatrix d m ≤ (k : ℝ) / (Fintype.card d - (q : ℝ)) * a := by
  classical
  let γ := gaussianMatrix d m
  let G := alg.gramSimulation m
  let T := fun X : Matrix d m ℝ => alg.transcript (X * Xᴴ).mulVec
  let f := fun X : Matrix d m ℝ => frobNorm ((1 - rangeProjector X) * C (T X)) ^ 2
  have hG := h.gramSimulation (k := m)
  have h1 : HasLaw (Prod.fst : _ → Matrix d m ℝ) γ (γ.prod γ) := measurePreserving_fst.hasLaw
  have hid := hG.identDistrib_resample_of_hasLaw_gaussianMatrix h1 measurePreserving_snd.hasLaw
    (indepFun_prod measurable_id measurable_id)
  have hT : Measurable T := h.measurable_gramTranscript
  have hf : Measurable f := (measurable_frobNorm.comp ((measurable_const.matrix_sub
    (measurable_rangeProjector.comp measurable_id)).matrix_mul (hm.comp hT))).pow_const 2
  have he : HasLaw (fun z : Matrix d m ℝ × Matrix d m ℝ => G.resample z.1 z.2) γ
      (γ.prod γ) := by
    have hh := hid.comp measurable_snd
    exact ⟨hh.aemeasurable_snd, hh.map_eq.symm.trans h1.map_eq⟩
  have hi : Integrable f γ := integrable_residual measurable_id (hm.comp hT)
    (Filter.Eventually.of_forall fun _ => ha _)
  have hr : Integrable (fun z => f (G.resample z.1 z.2)) (γ.prod γ) :=
    (he.integrable_comp_iff hf.aestronglyMeasurable).mpr hi
  change ∫ X, f X ∂γ ≤ _
  rw [← he.integral_comp hf.aestronglyMeasurable ]
  rw [integral_prod _ (show Integrable (f ∘ fun z => G.resample z.1 z.2) (γ.prod γ) from hr)]
  refine (integral_mono_ae hr.integral_prod_left (integrable_const
    ((k : ℝ) / (Fintype.card d - (q : ℝ)) * a)) ?_).trans_eq (by simp)
  filter_upwards [rank_probes h hq] with X hX
  have heq (Y : Matrix d m ℝ) : T (G.resample X Y) = T X := by
    unfold T transcript
    rw [← gramDecode_history_gramSimulation, ← gramDecode_history_gramSimulation alg X]
    exact congrArg gramDecode (G.transcript_resample X Y)
  simp only [f, heq]
  exact fixed_probes hX hlt (hc _) a (ha _) hd

omit [DecidableEq m] in
private theorem increment {i : ℕ} (V : Matrix d (Fin i) ℝ)
    (W : Matrix d (Fin (i + 1)) ℝ) (v : d → ℝ) (hw : W.col = Fin.snoc V.col v) :
    let P := rangeProjector V
    let Q := rangeProjector W
    (1 - P) * (Q - P) = Q - P ∧ frobNorm (Q - P) ^ 2 ≤ 1 ∧
      ∀ K : Matrix d d ℝ, frobNorm (K * Q) ^ 2 =
        frobNorm (K * P) ^ 2 + frobNorm (K * (Q - P)) ^ 2 := by
  classical
  have hl : LinearMap.range V.mulVecLin ≤ LinearMap.range W.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, hw, Fin.range_snoc]
    exact Submodule.span_mono (Set.subset_insert _ _)
  have he (K : Matrix d d ℝ) :=
    (isStarProjection_rangeProjector V).frobNorm_sq_eq_add_mul_right (K * rangeProjector W)
  simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
    rangeProjector_mul_rangeProjector_of_range_le hl] at he
  refine ⟨?_, ?_, fun K => by simpa only [Matrix.mul_sub] using he K⟩
  · simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      rangeProjector_mul_rangeProjector_of_range_le' hl, rangeProjector_mul_rangeProjector,
      sub_self, sub_zero]
  have hr : W.rank ≤ V.rank + 1 := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hw,
      Fin.range_snoc, Submodule.span_insert]
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℝ {v}) (Submodule.span ℝ (Set.range V.col))
    have hs : Module.finrank ℝ (Submodule.span ℝ {v}) ≤ 1 :=
      (finrank_span_le_card {v}).trans (by simp)
    omega
  have h := he 1
  simp only [Matrix.one_mul, frobNorm_rangeProjector_sq] at h
  have hr' : (W.rank : ℝ) ≤ V.rank + 1 := by exact_mod_cast hr
  linarith

omit [DecidableEq m] in
private theorem probes_step (h : alg.IsMeasurable) {i : ℕ} (hi : i < q) :
    let A := alg.truncate i
    ∃ C : (Fin i → d → ℝ) → Matrix d d ℝ, Measurable C ∧
      (∀ u, frobNorm (C u) ^ 2 ≤ 1) ∧
      (∀ u, (1 - rangeProjector (A.queryMatrix u)) * C u = C u) ∧
      ∀ (X : Matrix d m ℝ) (K : Matrix d d ℝ),
        frobNorm (K * rangeProjector ((alg.truncate (i + 1)).gramProbes X)) ^ 2 =
          frobNorm (K * rangeProjector (A.gramProbes X)) ^ 2 +
          frobNorm (K * C (A.transcript (X * Xᴴ).mulVec)) ^ 2 := by
  let V := (alg.truncate i).queryMatrix
  let W := fun u => Matrix.of fun r (j : Fin (i + 1)) =>
    Fin.snoc (α := fun _ => d → ℝ) (V u).col (alg.query i u) j r
  have hw : Measurable W := by
    refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun j => ?_
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [W, Matrix.of_apply, Fin.snoc_last]
      exact (measurable_pi_apply r).comp (h.measurable_query i hi)
    · simp only [W, Matrix.of_apply, Fin.snoc_castSucc]
      exact (measurable_pi_apply l).comp ((measurable_pi_apply r).comp
        (h.truncate hi.le).measurable_queryMatrix)
  have he u := increment (V u) (W u) (alg.query i u) rfl
  refine ⟨fun u => rangeProjector (W u) - rangeProjector (V u),
    (measurable_rangeProjector.comp hw).matrix_sub
      (measurable_rangeProjector.comp (h.truncate hi.le).measurable_queryMatrix),
    fun u => (he u).2.1, fun u => (he u).1, fun X K => ?_⟩
  have ha : (alg.truncate (i + 1)).gramProbes X =
      W ((alg.truncate i).transcript (X * Xᴴ).mulVec) := by
    ext r j
    change ((alg.truncate (i + 1)).gramProbes X).col j r = _
    rw [gramProbes_col]
    change _ = Fin.snoc (α := fun _ => d → ℝ) ((alg.truncate i).gramProbes X).col
      (alg.query i ((alg.truncate i).transcript (X * Xᴴ).mulVec)) j r
    rw [gramProbes_col, transcript_truncate]
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [queryAt, Fin.snoc_last, history_truncate, Fin.val_last]
      rfl
    · simp only [queryAt, Fin.snoc_castSucc, history_truncate, Fin.val_castSucc]
      rfl
  rw [ha]
  exact (he _).2.2 K

omit [DecidableEq m] in
private theorem probes_integrable (h : alg.IsMeasurable) :
    Integrable (fun X => frobNorm ((1 - rangeProjector X) *
      rangeProjector (alg.gramProbes X)) ^ 2) (gaussianMatrix d m) := by
  refine integrable_residual measurable_id
    (measurable_rangeProjector.comp h.measurable_gramProbes) (a := q)
    (Filter.Eventually.of_forall fun X => ?_)
  rw [frobNorm_rangeProjector_sq]
  exact_mod_cast (show (alg.gramProbes X).rank ≤ q by
    simpa using Matrix.rank_le_card_width (alg.gramProbes X))

omit [DecidableEq m] in
/-- Expected nullspace mass captured by the entire adaptive query span. -/
theorem IsMeasurable.integral_frobNorm_one_sub_rangeProjector_mul_gramProbes_sq_le
    (h : alg.IsMeasurable) {k : ℕ} (hd : Fintype.card m + k = Fintype.card d)
    (hq : q ≤ Fintype.card m) (hlt : q < Fintype.card d) :
    ∫ X, frobNorm ((1 - rangeProjector X) * rangeProjector (alg.gramProbes X)) ^ 2
      ∂gaussianMatrix d m ≤ (k : ℝ) / (Fintype.card d - (q : ℝ)) * q := by
  suffices ∀ i ≤ q, ∫ X, frobNorm ((1 - rangeProjector X) *
      rangeProjector ((alg.truncate i).gramProbes X)) ^ 2 ∂gaussianMatrix d m ≤
        (k : ℝ) / (Fintype.card d - (q : ℝ)) * i by
    have he (X : Matrix d m ℝ) : (alg.truncate q).gramProbes X = alg.gramProbes X := by
      unfold gramProbes
      rw [transcript_truncate]
      rfl
    simpa only [he] using this q le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    have hz (X : Matrix d m ℝ) : (alg.truncate 0).gramProbes X = 0 := by
      ext _ j
      exact j.elim0
    simp [hz]
  | succ i ih =>
    intro hi
    obtain ⟨C, hm, ha, hc, he⟩ := probes_step (m := m) h hi
    have ht := h.truncate (Nat.le_of_succ_le hi)
    have hb := ht.integral_frobNorm_one_sub_rangeProjector_mul_sq_le hd
      (by omega) (by omega) hm ha hc
    have hint := integrable_residual (μ := gaussianMatrix d m) measurable_id
      (hm.comp ht.measurable_gramTranscript) (Filter.Eventually.of_forall fun _ => ha _)
    simp only [Function.comp_def, id_eq] at hint
    simp only [he, Nat.cast_succ, mul_add]
    rw [integral_add (probes_integrable ht) hint]
    refine add_le_add (ih (by omega)) (hb.trans ?_)
    rw [mul_one, mul_one]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr (by exact_mod_cast hlt))
      (sub_le_sub_left (by exact_mod_cast Nat.le_of_succ_le hi) _)

omit [DecidableEq m] in
private theorem overlap_le {K P R : Matrix d d ℝ} (hK : IsStarProjection K)
    (hP : IsStarProjection P) :
    (P * K).trace ≤ 2 * (frobNorm (K * R) ^ 2 + frobNorm (K * ((1 - R) * P)) ^ 2) := by
  have hid : frobNorm (K * P) ^ 2 = (P * K).trace := by
    rw [frobNorm_sq_eq_re_trace, Matrix.conjTranspose_mul, hP.conjTranspose_eq,
      hK.conjTranspose_eq, ← Matrix.mul_assoc, Matrix.mul_assoc P K, hK.mul_self,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.mul_self]
    rfl
  have he : K * P = K * R * P + K * ((1 - R) * P) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc, add_sub_cancel]
  have hb := (frobNorm_add_le (K * R * P) (K * ((1 - R) * P))).trans
    (add_le_add_left (hP.frobNorm_mul_right_le (K * R)) _)
  rw [← he] at hb
  rw [← hid]
  nlinarith [pow_le_pow_left₀ (frobNorm_nonneg _) hb 2,
    sq_nonneg (frobNorm (K * R) - frobNorm (K * ((1 - R) * P)))]

omit [DecidableEq m] in
/-- Few adaptive Gram queries cannot recover three quarters of the nullspace. -/
theorem IsMeasurable.measureReal_le_trace_mul_one_sub_rangeProjector_le
    {A : QueryAlgorithm (d → ℝ) (d → ℝ) q (Matrix d d ℝ)} (h : A.IsMeasurable)
    {k : ℕ} (hd : Fintype.card m + k = Fintype.card d) (hk : 0 < k)
    (hq : 32 * (q + k) ≤ Fintype.card d)
    (hp : ∀ u, IsStarProjection (A.output u) ∧ (A.output u).rank = k) :
    (gaussianMatrix d m).real {X | 3 * (k : ℝ) / 4 ≤
      (A.run (X * Xᴴ).mulVec * (1 - rangeProjector X)).trace} ≤ 1 / 10 := by
  have hq' : q ≤ Fintype.card m := by omega
  have hl : q < Fintype.card d := by omega
  let C := fun u => (1 - rangeProjector (A.queryMatrix u)) * A.output u
  have hm : Measurable C := (measurable_const.matrix_sub
    (measurable_rangeProjector.comp h.measurable_queryMatrix)).matrix_mul h.measurable_output
  have ha (u) : frobNorm (C u) ^ 2 ≤ k := by
    refine (pow_le_pow_left₀ (frobNorm_nonneg _)
      (frobNorm_one_sub_rangeProjector_mul_le _ _) 2).trans_eq ?_
    rw [(hp u).1.frobNorm_sq_eq_rank, (hp u).2]
  have hb := h.integral_frobNorm_one_sub_rangeProjector_mul_sq_le hd hq' hl hm ha
    (fun u => by unfold C; rw [← Matrix.mul_assoc,
      (isStarProjection_one_sub_rangeProjector _).mul_self])
  have hr := h.integral_frobNorm_one_sub_rangeProjector_mul_gramProbes_sq_le hd hq' hl
  have hi := integrable_residual (μ := gaussianMatrix d m) measurable_id
    (hm.comp h.measurable_gramTranscript) (Filter.Eventually.of_forall fun _ => ha _)
  simp only [Function.comp_def, id_eq] at hi
  have ht := measureReal_ge_le_integral_div
    (Filter.Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    ((probes_integrable h).add hi) (show 0 < 3 * (k : ℝ) / 8 by positivity)
  refine le_trans (measureReal_mono ?_) (ht.trans ?_)
  · intro X hx
    have he := overlap_le (R := rangeProjector (A.gramProbes X))
      (isStarProjection_one_sub_rangeProjector X) (hp (A.transcript (X * Xᴴ).mulVec)).1
    exact (show 3 * (k : ℝ) / 8 ≤ _ from by linarith! [le_trans hx he])
  · rw [integral_add (probes_integrable h) hi, div_le_iff₀ (by positivity)]
    refine (add_le_add hr hb).trans ?_
    have hpos : 0 < (Fintype.card d : ℝ) - q := sub_pos.mpr (by exact_mod_cast hl)
    have hn : 32 * ((q : ℝ) + k) ≤ Fintype.card d := by exact_mod_cast hq
    field_simp
    linarith

end QueryAlgorithm
end NLAlib
