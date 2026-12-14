/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowerBounds.LowRank.Posterior
public import NLAlib.LowerBounds.LowRank.TwoSided
public import NLAlib.LowerBounds.LowRank.Wishart
public import NLAlib.LowerBounds.QueryModel.Yao
public import NLAlib.Matrix.Norms.Loewner

/-!
# Adaptive query lower bounds for Frobenius approximation

The hard input is a shifted Gram matrix. Each query to this input can be simulated
with a single Gram query by subtracting its answer from the scaled query vector.

## Main results

* `NLAlib.QueryAlgorithm.IsMeasurableFamily.exists_posSemidef_le_measureReal_lt_frobNorm_sq`
  gives a hard PSD input for an arbitrary matrix output with free truncation.
* `NLAlib.QueryAlgorithm.IsMeasurableFamily.exists_posSemidef_le_measureReal_lt_twoSided_sq`
  counts forward and adjoint queries in the same lower bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace NLAlib.QueryAlgorithm

variable {d m S : Type*} [Fintype d] [Fintype m] [DecidableEq d] {q k : ℕ}
  (A : QueryAlgorithm (d → ℝ) (d → ℝ) q (Matrix d d ℝ)) (L : ℝ)

private def decodeShift : (i : ℕ) → (Fin i → d → ℝ) → Fin i → d → ℝ
  | 0, _ => Fin.elim0
  | i + 1, u =>
    let w := decodeShift i (Fin.init u)
    Fin.snoc w (L • A.query i w - u (Fin.last i))

private def shiftedSimulation : QueryAlgorithm (d → ℝ) (d → ℝ) q (Matrix d d ℝ) where
  query i u := A.query i (A.decodeShift L i u)
  output u := A.output (A.decodeShift L q u)

private theorem run_shiftedSimulation (X : Matrix d m ℝ) :
    (A.shiftedSimulation L).run (X * Xᴴ).mulVec = A.run (shiftedGram L X).mulVec := by
  have he (i : ℕ) : A.decodeShift L i
      ((A.shiftedSimulation L).history (X * Xᴴ).mulVec i) =
      A.history (shiftedGram L X).mulVec i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [history, history, decodeShift, Fin.init_snoc, Fin.snoc_last]
      simp only [shiftedSimulation] at ih ⊢
      rw [ih, shiftedGram, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact congrArg A.output (he q)

variable {A L}

omit [Fintype d] [DecidableEq d] in
private theorem measurable_shiftedSimulation (h : A.IsMeasurable) :
    (A.shiftedSimulation L).IsMeasurable := by
  have hm (i : ℕ) (hi : i ≤ q) : Measurable (A.decodeShift L i) := by
    induction i with
    | zero => exact measurable_const
    | succ i ih =>
      have hw := (ih (by omega)).comp
        (show Measurable (Fin.init (α := fun _ : Fin (i + 1) => d → ℝ)) from
          measurable_pi_iff.mpr fun j => measurable_pi_apply j.castSucc)
      refine measurable_pi_iff.mpr fun j => Fin.lastCases ?_ (fun l => ?_) j
      · simp only [decodeShift, Fin.snoc_last]
        refine measurable_pi_iff.mpr fun r => ?_
        exact (measurable_const.mul ((measurable_pi_apply r).comp
          ((h.measurable_query i hi).comp hw))).sub
            ((measurable_pi_apply r).comp (measurable_pi_apply _))
      · simp only [decodeShift, Fin.snoc_castSucc]
        exact (measurable_pi_apply l).comp hw
  exact ⟨fun i hi => (h.measurable_query i hi).comp (hm i hi.le),
    h.measurable_output.comp (hm q le_rfl)⟩

/-- Under the shifted Wishart distribution an adaptive algorithm with few queries
succeeds with probability at most one fifth, even with unlimited rounds. -/
theorem IsMeasurable.measureReal_frobNorm_sub_shiftedGram_mul_run_sq_le
    (h : A.IsMeasurable) {ε : ℝ} (hε : 0 ≤ ε) (hk : 2 ≤ k)
    (hd : Fintype.card m + k = Fintype.card d)
    (hc : 23040 * ε * (Fintype.card d : ℝ) ^ 3 ≤ (k : ℝ) ^ 3)
    (hq : 32 * (q + k) ≤ Fintype.card d)
    (hp : ∀ u, IsStarProjection (A.output u) ∧ (A.output u).rank = k) :
    (gaussianMatrix d m).real {X | let H := shiftedGram (36 * Fintype.card d) X
      frobNorm (H - H * A.run H.mulVec) ^ 2 ≤ (1 + ε) * frobNorm (H - truncatedSVD H k) ^ 2}
      ≤ 1 / 5 := by
  let L : ℝ := 36 * Fintype.card d
  have hs := measurable_shiftedSimulation (L := L) h
  have ht := hs.measureReal_le_trace_mul_one_sub_rangeProjector_le
    hd (by omega) hq (k := k) (fun _ => hp _)
  simp only [run_shiftedSimulation] at ht
  have hb := measureReal_frobNorm_shiftedGram_le_and_trace_lt_le_of_hasLaw_gaussianMatrix
    HasLaw.id hε hk hd hc (fun X => A.run (shiftedGram L X).mulVec)
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hb ht).trans (by norm_num)))
  intro X hx
  rcases lt_or_ge (A.run (shiftedGram L X).mulVec * (1 - rangeProjector X)).trace
      (3 * (k : ℝ) / 4) with hlt | hge
  · exact Or.inl ⟨(hp _).1, (hp _).2, hx, hlt⟩
  · exact Or.inr hge

variable [MeasurableSpace S]

omit [DecidableEq d] in
/-- Fully adaptive Frobenius lower bound for randomized rank-$k$ projector algorithms,
following [ZhangEtAl2026, Section 5] in the case $p=2$. If $32(q+k) \le d$ and
$23040\varepsilon d^3 \le k^3$, some positive semidefinite input defeats at least
three quarters of the seeds. The guarantee concerns squared Frobenius error. -/
theorem IsMeasurableFamily.exists_posSemidef_le_measureReal_lt_frobNorm_sub_mul_run_sq
    {alg : S → QueryAlgorithm (d → ℝ) (d → ℝ) q (Matrix d d ℝ)}
    (h : IsMeasurableFamily alg) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {ε : ℝ} (hε : 0 ≤ ε) (hk : 2 ≤ k)
    (hc : 23040 * ε * (Fintype.card d : ℝ) ^ 3 ≤ (k : ℝ) ^ 3)
    (hq : 32 * (q + k) ≤ Fintype.card d)
    (hp : ∀ s u, IsStarProjection ((alg s).output u) ∧ ((alg s).output u).rank = k) :
    ∃ H : Matrix d d ℝ, H.PosSemidef ∧ 3 / 4 ≤ ρ.real {s |
      (1 + ε) * frobNorm (H - truncatedSVD H k) ^ 2 <
        frobNorm (H - H * (alg s).run H.mulVec) ^ 2} := by
  classical
  let M := Fin (Fintype.card d - k)
  have hd : Fintype.card M + k = Fintype.card d := by
    rw [Fintype.card_fin]
    omega
  let L : ℝ := 36 * Fintype.card d
  let H := fun X : Matrix d M ℝ => shiftedGram L X
  let O := fun X => (H X).mulVec
  let B : Set (Matrix d M ℝ × Matrix d d ℝ) := {z |
    L < specNorm z.1 ^ 2 ∨ frobNorm (H z.1 - H z.1 * z.2) ^ 2 ≤
      (1 + ε) * frobNorm (H z.1 - truncatedSVD (H z.1) k) ^ 2}
  have hm : Measurable H := by unfold H shiftedGram; fun_prop
  have ho : Measurable (Function.uncurry O) :=
    (hm.comp measurable_fst).matrix_mulVec measurable_snd
  have hb : MeasurableSet B := by
    have hf : Measurable fun z : Matrix d M ℝ × Matrix d d ℝ => H z.1 := hm.comp measurable_fst
    exact (measurableSet_lt measurable_const
      ((measurable_specNorm.comp measurable_fst).pow_const 2)).union
        (measurableSet_le ((measurable_frobNorm.comp
          (hf.matrix_sub (hf.matrix_mul measurable_snd))).pow_const 2)
          (measurable_const.mul ((measurable_frobNorm.comp
            (hf.matrix_sub ((measurable_truncatedSVD k).comp hf))).pow_const 2)))
  have hf (s : S) : 3 / 4 ≤ (gaussianMatrix d M).real
      {X | (X, (alg s).run (O X)) ∈ Bᶜ} := by
    have he := hb.preimage (measurable_id.prodMk ((h.isMeasurable s).measurable_run ho))
    refine le_trans ?_ (probReal_compl_eq_one_sub (μ := gaussianMatrix d M) he).symm.le
    have hn := measureReal_specNorm_sq_gt_le_of_hasLaw_gaussianMatrix HasLaw.id hd hk
    have hu := (h.isMeasurable s).measureReal_frobNorm_sub_shiftedGram_mul_run_sq_le
      hε hk hd hc hq (hp s)
    rw [le_sub_comm]
    exact (measureReal_union_le _ _).trans ((add_le_add hn hu).trans (by norm_num))
  obtain ⟨X, hx⟩ := h.exists_le_measureReal_run_mem_of_forall ho ρ _ hb.compl hf
  have hn : specNorm X ^ 2 ≤ L := by
    by_contra! hn
    have hz : {s | (X, (alg s).run (O X)) ∈ Bᶜ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hs => hs (Or.inl hn)
    rw [hz, measureReal_empty] at hx
    norm_num at hx
  refine ⟨H X, ?_, hx.trans (measureReal_mono fun s hs => lt_of_not_ge
    (fun he => hs (Or.inr he)))⟩
  have ht := (specNorm_sq_le_iff_conjTranspose_mul_self_le (T := Xᴴ)
    (show 0 ≤ L by unfold L; positivity)).mp (by rwa [specNorm_conjTranspose])
  rw [Matrix.conjTranspose_conjTranspose] at ht
  exact Matrix.le_iff.mp ht

omit [DecidableEq d] in
/-- Even granting a free rank-$k$ truncation of an arbitrary matrix output, at least
three quarters of the seeds fail on some positive semidefinite input. -/
private theorem small_input
    {alg : S → QueryAlgorithm (d → ℝ) (d → ℝ) q (Matrix d d ℝ)}
    (h : IsMeasurableFamily alg) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {ε : ℝ} (hε : 0 ≤ ε) (hk : 2 ≤ k)
    (hc : 23040 * ε * (Fintype.card d : ℝ) ^ 3 ≤ (k : ℝ) ^ 3)
    (hq : 32 * (q + k) ≤ Fintype.card d) :
    ∃ H : Matrix d d ℝ, H.PosSemidef ∧ 3 / 4 ≤ ρ.real {s |
      (1 + ε) * frobNorm (H - truncatedSVD H k) ^ 2 <
        frobNorm (H - truncatedSVD ((alg s).run H.mulVec) k) ^ 2} := by
  classical
  obtain ⟨Z, hm, hz⟩ := exists_measurable_truncatedSVD_frame (k := Fin k) (n := d)
    (by rw [Fintype.card_fin]; omega)
  simp only [Fintype.card_fin] at hz
  let P := fun B => rangeProjector (Z B)
  have hp (B) : IsStarProjection (P B) ∧ (P B).rank = k := by
    exact ⟨isStarProjection_rangeProjector _, by
      unfold P
      rw [rank_rangeProjector, (hz B).1.rank_eq, Fintype.card_fin]⟩
  have hs := h.mapOutput (g := P) (measurable_rangeProjector.comp hm)
  obtain ⟨H, hH, ht⟩ := hs.exists_posSemidef_le_measureReal_lt_frobNorm_sub_mul_run_sq
    ρ hε hk hc hq (fun _ _ => hp _)
  refine ⟨H, hH, ht.trans (measureReal_mono fun s h' => ?_)⟩
  simp only [Set.mem_ofPred_eq, run_mapOutput] at h' ⊢
  let B := (alg s).run H.mulVec
  have he : truncatedSVD B k * P B = truncatedSVD B k := by
    unfold P
    rw [(hz B).1.rangeProjector_eq, ← Matrix.mul_assoc, (hz B).2]
  have hl := (hp B).1.one_sub.frobNorm_mul_right_le (H - truncatedSVD B k)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, he, sub_sub_sub_cancel_right] at hl
  exact h'.trans_le (pow_le_pow_left₀ (frobNorm_nonneg _) hl 2)

variable (A)
omit [DecidableEq d]
variable {n : Type*} [Fintype n] (U : Matrix d n ℝ)

private noncomputable def compress (k : ℕ) :
    QueryAlgorithm (n → ℝ) (n → ℝ) q (Matrix n n ℝ) where
  query i u := Uᴴ *ᵥ A.query i (U.mulVec ∘ u)
  output u := Uᴴ * truncatedSVD (A.output (U.mulVec ∘ u)) k * U

private theorem run_compress (H : Matrix n n ℝ) :
    (compress A U k).run H.mulVec =
      Uᴴ * truncatedSVD (A.run (U * H * Uᴴ).mulVec) k * U := by
  have he (i) : U.mulVec ∘ (compress A U k).history H.mulVec i =
      A.history (U * H * Uᴴ).mulVec i := by
    induction i with
    | zero => exact funext fun j => j.elim0
    | succ i ih =>
      funext j
      rw [history, history]
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp only [Function.comp_apply, Fin.snoc_last]
        change U *ᵥ H *ᵥ Uᴴ *ᵥ A.query i (U.mulVec ∘ (compress A U k).history H.mulVec i) = _
        rw [ih, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
        exact congrFun ih l
  exact congrArg (fun u => Uᴴ * truncatedSVD (A.output u) k * U) (he q)

private theorem isMeasurableFamily_compress
    {alg : S → QueryAlgorithm (d → ℝ) (d → ℝ) q (Matrix d d ℝ)}
    (h : IsMeasurableFamily alg) :
    IsMeasurableFamily fun s => compress (alg s) U k := by
  have hs := h.comapResponse (f := U.mulVec) (by fun_prop)
  exact ⟨fun i hi => measurable_const.matrix_mulVec (hs.measurable_query i hi),
    (measurable_const.matrix_mul ((measurable_truncatedSVD k).comp
      hs.measurable_output)).matrix_mul measurable_const⟩

private theorem compression_error [DecidableEq n] (hu : HasOrthonormalCols U)
    (H : Matrix n n ℝ) (B : Matrix d d ℝ) :
    frobNorm (U * H * Uᴴ - truncatedSVD (U * H * Uᴴ) k) ≤
      frobNorm (H - truncatedSVD H k) ∧
    frobNorm (H - truncatedSVD (Uᴴ * truncatedSVD B k * U) k) ≤
      frobNorm (U * H * Uᴴ - truncatedSVD B k) := by
  have hr (Z : Matrix d d ℝ) : (Uᴴ * truncatedSVD Z k * U).rank ≤ k :=
    (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (rank_truncatedSVD_le _ _))
  constructor
  · refine (frobNorm_sub_truncatedSVD_le_of_rank_le _ (B := U * truncatedSVD H k * Uᴴ)
      ((Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_right _ _).trans (rank_truncatedSVD_le _ _)))).trans_eq ?_
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hu.frobNorm_mul_conjTranspose_right,
      hu.frobNorm_mul_left]
  · rw [truncatedSVD_of_rank_le _ (hr B)]
    have hl := (hu.frobNorm_mul_right_le (Uᴴ * (U * H * Uᴴ - truncatedSVD B k))).trans
      (hu.frobNorm_conjTranspose_mul_le _)
    simpa only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      hu.conjTranspose_mul_self, Matrix.one_mul, Matrix.mul_assoc H Uᴴ U, Matrix.mul_one] using hl

private theorem padded [DecidableEq n] (W : Matrix d n ℝ) (hw : HasOrthonormalCols W)
    {alg : S → QueryAlgorithm (d → ℝ) (d → ℝ) q (Matrix d d ℝ)}
    (h : IsMeasurableFamily alg) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {ε : ℝ} (hε : 0 ≤ ε) (hk : 2 ≤ k)
    (hc : 23040 * ε * (Fintype.card n : ℝ) ^ 3 ≤ (k : ℝ) ^ 3)
    (hq : 32 * (q + k) ≤ Fintype.card n) :
    ∃ H : Matrix d d ℝ, H.PosSemidef ∧ 3 / 4 ≤ ρ.real {s |
      (1 + ε) * frobNorm (H - truncatedSVD H k) ^ 2 <
        frobNorm (H - truncatedSVD ((alg s).run H.mulVec) k) ^ 2} := by
  obtain ⟨H, hH, ht⟩ := small_input (isMeasurableFamily_compress (k := k) W h) ρ hε hk
    hc hq
  refine ⟨W * H * Wᴴ, hH.mul_mul_conjTranspose_same W, ht.trans (measureReal_mono ?_)⟩
  intro s hs
  simp only [Set.mem_ofPred_eq, run_compress] at hs ⊢
  obtain ⟨h₁, h₂⟩ := compression_error (k := k) W hw H
    ((alg s).run (W * H * Wᴴ).mulVec)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (frobNorm_nonneg _) h₁ 2) (by positivity))
      (hs.trans_le (pow_le_pow_left₀ (frobNorm_nonneg _) h₂ 2))

/-- Adaptive Frobenius lower bound with padding [ZhangEtAl2026, Section 5].
If $32(q+k)$ fits in the ambient dimension and
$23040\varepsilon (32(q+k))^3 \le k^3$, some positive semidefinite input defeats
at least three quarters of the seeds, even allowing a free truncation of the output.
This gives the cube-root dependence for squared relative error. -/
theorem IsMeasurableFamily.exists_posSemidef_le_measureReal_lt_frobNorm_sq
    {alg : S → QueryAlgorithm (d → ℝ) (d → ℝ) q (Matrix d d ℝ)}
    (h : IsMeasurableFamily alg) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {ε : ℝ} (hε : 0 ≤ ε) (hk : 2 ≤ k)
    (hc : 23040 * ε * (32 * ((q : ℝ) + k)) ^ 3 ≤ (k : ℝ) ^ 3)
    (hq : 32 * (q + k) ≤ Fintype.card d) :
    ∃ H : Matrix d d ℝ, H.PosSemidef ∧ 3 / 4 ≤ ρ.real {s |
      (1 + ε) * frobNorm (H - truncatedSVD H k) ^ 2 <
        frobNorm (H - truncatedSVD ((alg s).run H.mulVec) k) ^ 2} := by
  let N := Fin (32 * (q + k))
  have hn : Fintype.card N = 32 * (q + k) := Fintype.card_fin _
  obtain ⟨W, hw, _⟩ := exists_hasOrthonormalCols_mul_mul_conjTranspose_eq_truncatedSVD
    (0 : Matrix d d ℝ) (p := N) hn hq
  exact padded W hw h ρ hε hk (by rw [hn]; push_cast; exact hc) hn.ge

/-- A pair of forward and adjoint probes costs two matvecs. A prescribed schedule
with only one active side costs one matvec per slot. Neither case limits adaptivity. -/
theorem IsMeasurableFamily.exists_posSemidef_le_measureReal_lt_twoSided_sq
    {alg : S → QueryAlgorithm ((d → ℝ) × (d → ℝ)) ((d → ℝ) × (d → ℝ)) q (Matrix d d ℝ)}
    (h : IsMeasurableFamily alg) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {ε : ℝ} (hε : 0 ≤ ε) (hk : 2 ≤ k)
    {t : ℕ} (ht : t = 2 * q ∨ (t = q ∧ ∃ forward, ∀ s, (alg s).UsesSide forward))
    (hc : 23040 * ε * (32 * ((t : ℝ) + k)) ^ 3 ≤ (k : ℝ) ^ 3)
    (hq : 32 * (t + k) ≤ Fintype.card d) :
    ∃ H : Matrix d d ℝ, H.PosSemidef ∧ 3 / 4 ≤ ρ.real {s |
      (1 + ε) * frobNorm (H - truncatedSVD H k) ^ 2 <
        frobNorm (H - truncatedSVD ((alg s).run (twoSidedMulVec H)) k) ^ 2} := by
  rcases ht with rfl | ⟨rfl, forward, hf⟩
  · obtain ⟨H, hH, he⟩ :=
      h.splitPairs.exists_posSemidef_le_measureReal_lt_frobNorm_sq
        ρ hε hk hc hq
    exact ⟨H, hH, by simpa only [run_splitPairs _ hH.isHermitian] using he⟩
  · obtain ⟨H, hH, he⟩ :=
      (h.scheduled forward).exists_posSemidef_le_measureReal_lt_frobNorm_sq
        ρ hε hk hc hq
    exact ⟨H, hH, by simpa only [fun s => (hf s).run_scheduled hH.isHermitian] using he⟩

end NLAlib.QueryAlgorithm
