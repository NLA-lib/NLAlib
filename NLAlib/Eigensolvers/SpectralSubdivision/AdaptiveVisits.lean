/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.ScheduledVisit
public import NLAlib.Eigensolvers.SpectralSubdivision.RootTail

/-!
# The rounded history before an adaptive visit

A history exposes both rounded stream entries at each position strictly before
the next draw. Branches, rank, and the next sketch length may be arbitrary
functions of this countable history. Neither a deterministic tape position nor
measurability of the numerical eigenbasis selection is required.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_exists_bad_history_visit_le` composes
  conditional failure bounds at the positions selected by the adaptive scan.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops MeasureTheory ProbabilityTheory

/-- The rounded Gaussian and uniform entries available before one tape position. -/
abbrev DrawHistory (W : Type) := Σ q : ℕ, Fin q → Fin 2 → W

/-- Both rounded streams strictly before position `q`. -/
def roundedTapePrefix {W : Type} (round : ℝ → W) (τ : Tape ℝ) (q : ℕ) : DrawHistory W :=
  ⟨q, fun i j => round (τ i (if j = 0 then Stream.gauss else Stream.unif))⟩

/-- The history before visit zero includes the perturbation and the grid. Every
subsequent history advances by the sketch length selected from the preceding one.
A skipped or deterministic visit may advance by zero. -/
def visitHistory {W : Type} (round : ℝ → W) (τ : Tape ℝ) (start : ℕ)
    (draws : ℕ → DrawHistory W → ℕ) : ℕ → DrawHistory W
  | 0 => roundedTapePrefix round τ start
  | j + 1 => let prev := visitHistory round τ start draws j
             roundedTapePrefix round τ (prev.1 + draws j prev)

private theorem measurableSet_prefix_eq {Ω W : Type} [MeasurableSpace Ω]
    [MeasurableSpace W] [MeasurableSingletonClass W] (round : ℝ → W) (hr : Measurable round)
    (ξ : Ω → Tape ℝ) (q : ℕ) (w : DrawHistory W) :
    MeasurableSet[Tape.past ξ w.1] {ω | roundedTapePrefix round (ξ ω) q = w} := by
  rcases w with ⟨t,v⟩
  by_cases h : q = t
  · subst t
    let words := fun (ω : Ω) (i : Fin q) (j : Fin 2) =>
      round (ξ ω i (if j = 0 then Stream.gauss else Stream.unif))
    have hm : Measurable[Tape.past ξ q] words := by
      apply @measurable_pi_lambda _ _ _ (Tape.past ξ q) _ _
      intro i
      apply @measurable_pi_lambda _ _ _ (Tape.past ξ q) _ _
      intro j
      exact hr.comp (Tape.measurable_entry (S := Set.Iio q) i.isLt _)
    have eq : {ω | roundedTapePrefix round (ξ ω) q = ⟨q,v⟩} = words ⁻¹' {v} := by
      ext ω
      exact ⟨fun h => sigma_mk_injective h, fun h => congrArg (Sigma.mk q) h⟩
    rw [eq]
    exact hm (measurableSet_singleton v)
  · have eq : {ω | roundedTapePrefix round (ξ ω) q = ⟨t,v⟩} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun _ h' => h (congrArg Sigma.fst h')
    rw [eq]
    exact @MeasurableSet.empty Ω (Tape.past ξ _)

/-- The event of reaching a particular history at visit `j` is determined before
that history's next unused tape position, even if earlier visits used no samples. -/
theorem measurableSet_visitHistory {Ω W : Type} [MeasurableSpace Ω] [Countable W]
    [MeasurableSpace W] [MeasurableSingletonClass W] (round : ℝ → W) (hr : Measurable round)
    (ξ : Ω → Tape ℝ) (start : ℕ) (draws : ℕ → DrawHistory W → ℕ) (j : ℕ) (w : DrawHistory W) :
    MeasurableSet[Tape.past ξ w.1] {ω | visitHistory round (ξ ω) start draws j = w} := by
  induction j generalizing w with
  | zero => exact measurableSet_prefix_eq round hr ξ start w
  | succ j ih =>
    let H := fun ω => visitHistory round (ξ ω) start draws j
    let size := fun v : DrawHistory W => v.1 + draws j v
    let E := fun v : DrawHistory W => if size v = w.1 then {ω | H ω = v} ∩
      {ω | roundedTapePrefix round (ξ ω) (size v) = w} else ∅
    have eq : {ω | visitHistory round (ξ ω) start draws (j+1) = w} = ⋃ v, E v := by
      ext ω
      constructor
      · intro he
        have len := congrArg Sigma.fst he
        change size (H ω) = w.1 at len
        refine Set.mem_iUnion.mpr ⟨H ω, ?_⟩
        rw [show E (H ω) = _ from if_pos len]
        exact ⟨rfl,he⟩
      · intro he
        obtain ⟨v,hv⟩ := Set.mem_iUnion.mp he
        dsimp only [E] at hv
        split at hv
        · obtain ⟨hv,hp⟩ := hv
          change roundedTapePrefix round (ξ ω) (size (H ω)) = w
          change H ω = v at hv
          rw [hv]
          exact hp
        · exact False.elim hv
    rw [eq]
    apply MeasurableSet.iUnion
    intro v
    dsimp only [E]
    split
    · rename_i h
      have le : v.1 ≤ w.1 := h ▸ Nat.le_add_right _ _
      exact ((Tape.past_mono (ξ := ξ) le) _ (ih v)).inter (measurableSet_prefix_eq round hr ξ _ w)
    · exact @MeasurableSet.empty Ω (Tape.past ξ w.1)

/-- A uniform bound on the probability of a bad visit, conditional on any event
known before its first fresh draw, costs at most `J * ε` over `J` adaptive visits.
The reached events and their disjointness are proved from the history recursion. -/
theorem measureReal_exists_bad_history_visit_le {Ω W : Type} [MeasurableSpace Ω] [Countable W]
    [MeasurableSpace W] [MeasurableSingletonClass W] {μ : Measure Ω} {law : ℕ → Measure ℝ}
    {ξ : Ω → Tape ℝ} (ht : IsTapeLaw law μ ξ) (round : ℝ → W) (hr : Measurable round)
    (start J : ℕ) (draws : ℕ → DrawHistory W → ℕ) (bad : Fin J → DrawHistory W → Set Ω)
    {ε : ℝ} (hε : 0 ≤ ε)
    (localBound : ∀ j w (E : Set Ω), MeasurableSet[Tape.past ξ w.1] E →
      μ.real (E ∩ bad j w) ≤ μ.real E * ε) :
    μ.real {ω | ∃ j : Fin J, ω ∈ bad j (visitHistory round (ξ ω) start draws j)} ≤ J * ε := by
  have := ht.isProbabilityMeasure
  let H := fun j ω => visitHistory round (ξ ω) start draws j
  let reach := fun (j : Fin J) (w : DrawHistory W) => {ω | H j ω = w}
  have past (j : Fin J) w := measurableSet_visitHistory round hr ξ start draws j w
  have disj (j : Fin J) : Pairwise (Function.onFun Disjoint (reach j)) := by
    intro v w ne
    exact Set.disjoint_left.mpr fun ω hv hw => ne (hv.symm.trans hw)
  have bound (j : Fin J) : μ.real (⋃ w, reach j w ∩ bad j w) ≤ ε := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε).mp
    calc
      _ ≤ ∑' w, μ (reach j w ∩ bad j w) := measure_iUnion_le _
      _ ≤ ∑' w, μ (reach j w) * ENNReal.ofReal ε := ENNReal.tsum_le_tsum fun w => by
        have h := ENNReal.ofReal_le_ofReal (localBound j w _ (past j w))
        rwa [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (measure_ne_top μ _),
          ofReal_measureReal (measure_ne_top μ _)] at h
      _ = μ (⋃ w, reach j w) * ENNReal.ofReal ε := by
        rw [ENNReal.tsum_mul_right, measure_iUnion (disj j) (fun w => ht.sigma_le _ _ (past j w))]
      _ ≤ 1 * ENNReal.ofReal ε := mul_le_mul_left prob_le_one _
      _ = _ := one_mul _
  refine (measureReal_mono (s₂ := ⋃ j, ⋃ w, reach j w ∩ bad j w) ?_).trans ?_
  · rintro ω ⟨j,h⟩
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨H j ω,rfl,h⟩⟩
  · exact (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun j _ => bound j).trans_eq (by simp))

end NLAlib.SpectralSubdivision
