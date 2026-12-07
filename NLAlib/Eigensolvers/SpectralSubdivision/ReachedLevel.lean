/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.RoundedStates

/-!
# Conditioning on the memory returned by an actual Ops prefix

Successful execution determines its memory and next tape position from the rounded
words already consumed. For countable stored words, one can therefore sum a
conditional level bound over all actually reached states.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_bad_at_reached_level_le` bounds a bad
  next level at the random memory and position reached by the preceding Ops program.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops MeasureTheory ProbabilityTheory

private theorem obs_injective {K : Type} [Inhabited K] : Function.Injective (Mem.obs (K := K)) := by
  intro m t eq
  have pos := congrArg Prod.fst eq
  have len := congrArg (fun p => p.2.1) eq
  have lens := congrArg (fun p => p.2.2.1) eq
  have cells := congrArg (fun p => p.2.2.2) eq
  have store : m.store = t.store := by
    apply Store.ext_get (Store.shape_eq_iff.mpr ⟨len,congrFun lens⟩)
    intro b i
    have reads := congrFun cells (b,i)
    change ((m.store.get b i).isSome,(m.store.get b i).getD default) =
      ((t.store.get b i).isSome,(t.store.get b i).getD default) at reads
    have inj : Function.Injective (fun v : Option K => (v.isSome,v.getD default)) := by
      intro u v e
      cases u <;> cases v <;> first
        | rfl
        | exact congrArg some (congrArg Prod.snd e)
        | cases congrArg Prod.fst e
    exact inj reads
  cases m; cases t; congr

private theorem reached_measurable {K Ω : Type} [Inhabited K] [MeasurableSpace Ω]
    [MeasurableSpace K] [MeasurableSingletonClass K] {Op Tst : Type}
    {I : Interp Op Tst K} (hm : I.IsMeasurable) {win : Op → List ℕ → ℕ}
    (hloc : ∀ op, I.TapeLocal op (win op)) (prog : Stmt Op Tst) (ρ : Env)
    (m x : Mem K) (round : ℝ → K) (hr : Measurable round) (ξ : Ω → Tape ℝ) :
    MeasurableSet[Tape.past ξ x.pos]
      {ω | eval I (fun i j => round (ξ ω i j)) prog ρ m = some x} := by
  let τ : Ω → Tape K := fun ω i j => round (ξ ω i j)
  let f := fun t : Tape K => eval I t prog ρ
  have follows t t' := run_follows hloc t t' prog ρ
  let args := fun ω => ((τ ω).cut x.pos,m)
  have tCut : Measurable[Tape.past ξ x.pos] fun ω => (τ ω).cut x.pos := by
    apply @measurable_pi_lambda _ _ _ (Tape.past ξ x.pos) _ _
    intro i
    apply @measurable_pi_lambda _ _ _ (Tape.past ξ x.pos) _ _
    intro j
    by_cases hi : i < x.pos
    · simp only [Tape.cut,hi,if_true,τ]
      exact hr.comp (Tape.measurable_entry (S := Set.Iio x.pos) hi j)
    · simp only [Tape.cut,hi,if_false]
      exact @measurable_const _ _ _ (Tape.past ξ x.pos) _
  have hargs : Measurable[Tape.past ξ x.pos] args := tCut.prodMk measurable_const
  have meas := hm.measurable_eval prog ρ
  let valid := fun ω => (f (args ω).1 (args ω).2).isSome
  let value := fun ω => Mem.obs ((f (args ω).1 (args ω).2).getD m)
  have eq : {ω | f (τ ω) m = some x} = valid ⁻¹' {true} ∩ value ⁻¹' {Mem.obs x} := by
    ext ω
    constructor
    · intro h
      have c := Follows.cut_of_eq (f := f) follows h (le_refl x.pos)
      change (f ((τ ω).cut x.pos) m).isSome = true ∧
        Mem.obs ((f ((τ ω).cut x.pos) m).getD m) = Mem.obs x
      simp [c]
    · rintro ⟨hv, hx⟩
      change (f ((τ ω).cut x.pos) m).isSome = true at hv
      change Mem.obs ((f ((τ ω).cut x.pos) m).getD m) = Mem.obs x at hx
      apply Follows.eq_of_cut (f := f) follows (q := x.pos) _ le_rfl
      cases h : f ((τ ω).cut x.pos) m with
      | none => simp [h] at hv
      | some y => exact congrArg some (obs_injective (by simpa only [h,Option.getD_some] using hx))
  change MeasurableSet[Tape.past ξ x.pos] {ω | f (τ ω) m = some x}
  rw [eq]
  exact ((meas.1.comp hargs) (measurableSet_singleton true)).inter
    ((Mem.measurable_obs.comp (meas.2.comp hargs)) (measurableSet_singleton (Mem.obs x)))

private theorem bad_at_countable_states {K Ω : Type} [Inhabited K]
    [MeasurableSpace Ω] {Op Tst : Type}
    {I : Interp Op Tst K} (prog : Stmt Op Tst) (ρ : Env) (m : Mem K)
    (round : ℝ → K) {ξ : Ω → Tape ℝ}
    {μ : Measure Ω} {law : ℕ → Measure ℝ} (ht : IsTapeLaw law μ ξ)
    (past : ∀ x : Mem K, MeasurableSet[Tape.past ξ x.pos]
      {ω | eval I (fun i j => round (ξ ω i j)) prog ρ m = some x})
    (pool : Set (Mem K)) (count : pool.Countable)
    (covers : ∀ ω x, eval I (fun i j => round (ξ ω i j)) prog ρ m = some x → x ∈ pool)
    (admitted : Mem K → Prop) (bad : Mem K → Set Ω) {ε : ℝ} (hε : 0 ≤ ε)
    (bound : ∀ x, admitted x → ∀ H, MeasurableSet[Tape.past ξ x.pos] H →
      μ.real (H ∩ bad x) ≤ μ.real H * ε) :
    μ.real {ω | ∃ x, eval I (fun i j => round (ξ ω i j)) prog ρ m = some x ∧
      admitted x ∧ ω ∈ bad x} ≤ ε := by
  classical
  have := ht.isProbabilityMeasure
  let : Countable pool := count.to_subtype
  let reach := fun x : pool => {ω | eval I (fun i j => round (ξ ω i j)) prog ρ m = some x}
  let B := fun x : pool => if admitted x then reach x ∩ bad x else ∅
  have each x : μ (B x) ≤ μ (reach x) * ENNReal.ofReal ε := by
    dsimp only [B]
    split
    · rename_i hx
      have h := ENNReal.ofReal_le_ofReal (bound x hx (reach x) (past x))
      rwa [ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal (measure_ne_top _ _),
        ofReal_measureReal (measure_ne_top _ _)] at h
    · simp
  have disjoint : Pairwise (Function.onFun Disjoint reach) := by
    intro x y ne
    exact Set.disjoint_left.mpr fun _ hx hy => ne (Subtype.ext (Option.some.inj (hx.symm.trans hy)))
  have cover : {ω | ∃ x, eval I (fun i j => round (ξ ω i j)) prog ρ m = some x ∧
      admitted x ∧ ω ∈ bad x} ⊆ ⋃ x, B x := by
    rintro ω ⟨x,hx,ok,fail⟩
    exact Set.mem_iUnion.mpr ⟨⟨x,covers ω x hx⟩, by
      dsimp only [B]; rw [if_pos ok]; exact ⟨hx,fail⟩⟩
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε).mp
  calc
    _ ≤ μ (⋃ x, B x) := measure_mono cover
    _ ≤ ∑' x, μ (B x) := measure_iUnion_le _
    _ ≤ ∑' x, μ (reach x) * ENNReal.ofReal ε := ENNReal.tsum_le_tsum each
    _ = μ (⋃ x, reach x) * ENNReal.ofReal ε := by
      rw [ENNReal.tsum_mul_right,measure_iUnion disjoint (fun x => ht.sigma_le _ _ (past x))]
    _ ≤ 1 * ENNReal.ofReal ε := mul_le_mul_left prob_le_one _
    _ = _ := one_mul _

/-- A conditional failure probability that is uniform over admissible incoming states
also bounds failure at the random state returned by the actual program. The event of
reaching that state and the measurability before its next draw are proved internally. -/
theorem measureReal_bad_at_reached_level_le {K Ω : Type} [Inhabited K] [Countable K]
    [MeasurableSpace Ω] [MeasurableSpace K] [MeasurableSingletonClass K] {Op Tst : Type}
    {I : Interp Op Tst K} (hm : I.IsMeasurable) {win : Op → List ℕ → ℕ}
    (hloc : ∀ op, I.TapeLocal op (win op)) (prog : Stmt Op Tst) (ρ : Env) (m : Mem K)
    (round : ℝ → K) (hr : Measurable round) {ξ : Ω → Tape ℝ}
    {μ : Measure Ω} {law : ℕ → Measure ℝ} (ht : IsTapeLaw law μ ξ)
    (admitted : Mem K → Prop) (bad : Mem K → Set Ω) {ε : ℝ} (hε : 0 ≤ ε)
    (bound : ∀ x, admitted x → ∀ H, MeasurableSet[Tape.past ξ x.pos] H →
      μ.real (H ∩ bad x) ≤ μ.real H * ε) :
    μ.real {ω | ∃ x, eval I (fun i j => round (ξ ω i j)) prog ρ m = some x ∧
      admitted x ∧ ω ∈ bad x} ≤ ε := by
  let encode := fun x : Mem K => (x.store,x.pos)
  have inj : Function.Injective encode := by
    rintro ⟨s,p⟩ ⟨t,q⟩ h
    exact congrArg (fun z => (⟨z.1,z.2⟩ : Mem K)) h
  let : Countable (Mem K) := inj.countable
  exact bad_at_countable_states prog ρ m round ht
    (fun x => reached_measurable hm hloc prog ρ m x round hr ξ) Set.univ (Set.to_countable _)
    (fun _ _ _ => Set.mem_univ _) admitted bad hε bound

/-- Condition on the actual returned memory even when arithmetic and dense kernels use
real representatives of words. Only the random samples need a countable encoding. -/
theorem measureReal_bad_at_rounded_level_le {K W Ω : Type} [Inhabited K] [Countable W]
    [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSingletonClass W] {Op Tst : Type}
    {I : Interp Op Tst K} (F : Op → BlockFn K)
    (calls : I.call = (Interp.ofFns (Tst := Tst) F).call) (prog : Stmt Op Tst) (ρ : Env) (m : Mem K)
    (round : ℝ → W) (decode : W → K) (hr : Measurable round) {ξ : Ω → Tape ℝ}
    {μ : Measure Ω} {law : ℕ → Measure ℝ} (ht : IsTapeLaw law μ ξ)
    (admitted : Mem K → Prop) (bad : Mem K → Set Ω) {ε : ℝ} (hε : 0 ≤ ε)
    (bound : ∀ x, admitted x → ∀ H, MeasurableSet[Tape.past ξ x.pos] H →
      μ.real (H ∩ bad x) ≤ μ.real H * ε) :
    μ.real {ω | ∃ x, eval I (fun i j => decode (round (ξ ω i j))) prog ρ m = some x ∧
      admitted x ∧ ω ∈ bad x} ≤ ε := by
  exact bad_at_countable_states prog ρ m (decode ∘ round) ht
    (fun x => measurableSet_rounded_state F calls prog ρ m x round hr decode ξ) _
    (countable_rounded_states F calls prog ρ m decode)
    (fun ω _ run => ⟨fun i j => round (ξ ω i j),run⟩) admitted bad hε bound

end NLAlib.SpectralSubdivision
