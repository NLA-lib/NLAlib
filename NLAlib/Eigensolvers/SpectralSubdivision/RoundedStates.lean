/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.LevelTail
public import NLAlib.Ops.Logic.Probabilistic

/-!
# Reachable states for the rounded dense interpreter

The perturbation proof represents decoded floating-point words as reals. Even with that
representation, a program built from block functions can reach only countably many memories
from a fixed input when the random words come from a countable format.

## Main results

* `NLAlib.SpectralSubdivision.countable_rounded_states` covers every successful native prefix,
  with no bound on its data-dependent tape consumption.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision

open Ops MeasureTheory

private theorem finite_streams {K Op Tst : Type} {I : Interp Op Tst K} (F : Op → BlockFn K)
    (calls : I.call = (Interp.ofFns (Tst := Tst) F).call) (prog : Stmt Op Tst) :
    ∃ N : ℕ, ∀ t t' : Tape K, (∀ i j, j < N → t i j = t' i j) → eval I t prog = eval I t' prog := by
  induction prog with
  | skip | abort => exact ⟨0,fun _ _ _ => rfl⟩
  | call o ds ins outs =>
    refine ⟨(F o).stream + 1, fun t t' agree => ?_⟩
    have eq d i z (m : Mem K) : I.call o d i z t m = I.call o d i z t' m := by
      have win : t.window (F o).stream m.pos ((F o).win d) =
          t'.window (F o).stream m.pos ((F o).win d) := by
        simp only [Tape.window,agree _ _ (Nat.lt_succ_self (F o).stream)]
      rw [calls]
      simp only [Interp.ofFns,BlockFn.apply,win]
    funext ρ m
    simp only [eval,Interp.callS,eq]
  | seq _ _ ih ih' | ite _ _ _ _ _ ih ih' | whileFuel _ _ _ _ _ _ ih ih' =>
    obtain ⟨N,h⟩ := ih
    obtain ⟨N',h'⟩ := ih'
    refine ⟨max N N',fun t t' eq => ?_⟩
    have a := h t t' (fun i j hj => eq i j (hj.trans_le (le_max_left _ _)))
    have b := h' t t' (fun i j hj => eq i j (hj.trans_le (le_max_right _ _)))
    funext ρ m
    simp only [eval,a,b]
  | allocAs _ _ _ ih | loop _ _ ih | frame _ _ _ ih | bindIdx _ _ _ _ ih | note _ _ ih =>
    obtain ⟨N,h⟩ := ih
    refine ⟨N,fun t t' eq => ?_⟩
    funext ρ m
    simp only [eval,h t t' eq]

private def rectangleTape {K W : Type} [Inhabited K] {q N : ℕ} (dec : W → K)
    (w : Fin q → Fin N → W) : Tape K := fun i j =>
  if hi : i < q then if hj : j < N then dec (w ⟨i,hi⟩ ⟨j,hj⟩) else default else default

private theorem rounded_rectangles {K W Op Tst : Type} [Inhabited K]
    {I : Interp Op Tst K} (F : Op → BlockFn K) (calls : I.call = (Interp.ofFns (Tst := Tst) F).call)
    (prog : Stmt Op Tst) (ρ : Env) (m : Mem K) (decode : W → K) :
    ∃ N : ℕ, ∀ (t : Tape W) (x : Mem K),
      eval I (fun i j => decode (t i j)) prog ρ m = some x ↔
      eval I (rectangleTape decode (fun (i : Fin x.pos) (j : Fin N) => t i j)) prog ρ m =
        some x := by
  obtain ⟨N,support⟩ := finite_streams F calls prog
  refine ⟨N,fun t x => ?_⟩
  let τ : Tape K := fun i j => decode (t i j)
  let w := fun (i : Fin x.pos) (j : Fin N) => t i j
  have loc : ∀ o, I.TapeLocal o (F o).win := by
    intro o
    unfold Interp.TapeLocal
    rw [calls]
    exact Interp.ofFns_tapeLocal F o
  have eq := support (τ.cut x.pos) (rectangleTape decode w) (fun i j hj => by
    by_cases hi : i < x.pos <;> simp [τ,w,rectangleTape,Tape.cut,hi,hj])
  rw [← eq]
  have follows := fun t t' => run_follows loc t t' prog ρ
  exact ⟨fun h => Follows.cut_of_eq (f := fun t => eval I t prog ρ) follows h le_rfl,
    fun h => Follows.eq_of_cut (f := fun t => eval I t prog ρ) follows h le_rfl⟩

/-- From a fixed state even real-valued kernels and adaptive control can produce only
countably many return values on decoded countable random words. A successful run is
determined by a finite rectangle of sample positions and stream indices. -/
theorem countable_rounded_states {K W Op Tst : Type} [Inhabited K] [Countable W]
    {I : Interp Op Tst K} (F : Op → BlockFn K) (calls : I.call = (Interp.ofFns (Tst := Tst) F).call)
    (prog : Stmt Op Tst) (ρ : Env) (m : Mem K) (decode : W → K) :
    {x : Mem K | ∃ t : Tape W, eval I (fun i j => decode (t i j)) prog ρ m = some x}.Countable := by
  obtain ⟨N,rect⟩ := rounded_rectangles F calls prog ρ m decode
  let result := fun w : Σ q : ℕ, Fin q → Fin N → W =>
    (eval I (rectangleTape decode w.2) prog ρ m).getD m
  apply (Set.countable_range result).mono
  rintro x ⟨t,run⟩
  let w : Σ q : ℕ, Fin q → Fin N → W := ⟨x.pos, fun i j => t i j⟩
  refine ⟨w,?_⟩
  exact congrArg (fun a : Option (Mem K) => a.getD m) ((rect t x).mp run)

/-- For each returned memory, its preimage on rounded samples is measurable
strictly before its final cursor. No measurability of the dense kernel maps is required. -/
theorem measurableSet_rounded_state {K W Op Tst Ω : Type} [Inhabited K] [Countable W]
    [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSingletonClass W]
    {I : Interp Op Tst K} (F : Op → BlockFn K) (calls : I.call = (Interp.ofFns (Tst := Tst) F).call)
    (prog : Stmt Op Tst) (ρ : Env) (m x : Mem K) (round : ℝ → W) (hr : Measurable round)
    (decode : W → K) (ξ : Ω → Tape ℝ) :
    MeasurableSet[Tape.past ξ x.pos]
      {ω | eval I (fun i j => decode (round (ξ ω i j))) prog ρ m = some x} := by
  classical
  obtain ⟨N,rect⟩ := rounded_rectangles F calls prog ρ m decode
  let words := fun (ω : Ω) (i : Fin x.pos) (j : Fin N) => round (ξ ω i j)
  have meas : Measurable[Tape.past ξ x.pos] words := by
    apply @measurable_pi_lambda _ _ _ (Tape.past ξ x.pos) _ _
    intro i
    apply @measurable_pi_lambda _ _ _ (Tape.past ξ x.pos) _ _
    exact fun j => hr.comp (Tape.measurable_entry (S := Set.Iio x.pos) i.isLt j)
  let accept := {w : Fin x.pos → Fin N → W | eval I (rectangleTape decode w) prog ρ m = some x}
  have eq : {ω | eval I (fun i j => decode (round (ξ ω i j))) prog ρ m = some x} =
      words ⁻¹' accept := Set.ext fun ω => rect (fun i j => round (ξ ω i j)) x
  rw [eq]
  exact meas ((Set.to_countable accept).measurableSet)

/-- A property of the returned memory defines a measurable event for the dense interpreter
on countably encoded draws. The property may quantify over arbitrary spectral witnesses. -/
theorem measurableSet_rounded_return {K W Op Tst Ω : Type} [Inhabited K] [Countable W]
    [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSingletonClass W]
    {I : Interp Op Tst K} (F : Op → BlockFn K) (calls : I.call = (Interp.ofFns (Tst := Tst) F).call)
    (prog : Stmt Op Tst) (ρ : Env) (m : Mem K) (round : ℝ → W) (hr : Measurable round)
    (decode : W → K) {ξ : Ω → Tape ℝ} {μ : Measure Ω} {law : ℕ → Measure ℝ}
    (ht : IsTapeLaw law μ ξ) (accept : Mem K → Prop) :
    MeasurableSet {ω | ∃ x, eval I (fun i j => decode (round (ξ ω i j))) prog ρ m = some x ∧
      accept x} := by
  classical
  let states := {x : Mem K | ∃ t : Tape W, eval I (fun i j => decode (t i j)) prog ρ m = some x}
  have : Countable states := (countable_rounded_states F calls prog ρ m decode).to_subtype
  let E := fun x : states => if accept x then
    {ω | eval I (fun i j => decode (round (ξ ω i j))) prog ρ m = some x.val} else ∅
  have ed : ∀ x : states, MeasurableSet (E x) := by
    intro x
    dsimp only [E]
    split
    · exact ht.sigma_le _ _ (measurableSet_rounded_state F calls prog ρ m x round hr decode ξ)
    · exact MeasurableSet.empty
  convert MeasurableSet.iUnion ed using 1
  ext ω
  constructor
  · rintro ⟨x,run,ok⟩
    exact Set.mem_iUnion.mpr ⟨⟨x,fun i j => round (ξ ω i j),run⟩,by simpa [E,ok] using run⟩
  · intro found
    obtain ⟨x,h⟩ := Set.mem_iUnion.mp found
    dsimp only [E] at h
    split at h
    · exact ⟨x,h,by assumption⟩
    · exact False.elim h

end NLAlib.SpectralSubdivision
