/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.ReachedLevel

/-!
# Probability of failure over the native bounded rounds

The initialization may depend on earlier draws, and the cursor at a later round depends
on the ranks found by the algorithm. The total bound sums over the actual Ops prefixes.
The invariant may contain existential spectral data and may include early completion.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_not_rounds_le` adds one conditional charge per
  round to the initialization failure probability.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision

open Ops MeasureTheory ProbabilityTheory

/-- If initialization establishes the depth-zero invariant except on mass `α` and
each native loop body preserves the next invariant except on relative mass `ε`,
the final failure probability is at most `α + L ε`. Only the random word encoding
must be countable, even when the kernel maps use real or complex arithmetic. -/
theorem measureReal_not_rounds_le {K W Ω Op Tst : Type} [Inhabited K] [Countable W]
    [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSingletonClass W]
    {I : Interp Op Tst K} (F : Op → BlockFn K) (calls : I.call = (Interp.ofFns (Tst := Tst) F).call)
    (ρ : Env) (m : Mem K) (init body : Stmt Op Tst) (L : ℕ) (valid : ℕ → Mem K → Prop)
    (round : ℝ → W) (decode : W → K) (hr : Measurable round) {ξ : Ω → Tape ℝ}
    {μ : Measure Ω} {law : ℕ → Measure ℝ} (ht : IsTapeLaw law μ ξ)
    (α ε : ℝ) (hε : 0 ≤ ε) :
    let τ := fun ω i j => decode (round (ξ ω i j))
    μ.real {ω | ¬∃ x, eval I (τ ω) init ρ m = some x ∧ valid 0 x} ≤ α →
    (∀ j < L, ∀ x, valid j x → ∀ E, MeasurableSet[Tape.past ξ x.pos] E →
      μ.real (E ∩ {ω | ¬∃ y, eval I (τ ω) body (ρ.pushIdx j) x = some y ∧ valid (j + 1) y})
        ≤ μ.real E * ε) →
    μ.real {ω | ¬∃ x, eval I (τ ω) (.seq init (.loop (.const L) body)) ρ m = some x ∧
      valid L x} ≤ α + L * ε := by
  intro τ start step
  have := ht.isProbabilityMeasure
  let priorRounds := fun j => Stmt.seq init (.loop (.const j) body)
  let fails := fun j => {ω | ¬∃ x, eval I (τ ω) (priorRounds j) ρ m = some x ∧ valid j x}
  have grow (j : ℕ) (ω : Ω) :
      eval I (τ ω) (priorRounds (j + 1)) ρ m =
        (eval I (τ ω) (priorRounds j) ρ m).bind (eval I (τ ω) body (ρ.pushIdx j)) := by
    simp only [priorRounds,eval,IExp.eval,Option.bind_some,iter,Option.bind_assoc]
  suffices all : ∀ j ≤ L, μ.real (fails j) ≤ α + j * ε from all L le_rfl
  intro j cap
  induction j with
  | zero =>
    simpa [fails,priorRounds,eval,IExp.eval,iter] using start
  | succ j ih =>
    let bad := fun x => {ω | ¬∃ y, eval I (τ ω) body (ρ.pushIdx j) x = some y ∧ valid (j+1) y}
    let lost := {ω | ∃ x, eval I (τ ω) (priorRounds j) ρ m = some x ∧ valid j x ∧ ω ∈ bad x}
    have localBound : μ.real lost ≤ ε :=
      measureReal_exists_bad_at_rounded_level_le F calls (priorRounds j) ρ m round decode hr ht
        (valid j) bad hε (step j (by omega))
    have cover : fails (j+1) ⊆ fails j ∪ lost := by
      intro ω fail
      by_cases prev : ω ∈ fails j
      · exact Or.inl prev
      · obtain ⟨x,hx,ok⟩ := not_not.mp prev
        refine Or.inr ⟨x,hx,ok,?_⟩
        rintro ⟨y,hy,v⟩
        exact fail ⟨y,by rw [grow,hx,Option.bind_some]; exact hy,v⟩
    have b := (measureReal_mono cover).trans ((measureReal_union_le _ _).trans
      (add_le_add (ih (by omega)) localBound))
    push_cast
    linarith

end NLAlib.SpectralSubdivision
