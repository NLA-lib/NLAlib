/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Level
public import NLAlib.Eigensolvers.SpectralSubdivision.Entry

/-!
# Bounded subdivision rounds and early completion

A live level either advances the active partition or finishes with stored outputs.
Once the completion word is nonzero all subsequent native tests preserve those
outputs and the tape position. The fallback at the cap is unreachable when no
active partition survives the final depth.

## Main results

* `NLAlib.SpectralSubdivision.subdivision_rounds_writes` discharges the counted
  loop, status tests and final fallback using a level invariant.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- The actual bounded traversal and fallback, with the level invariant supplied at
successive active depths. Only an active state calls the level. A completed state
carries its original outputs through all remaining iterations. -/
theorem subdivision_rounds_writes {K : Type} {dec : K → ℝ}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hCmp : IsCmp dec I) {τ : Tape K}
    {ρ : Env} {m : Mem K} {depth : IExp} {L : ℕ} (hL : depth.eval ρ.idx = some L)
    {bad doneFlag : List Operand} {b t : ℕ × ℕ}
    (hb : ∀ j, Operand.evalList (ρ.pushIdx j) bad = some [b])
    (ht : ∀ j, Operand.evalList (ρ.pushIdx j) doneFlag = some [t])
    (ht₀ : Operand.evalList ρ doneFlag = some [t]) (F : Fp)
    (level fallback : Stmt DenseOp (CmpTst ⊕ IdxTst)) (active : ℕ → Mem K → Prop)
    (post : Mem K → Prop) (hinit : active 0 m)
    (hbad : ∀ j < L, ∀ x, active j x → ∃ f, x.store.get b.1 b.2 = some f ∧ dec f = 0)
    (hactive : ∀ j < L, ∀ x, active j x → ∃ f, x.store.get t.1 t.2 = some f ∧ dec f = 0)
    (hterm : ∀ x, ¬active L x) :
    let finished := fun x : Mem K => post x ∧
      (∃ f, x.store.get t.1 t.2 = some f ∧ dec f ≠ 0) ∧
      ∃ f, x.store.get b.1 b.2 = some f ∧ dec f = 0
    (∀ j < L, ∀ x, active j x → Writes .total I τ level (ρ.pushIdx j) F
      (fun y => active (j + 1) y ∨ finished y) x) →
    Writes .total I τ (.seq (.loop depth (.ite (Has.inj CmpTst.isZero) [] bad
      (.ite (Has.inj CmpTst.isZero) [] doneFlag level .skip) .skip))
      (.ite (Has.inj CmpTst.isZero) [] doneFlag fallback .skip)) ρ F post m := by
  intro finished step
  let inv := fun j x => active j x ∨ finished x
  refine (writes_loop hL (fun _ => F) (fun _ _ => le_rfl) inv (Or.inl hinit) ?_).seq_le le_rfl ?_
  · intro j hj x _ old
    have good : ∃ f, x.store.get b.1 b.2 = some f ∧ dec f = 0 :=
      old.elim (hbad j hj x) (fun hc => hc.2.2)
    obtain ⟨v,hv,hz⟩ := good
    refine writes_ite rfl (hb j) (hCmp.test_isZero hv) ?_
    simp only [hz,decide_true,if_true]
    rcases old with ha | hc
    · obtain ⟨f,hf,hz'⟩ := hactive j hj x ha
      refine writes_ite rfl (ht j) (hCmp.test_isZero hf) ?_
      simpa only [hz',decide_true,if_true] using step j hj x ha
    · obtain ⟨f,hf,hne⟩ := hc.2.1
      refine writes_ite rfl (ht j) (hCmp.test_isZero hf) ?_
      simp only [hne,decide_false]
      exact (Writes.skip (Or.inr hc : inv (j+1) x)).mono bot_le (fun _ _ h => h)
  · intro x _ h
    have hc := h.resolve_left (hterm x)
    obtain ⟨f,hf,hne⟩ := hc.2.1
    refine writes_ite rfl ht₀ (hCmp.test_isZero hf) ?_
    simp only [hne,decide_false]
    exact (Writes.skip hc.1).mono bot_le (fun _ _ h => h)

end NLAlib.SpectralSubdivision
