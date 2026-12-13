/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.SingleCall
public import NLAlib.Ops.OperationCount

/-!
# Full canonical work outside a designated subroutine

## Main results

* `NLAlib.Ops.SingleCall.exec_work` splits the cost of a complete instrumented program execution.
-/

@[expose] public section
namespace NLAlib.Ops
variable {Op Tst K : Type}

/-- Repricing operations absent from the tree does not change its static weighted cost. -/
theorem stmtWeightedCost_eq_on_allOps (f g : Op → List ℕ → ℕ) (q : Tst → List ℕ → ℕ)
    (selected : Op → Bool) (he : ∀ o, selected o = true → f o = g o)
    (s : Stmt Op Tst) (h : s.allOps selected = true) (idx : List ℕ) :
    stmtWeightedCost f q s idx = stmtWeightedCost g q s idx := by
  induction s generalizing idx with
  | skip | abort => rfl
  | call o ds xs ys => simp only [stmtWeightedCost, he o h]
  | seq _ _ ihs iht | ite _ _ _ _ _ ihs iht | whileFuel _ _ _ _ _ _ ihs iht =>
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
    simp only [stmtWeightedCost, ihs hs, iht ht]
  | allocAs _ _ _ ih | note _ _ ih => exact ih h _
  | loop _ _ ih | bindIdx _ _ _ _ ih => simp only [stmtWeightedCost, ih h]
  | frame ds xs _ ih =>
    simp only [stmtWeightedCost]
    cases IExp.evalList idx ds <;> cases IExp.evalList idx (xs.map Operand.off) <;> simp only [ih h]

/-- The provenance and exact measured work of the optional invocation in a canonical run. -/
theorem SingleCall.exec_work {r b : ℕ} (p : Program Op Tst r b)
    (c : SingleCall Op Tst) (s : Stmt Op Tst) (hp : c.plug s = p.body)
    (I : Interp Op Tst K) (R : ResourceModel Op Tst) {τ : Tape K}
    {formats : Fin b → StorageFormat} {d : Fin r → ℕ} {m : Mem K} {st}
    (hr : exec p I R formats τ d m = some st) :
    ∃ k, SingleCall.Measured I.instrument (instrumentWorkspace R.workspace) τ R.work s.instrument k
        (c.firstEntry I τ (Program.environment (b := b) d) m) ∧
      R.work st.cost ≤ stmtWeightedCost (Sum.elim R.operationWork R.coreWork) R.queryWork
        (c.plug .abort).instrument (Program.environment (b := b) d).idx + k := by
  unfold exec at hr
  split_ifs at hr with ht
  obtain ⟨raw, hraw, rfl⟩ := Option.map_eq_some_iff.mp hr
  rw [← hp, ← SingleCall.plug_instrument] at hraw
  obtain ⟨k, hm, hw⟩ := c.instrument.split_work I.instrument (instrumentWorkspace R.workspace)
    (Sum.elim R.operationWork R.coreWork) R.queryWork τ s.instrument
    (by exact le_rfl : (St.init m).cur ≤ (St.init m).peak) hraw
  rw [SingleCall.firstEntry_instrument] at hm
  have he : c.instrument.plug (.abort : Stmt _ _) = (c.plug .abort).instrument :=
    c.plug_instrument .abort
  rw [he] at hw
  refine ⟨k, hm, ?_⟩
  simpa only [St.init, St.reserveQueries, ResourceModel.work, map_zero, zero_add] using hw

end NLAlib.Ops
