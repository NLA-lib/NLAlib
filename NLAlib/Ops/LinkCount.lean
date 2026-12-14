/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.LinkWorkspace

/-!
# Static counts for linked routines

A retained primitive keeps its dimension arguments. A replacement may have
a different signature, provided its count is bounded for all operand offsets.
The bound is an inequality because two branches may use different source
operations that become the same operation after linking.

## Main results

* `NLAlib.Ops.stmtCost_link_le` transports a whole program's budget.
-/

@[expose] public section

namespace NLAlib.Ops

variable {Op Lo Tst : Type}

/-- Reprice primitive calls and retain tests with their dimensions. -/
noncomputable def Count.substitute (f : Op → List ℕ → Count Lo Tst) :
    Count Op Tst →+ Count Lo Tst :=
  lift fun o d => match o with
    | .inl a => f a d
    | .inr q => Count.test q d

@[simp] theorem Count.substitute_one (f : Op → List ℕ → Count Lo Tst) (o : Op) (d : List ℕ) :
    substitute f (one o d) = f o d := by
  simp [substitute, one, lift_single]

@[simp] theorem Count.substitute_test (f : Op → List ℕ → Count Lo Tst) (q : Tst) (d : List ℕ) :
    substitute f (test q d) = test q d := by
  simp [substitute, test, lift_single]

theorem Count.substitute_mono (f : Op → List ℕ → Count Lo Tst) :
    Monotone (substitute f) := lift_mono _

/-- A budget for each replacement, uniform over all operand offsets. -/
def Table.Prices (T : Table Op Lo Tst) (f : Op → List ℕ → Count Lo Tst) : Prop :=
  ∀ o d, match T o with
    | .inl R => ∀ offs, stmtCost R.body (d ++ offs) ≤ f o d
    | .inr a => Count.one a d ≤ f o d

variable {T : Table Op Lo Tst} {f : Op → List ℕ → Count Lo Tst}

private theorem link_call_le (h : T.Prices f) (o : Op) (ds : List IExp)
    (ins outs : List Operand) (idx : List ℕ) :
    stmtCost ((Stmt.call o ds ins outs).link T) idx ≤ Count.substitute f (useCost o ds idx) := by
  have hp := h o
  cases he : T o with
  | inl R =>
    by_cases hf : R.Fits ds.length ins.length outs.length
    · simp only [Stmt.link, he, if_pos hf, stmtCost, useCost]
      cases hd : IExp.evalList idx ds with
      | none => simp
      | some d =>
        cases IExp.evalList idx ((ins ++ outs).map Operand.off) with
        | none => simp
        | some offs =>
          specialize hp d
          simp only [he] at hp
          simpa using hp offs
    · simp [Stmt.link, he, hf, stmtCost]
  | inr a =>
    simp only [Stmt.link, he, stmtCost, useCost]
    cases IExp.evalList idx ds with
    | none => simp
    | some d => simpa [he] using hp d

private theorem substitute_testCost (q : Tst) (ds : List IExp) (idx : List ℕ) :
    Count.substitute f (testCost q ds idx) = testCost q ds idx := by
  unfold testCost
  cases IExp.evalList idx ds <;> simp

/-- Static counts after linking are bounded by substituting the price of each source call. -/
theorem stmtCost_link_le (h : T.Prices f) (s : Stmt Op Tst) (idx : List ℕ) :
    stmtCost (s.link T) idx ≤ Count.substitute f (stmtCost s idx) := by
  have hm := Count.substitute_mono f
  induction s generalizing idx with
  | skip | abort => simp [Stmt.link, stmtCost]
  | call o ds ins outs => exact link_call_le h o ds ins outs idx
  | seq a b ha hb =>
    simp only [Stmt.link, stmtCost, map_add]
    exact add_le_add (ha idx) (hb idx)
  | ite q ds ins a b ha hb =>
    simp only [Stmt.link, stmtCost, map_add, substitute_testCost]
    exact add_le_add le_rfl (sup_le ((ha idx).trans (hm le_sup_left))
      ((hb idx).trans (hm le_sup_right)))
  | whileFuel fuel q ds ins a b ha hb =>
    simp only [Stmt.link, stmtCost, map_add, map_sum, substitute_testCost]
    refine add_le_add (Finset.sum_le_sum fun i _ => add_le_add le_rfl (ha _)) ?_
    exact Finset.sup_le fun j hj => (hb _).trans (hm (Finset.le_sup (f := fun j =>
      stmtCost b (idx ++ [j])) hj))
  | bindIdx q ins bound body ih =>
    simp only [Stmt.link, stmtCost, map_add, Count.substitute_test]
    exact add_le_add le_rfl (Finset.sup_le fun j hj => (ih _).trans
      (hm (Finset.le_sup (f := fun j => stmtCost body (idx ++ [j])) hj)))
  | allocAs _ _ _ ih | note _ _ ih => exact ih idx
  | loop n body ih =>
    simp only [Stmt.link, stmtCost, map_sum]
    exact Finset.sum_le_sum fun i _ => ih _
  | frame ds args body ih =>
    simp only [Stmt.link, stmtCost]
    cases IExp.evalList idx ds <;> cases IExp.evalList idx (args.map Operand.off) <;>
      first | exact ih _ | simp

end NLAlib.Ops
