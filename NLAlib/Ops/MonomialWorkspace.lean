/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.MonomialWork
public import NLAlib.Ops.Workspace

/-!
# Dimension bounds for the peak storage of a program

Scoped allocations add while live. Sequential phases, alternatives and iterations reuse
storage, so their peaks combine by maximum. An operation's private workspace is accounted
for separately by the maximum over its supported call shapes.

## Main results

* `NLAlib.Ops.stmtPeak_zero_le_peakMono` bounds live allocations by a dimension monomial.
-/
@[expose] public section
namespace NLAlib.Ops

/-- One monomial dominating either operand at bases at least one. -/
def WorkMono.join (x y : WorkMono) : WorkMono := ⟨max x.c y.c, maxExps x.e y.e⟩

private theorem eval_le_join {bs : List ℕ} (hb : ∀ b ∈ bs, 1 ≤ b) (x y : WorkMono) :
    x.eval bs ≤ (x.join y).eval bs ∧ y.eval bs ≤ (x.join y).eval bs := by
  have hx := powProd_le_powProd_maxExps hb x.e y.e
  have hy := powProd_le_powProd_maxExps hb y.e x.e
  rw [maxExps_comm] at hy
  exact ⟨Nat.mul_le_mul (le_max_left ..) hx, Nat.mul_le_mul (le_max_right ..) hy⟩

/-- Static majorant of simultaneously live allocation sizes, in payload bytes. -/
def stmtPeakMono {Op Tst : Type} : Stmt Op Tst → List WorkMono → WorkMono
  | .skip, _ | .abort, _ | .call .., _ => .const 0
  | .seq s t, σ | .ite _ _ _ s t, σ => (stmtPeakMono s σ).join (stmtPeakMono t σ)
  | .whileFuel f _ _ _ s t, σ =>
      let next := σ ++ [f.workMono σ]
      (stmtPeakMono s next).join (stmtPeakMono t next)
  | .bindIdx _ _ b s, σ => stmtPeakMono s (σ ++ [b.workMono σ])
  | .loop b s, σ => stmtPeakMono s (loopSlots σ b)
  | .allocAs fmt len s, σ =>
      ((WorkMono.const fmt.bytes).mul (len.workMono σ)).add (stmtPeakMono s σ)
  | .frame ds args s, σ =>
      stmtPeakMono s (ds.map (IExp.workMono σ) ++ (args.map Operand.off).map (IExp.workMono σ))
  | .note _ s, σ => stmtPeakMono s σ

/-- The allocation peak of each execution is bounded by the evaluated size monomial. -/
theorem stmtPeak_zero_le_peakMono {Op Tst : Type} {bs : List ℕ} (hb : ∀ b ∈ bs, 1 ≤ b)
    (s : Stmt Op Tst) {idx : List ℕ} {σ : List WorkMono} (hσ : SlotsLe bs idx σ) :
    stmtPeak (fun _ _ => 0) s idx ≤ (stmtPeakMono s σ).eval bs := by
  induction s generalizing idx σ with
  | skip | abort => exact Nat.zero_le _
  | call o ds _ _ =>
    cases h : IExp.evalList idx ds <;> simp [stmtPeak, stmtPeakMono, h]
  | seq s t hs ht | ite _ _ _ s t hs ht =>
    exact max_le ((hs hσ).trans (eval_le_join hb _ _).1) ((ht hσ).trans (eval_le_join hb _ _).2)
  | whileFuel f _ _ _ s t hs ht =>
    have b := getD_eval_le_workMono hσ hb f
    apply max_le
    · apply Finset.sup_le
      intro v hv
      exact (hs (slotsLe_append hσ ((Finset.mem_range.mp hv).le.trans b))).trans
        (eval_le_join hb _ _).1
    · apply Finset.sup_le
      intro v hv
      exact (ht (slotsLe_append hσ ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)).trans b))).trans
        (eval_le_join hb _ _).2
  | bindIdx _ _ b s ih =>
    apply Finset.sup_le
    intro v hv
    exact ih (slotsLe_append hσ ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)).trans
      (getD_eval_le_workMono hσ hb b)))
  | loop b s ih =>
    apply Finset.sup_le
    intro v hv
    exact ih (slotsLe_loopSlots hσ hb (Finset.mem_range.mp hv))
  | allocAs fmt len s ih =>
    simp only [stmtPeak, stmtPeakMono]
    apply le_trans _ (WorkMono.add_eval_le_eval_add hb _ _)
    rw [WorkMono.eval_mul, WorkMono.eval_const]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (getD_eval_le_workMono hσ hb len)) (ih hσ)
  | frame ds args s ih =>
    simp only [stmtPeak, stmtPeakMono]
    split
    next d o hd ho =>
      exact ih (List.rel_append (IExp.evalList_le_workMono hσ hb ds hd)
        (IExp.evalList_le_workMono hσ hb _ ho))
    next => exact Nat.zero_le _
  | note _ s ih => exact ih hσ

end NLAlib.Ops
