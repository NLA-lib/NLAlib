/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Scalar
public import NLAlib.Eigensolvers.SpectralSubdivision.Work

/-!
# Work of the scalar-linked complex Schur routine

The static cost of one block visit is computed after expanding multiplication, full QR
and right triangular substitution. The descending rank caps yield a cubic bound per level.

## Main results

* `NLAlib.SpectralSubdivision.scalarSchurProgram_work_le`
  bounds the unit work of a completed scalar Schur run.
-/
@[expose] public section
namespace NLAlib.SpectralSubdivision
open Ops
namespace ScalarWork
private abbrev Queries := CmpTst ⊕ IdxTst
private abbrev Tree := Stmt DenseOp Queries
private abbrev w : (ScalarOperation ⊕ Bookkeeping) → List ℕ → ℕ := fun _ _ => 1
private abbrev q : Queries → List ℕ → ℕ := fun _ _ => 1
private abbrev W (s : Tree) := stmtWeightedCost w q (s.link scalarTable).instrument
private abbrev poly (s : Tree) (env) := (s.link scalarTable).instrument.countPoly env
private theorem W_le_poly (s : Tree) {idx x env} (h : BoundedBy x idx env) :
    W s idx ≤ CountPoly.eval x (poly s env) :=
  stmtWeightedCost_le_countPoly (fun _ _ => le_rfl) (fun _ _ => le_rfl) _ h

private def levelBudget (n c : IExp) : IExp :=
  .const 8 + (.const 800 + .const 300 * c) * n + (.const 1800 + .const 2000 * c) * n * n +
    (.const 3000 + .const 3100 * c) * n * n * n

private def levelBound (n c : ℕ) :=
  8 + (800 + 300 * c) * n + (1800 + 2000 * c) * n ^ 2 + (3000 + 3100 * c) * n ^ 3

private def rankBound (n c r : ℕ) :=
  679 + 29 * n + 297 * c + (159 + 62 * c) * r + (698 + 953 * c) * r ^ 2 +
    (1387 + 1502 * c) * r ^ 3

-- A proof-only tree whose structural work pays for one whole level.
private def budgetTree : Tree := .loop (levelBudget (.var 0) (.var 2)) .abort
private def outer := programWith (subdivideWith (levelWith budgetTree))

private theorem self_bounds (xs : List ℕ) :
    BoundedBy xs xs ((List.range xs.length).map CountPoly.var) := by
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i hi _ => ?_⟩
  simp [List.getD_eq_getElem?_getD, hi]

private theorem rank_cost (n axis c r : ℕ) (os : List ℕ) (hlen : os.length = 7) :
    W visitRank ([n, axis, c, r] ++ os) ≤ rankBound n c r := by
  have bound := W_le_poly visitRank (self_bounds ([n, axis, c, r] ++ os))
  have tree : poly visitRank ((List.range 11).map CountPoly.var) =
    [(679, []), (29, [0]), (698, [3, 3]), (159, [3]), (1502, [2, 3, 3, 3]), (62, [2, 3]),
      (953, [2, 3, 3]), (297, [2]), (1387, [3, 3, 3])] := by kernel_rfl
  rw [show ([n, axis, c, r] ++ os).length = 11 by simp [hlen], tree] at bound
  apply bound.trans
  simp only [CountPoly.eval, CountPoly.monoEval, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD, List.map_cons, List.map_nil, List.prod_nil, mul_one,
    List.length_cons, lt_add_iff_pos_left, add_pos_iff, Nat.ofNat_pos, or_true,
    getElem?_pos, List.getElem_cons_zero, Option.getD_some, List.prod_cons,
    Order.lt_add_one_iff, zero_le, List.getElem_cons_succ, Order.lt_two_iff, List.sum_cons,
    List.sum_nil, add_zero]
  unfold rankBound
  ring_nf
  omega

private theorem level_cost_aux (v : Tree) (n a c x y z u f b : ℕ)
    (hv : ∀ r os, os.length = 7 → W v ([n, a, c, r] ++ os) ≤ rankBound n c r) :
    W (visitLevelWith v) [n, a, c, x, y, z, u, f, b] ≤ levelBound n c := by
  have bk : (IExp.var 0 / (IExp.var 9 + IExp.const 1)).bookkeeping =
      [.indexVar, .indexVar, .indexConst, .indexAdd, .indexDiv] := rfl
  have hs := Finset.sum_le_sum (s := Finset.range n) fun i _ =>
    hv (n / (i + 1)) [x, y, z, u, f, b, 0] rfl
  simp only [rankBound, List.cons_append, List.nil_append, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul, ← Finset.mul_sum] at hs
  simp only [W, w, Stmt.link, show (Has.inj IndexOp.copy : DenseOp) = .index .copy from rfl,
    scalarTable, visitLevelWith, Stmt.alloc,
    Stmt.instrument, IExp.bookkeeping, tally, StorageFormat.bytes_cell, List.cons_append,
    List.nil_append, indexBookkeeping, List.flatMap_nil, operandBookkeeping,
    List.flatMap_cons, List.append_nil, bk, stmtWeightedCost, IExp.evalList,
    Option.map_some, Option.getD_some, add_zero, IExp.eval_const, IExp.eval_var,
    List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.ofNat_pos, getElem?_pos,
    List.getElem_cons_zero,
    Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.one_lt_ofNat,
    List.getElem_cons_succ, Nat.reduceLT, IExp.eval_div, IExp.eval_add, Nat.lt_add_one,
    Option.bind_some, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    List.map_cons, List.map_nil, IExp.evalList_cons, Finset.sum_add_distrib, mul_one,
    ge_iff_le]
  simp only [W] at hs
  have hlin : (∑ i ∈ Finset.range n, n / (i + 1)) ≤ n * n := by
    simpa using (Finset.sum_le_sum (s := Finset.range n) fun i _ => Nat.div_le_self n (i + 1))
  have hsq := sum_rank_caps_le n 0
  norm_num only at hsq
  have hcube := sum_rank_caps_le n 1
  norm_num only at hcube
  grw [hs, hlin, hsq, hcube]
  unfold levelBound
  have hn : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  nlinarith only [hn, Nat.zero_le (c * n ^ 2), Nat.zero_le n, Nat.zero_le (n ^ 3),
    Nat.zero_le (c * n ^ 3), Nat.zero_le (n ^ 2), Nat.zero_le (c * n)]

private def Dom (s t : Tree) := ∀ idx, W s idx ≤ W t idx
private theorem dom_refl (s : Tree) : Dom s s := fun _ => le_rfl

private theorem dom_seq {s s' t t' : Tree} (h : Dom s s') (g : Dom t t') :
    Dom (.seq s t) (.seq s' t') := fun idx => Nat.add_le_add_left (Nat.add_le_add (h idx) (g idx)) _

private theorem dom_alloc {s t : Tree} (fmt : StorageFormat) (n : IExp) (h : Dom s t) :
    Dom (.allocAs fmt n s) (.allocAs fmt n t) := by
  intro idx
  simp only [W, Stmt.link, Stmt.instrument, stmtWeightedCost]
  gcongr
  exact h idx

private theorem dom_loop {s t : Tree} (n : IExp) (h : Dom s t) :
    Dom (.loop n s) (.loop n t) := fun _ => Nat.add_le_add_left
      (Finset.sum_le_sum fun _ _ => Nat.add_le_add_left (h _) _) _

private theorem dom_ite {s s' t t' : Tree} (test : Queries) (ds : List IExp)
    (xs : List Operand) (h : Dom s s') (g : Dom t t') :
    Dom (.ite test ds xs s t) (.ite test ds xs s' t') := fun _ =>
  Nat.add_le_add_left (Nat.add_le_add_left (max_le_max (h _) (g _)) _) _

private theorem dom_frame' {s t : Tree} (ds : List IExp) (xs : List Operand)
    (h : ∀ d os : List ℕ, d.length = ds.length → os.length = xs.length →
      W s (d ++ os) ≤ W t (d ++ os)) : Dom (.frame ds xs s) (.frame ds xs t) := by
  intro idx
  apply Nat.add_le_add_left
  simp only [stmtWeightedCost]
  split
  next d os hd ho =>
    exact h _ _ (IExp.length_of_evalList hd) (by simpa using IExp.length_of_evalList ho)
  all_goals exact le_rfl

private theorem dom_frame {s t : Tree} (ds : List IExp) (xs : List Operand) (h : Dom s t) :
    Dom (.frame ds xs s) (.frame ds xs t) := dom_frame' ds xs (fun _ _ _ _ => h _)

private theorem dom_note {s t : Tree} (label : Note) (h : Dom s t) :
    Dom (.note label s) (.note label t) := h

private theorem dom_level_frame (ds : List IExp) (xs : List Operand)
    (hd : ds.length = 3) (hx : xs.length = 6) :
    Dom (.frame ds xs visitLevel) (.frame ds xs budgetTree) := by
  apply dom_frame'
  intro d os hd' hx'
  rw [hd] at hd'
  rw [hx] at hx'
  obtain ⟨n, a, c, rfl⟩ : ∃ n a c, d = [n, a, c] := by
    rcases d with _ | ⟨n, _ | ⟨a, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hd' ⊢
  obtain ⟨x, y, z, u, f, b, rfl⟩ : ∃ x y z u f b, os = [x, y, z, u, f, b] := by
    rcases os with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨f, _ | ⟨b, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hx' ⊢
  apply (level_cost_aux _ n a c x y z u f b (rank_cost n a c)).trans
  simp [W, Stmt.link, budgetTree, levelBudget, Stmt.instrument, stmtWeightedCost, tally,
    IExp.bookkeeping,
    IExp.evalList, IExp.eval, w, levelBound, pow_succ, Nat.mul_assoc]

set_option maxRecDepth 4096 in
private theorem outer_dominates : Dom schurProgram.body outer.body := by
  dsimp only [schurProgram, outer, programWith, subdivide, subdivideWith, subdivideLevel,
    levelWith, Stmt.ifPos, Stmt.ifZero, Stmt.alloc]
  with_reducible
    repeat' first
      | exact dom_refl _
      | exact dom_level_frame _ _ rfl rfl
      | apply dom_note
      | apply dom_seq
      | apply dom_loop
      | apply dom_alloc
      | apply dom_ite
      | apply dom_frame


private theorem static_le (d : Fin 3 → ℕ) :
    W schurProgram.body (Program.environment (b := 5) d).idx ≤
      d 1 * d 2 * (3100 * d 0 ^ 3 + 2000 * d 0 ^ 2 + 300 * d 0) +
      d 1 * (3820 * d 0 ^ 3 + 2059 * d 0 ^ 2 + 849 * d 0 + 428) +
      166 * d 0 ^ 2 + 29 * d 0 + 243 := by
  apply (outer_dominates _).trans
  apply (W_le_poly outer.body (Program.boundedBy_sizeBounds d)).trans
  have tree : poly outer.body (Program.sizeBounds 3 5) =
      [(243, []), (428, [1]), (300, [0, 1, 2]), (2000, [0, 0, 1, 2]), (3100, [0, 0, 0, 1, 2]),
       (2059, [0, 0, 1]), (3820, [0, 0, 0, 1]), (849, [0, 1]), (29, [0]), (166, [0, 0])] := by
    kernel_rfl
  rw [tree]
  exact le_of_eq (by poly_eval [])

end ScalarWork

/-- Unit work of a returning scalar Schur run, including every instruction in the expanded
matrix multiplication, rectangular QR and checked right solve. -/
theorem scalarSchurProgram_work_le {K : Type}
    (R : ResourceModel ScalarOperation ScalarIndex.Queries)
    {I : Interp ScalarOperation ScalarIndex.Queries K} {τ : Tape K}
    {formats : Fin 5 → StorageFormat}
    {d : Fin 3 → ℕ} {m : Mem K} {st}
    (run : exec scalarSchurProgram I R formats τ d m = some st) :
    Count.lift (fun _ _ => 1) st.cost ≤
      d 1 * d 2 * (3100 * d 0 ^ 3 + 2000 * d 0 ^ 2 + 300 * d 0) +
      d 1 * (3820 * d 0 ^ 3 + 2059 * d 0 ^ 2 + 849 * d 0 + 428) +
      166 * d 0 ^ 2 + 29 * d 0 + 243 := by
  unfold exec at run
  split_ifs at run
  obtain ⟨raw, hr, rfl⟩ := Option.map_eq_some_iff.mp run
  have actual := evalCounted_weight_le ScalarWork.w ScalarWork.q hr
  have price : Sum.elim ScalarWork.w ScalarWork.q = (fun _ _ => 1) := by
    funext tag ds
    cases tag <;> rfl
  apply le_trans _ (ScalarWork.static_le d)
  simpa only [price, St.init, map_zero, Nat.zero_add, St.reserveQueries, ScalarWork.W,
    scalarSchurProgram, Program.link] using actual

end NLAlib.SpectralSubdivision
