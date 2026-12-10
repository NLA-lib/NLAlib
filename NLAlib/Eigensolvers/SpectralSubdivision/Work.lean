/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Alg
public import NLAlib.Ops.CallCost
public import NLAlib.Ops.SelectedWork

/-!
# Cubic work of spectral subdivision

Within each level the largest remaining block of rank $j$ fits in $n/j$ rows.
The sum of the cubes of these caps is at most $2n^3$. The proof charges the native
Ops tree, including every scan and the supplied costs of multiplication and QR.

## Main results

`schurProgram_work_le` bounds a complete execution under classical dense kernel prices.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops
private abbrev Queries := CmpTst ⊕ IdxTst
private abbrev Tree := Stmt DenseOp Queries
private abbrev ChargedOp := DenseOp ⊕ Bookkeeping

private def shapeSum : List IExp → IExp
  | [] => .const 0
  | d :: ds => d + shapeSum ds

private theorem eval_shapeSum {idx ds vs} (h : IExp.evalList idx ds = some vs) :
    (shapeSum ds).eval idx = some vs.sum := by
  induction ds generalizing vs with
  | nil => cases h; rfl
  | cons d ds ih =>
    rw [IExp.evalList_cons, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨vs, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [shapeSum, hv, ih hs]

private def price : ChargedOp → List IExp → IExp
  | .inl (.matrix _), ds => let s := shapeSum ds; s * s * s + .const 1
  | _, _ => .const 1

private def kernelCharge (_ : MatrixOp) (ds : List ℕ) := 1 + ds.sum ^ 3
private abbrev unitModel := Dense.resources kernelCharge (fun _ _ => 0)
private abbrev w := Sum.elim unitModel.operationWork unitModel.coreWork
private abbrev q := unitModel.queryWork
private abbrev W (s : Tree) := stmtWeightedCost w q s.instrument

private theorem price_le (o : ChargedOp) (ds idx) :
    ((IExp.evalList idx ds).map (w o)).getD 0 ≤ ((price o ds).eval idx).getD 0 := by
  cases he : IExp.evalList idx ds with
  | none => exact Nat.zero_le _
  | some vs =>
    cases o with
    | inr k => rfl
    | inl o =>
      cases o with
      | matrix m => simp [price, eval_shapeSum he, w, unitModel, Dense.resources,
          kernelCharge, pow_succ, Nat.add_comm]
      | scalar o => rfl
      | index o => rfl
      | sample o => rfl

private abbrev poly (s : Tree) (env) := (s.instrument.callCostTree price).countPoly env

private theorem W_le_poly (s : Tree) {idx x env} (h : BoundedBy x idx env) :
    W s idx ≤ CountPoly.eval x (poly s env) := by
  exact (stmtWeightedCost_le_callCostTree w q price price_le _ _).trans
    (stmtWeightedCost_le_countPoly (fun _ _ => le_rfl) (fun _ _ => le_rfl) _ h)

private def levelBudget (n c : IExp) : IExp :=
  .const 8 + (.const 572 + .const 117 * c) * n + (.const 632 + .const 978 * c) * n * n +
    (.const 70 + .const 300 * c) * n * n * n

private def levelBound (n c : ℕ) :=
  8 + (572 + 117 * c) * n + (632 + 978 * c) * n ^ 2 + (70 + 300 * c) * n ^ 3

private def rankBound (n c r : ℕ) :=
  541 + 29 * n + 117 * c + (137 + 40 * c) * r + (236 + 469 * c) * r ^ 2 + (35 + 150 * c) * r ^ 3

-- A proof-only tree whose structural work pays for one whole level.
private def budgetTree : Tree := .loop (levelBudget (.var 0) (.var 2)) .abort
private def outer := programWith (subdivideWith (levelWith budgetTree))

private theorem self_bounds (xs : List ℕ) :
    BoundedBy xs xs ((List.range xs.length).map CountPoly.var) := by
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i hi _ => ?_⟩
  simp [List.getD_eq_getElem?_getD, hi]

/-- The dynamic size bound admits the next largest block of a partition of $n$ rows.
The previously selected blocks need only have orders at least that of the current block. -/
theorem le_rankCap (previous : List ℕ) {m n : ℕ}
    (hlargest : ∀ k ∈ previous, m ≤ k) (hroom : previous.sum + m ≤ n) :
    m ≤ n / (previous.length + 1) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  suffices h : m * previous.length ≤ previous.sum by
    simpa [Nat.mul_add] using (Nat.add_le_add_right h m).trans hroom
  clear hroom
  induction previous with
  | nil => simp
  | cons k ks ih =>
    have hk := hlargest k (by simp)
    have hks := ih (fun t ht => hlargest t (List.mem_cons_of_mem _ ht))
    simpa [Nat.mul_add, Nat.add_comm] using Nat.add_le_add hk hks

private theorem rank_cost (n axis c r : ℕ) (os : List ℕ) (hlen : os.length = 7) :
    W visitRank ([n, axis, c, r] ++ os) ≤ rankBound n c r := by
  have bound := W_le_poly visitRank (self_bounds ([n, axis, c, r] ++ os))
  have tree : poly visitRank ((List.range 11).map CountPoly.var) =
    [(541, []), (29, [0]), (236, [3, 3]), (137, [3]), (43, [2, 3, 3, 3]), (15, [2, 3]),
      (97, [2, 3, 3]), (115, [2]), (35, [3, 3, 3])] := by kernel_rfl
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

private theorem sum_caps (n k p : ℕ) :
    (∑ i ∈ Finset.range k, (n / (i + 1)) ^ (p + 2)) * (k + 1) ≤ 2 * n ^ (p + 2) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    let r := n / (k + 1)
    have hr : r * (k + 1) ≤ n := Nat.div_mul_le_self _ _
    have hc := Nat.pow_le_pow_left hr (p + 2)
    have hk : (k + 1) * (k + 2) ≤ 2 * (k + 1) ^ (p + 2) := by
      calc
        _ ≤ 2 * (k + 1) ^ 2 := by ring_nf; omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hstep := Nat.mul_le_mul_left (r ^ (p + 2)) hk
    rw [Nat.mul_pow] at hc
    apply Nat.le_of_mul_le_mul_right (c := k + 1) _ (by omega)
    change (_ + r ^ (p + 2)) * (k + 1 + 1) * (k + 1) ≤ _
    nlinarith only [Nat.mul_le_mul_right (k + 2) ih, hstep, hc]

/-- The sum of powers of the ranked block caps is bounded independently of the number of cuts. -/
theorem sum_rank_caps_le (n p : ℕ) :
    (∑ i ∈ Finset.range n, (n / (i + 1)) ^ (p + 2)) ≤ 2 * n ^ (p + 2) := by
  apply Nat.le_of_mul_le_mul_right (c := n + 1) _ (by omega)
  exact (sum_caps n n p).trans (Nat.mul_le_mul_left _ (by omega))

-- Retain the quadratic slack in the cube sum to pay for the bounded integer scan.
private theorem sum_cubes_add_sq_le (n : ℕ) :
    (∑ i ∈ Finset.range n, (n / (i + 1)) ^ 3) + n ^ 2 ≤ 2 * n ^ 3 := by
  apply Nat.le_of_mul_le_mul_right (c := n + 1) _ (by omega)
  have h := sum_caps n n 1
  have hn : n ^ 2 ≤ n ^ 3 := by
    cases n with
    | zero => decide
    | succ _ => exact Nat.pow_le_pow_right (by omega) (by decide)
  have hroom : n ^ 2 * (n + 1) ≤ 2 * n ^ 3 := calc
    _ = n ^ 3 + n ^ 2 := by ring
    _ ≤ _ := by omega
  rw [Nat.add_mul, Nat.mul_add (2 * n ^ 3), Nat.mul_one]
  exact Nat.add_le_add h hroom

private theorem level_cost_aux (v : Tree) (n a c x y z u f b : ℕ)
    (hv : ∀ r os, os.length = 7 → W v ([n, a, c, r] ++ os) ≤ rankBound n c r) :
    W (visitLevelWith v) [n, a, c, x, y, z, u, f, b] ≤ levelBound n c := by
  have bk : (IExp.var 0 / (IExp.var 9 + IExp.const 1)).bookkeeping =
      [.indexVar, .indexVar, .indexConst, .indexAdd, .indexDiv] := rfl
  have hs := Finset.sum_le_sum (s := Finset.range n) fun i _ =>
    hv (n / (i + 1)) [x, y, z, u, f, b, 0] rfl
  simp only [rankBound, List.cons_append, List.nil_append, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul, ← Finset.mul_sum] at hs
  simp only [W, w, unitModel, Dense.resources, List.map_const', q, visitLevelWith, Stmt.alloc,
    Stmt.instrument, IExp.bookkeeping, tally, StorageFormat.bytes_cell, List.cons_append,
    List.nil_append, indexBookkeeping, List.flatMap_nil, operandBookkeeping,
    List.flatMap_cons, List.append_nil, bk, stmtWeightedCost, Sum.elim_inr, IExp.evalList,
    Option.map_some, Option.getD_some, add_zero, IExp.eval_const, IExp.eval_var,
    List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.ofNat_pos, getElem?_pos,
    List.getElem_cons_zero, Sum.elim_inl, reduceCtorEq, imp_self, implies_true,
    Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.one_lt_ofNat,
    List.getElem_cons_succ, Nat.reduceLT, IExp.eval_div, IExp.eval_add, Nat.lt_add_one,
    Option.bind_some, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    List.map_cons, List.map_nil, IExp.evalList_cons, Finset.sum_add_distrib, mul_one,
    ge_iff_le]
  simp only [W, w, q, unitModel, Dense.resources] at hs
  have hlin : (∑ i ∈ Finset.range n, n / (i + 1)) ≤ n * n := by
    simpa using (Finset.sum_le_sum (s := Finset.range n) fun i _ => Nat.div_le_self n (i + 1))
  have hsq := sum_rank_caps_le n 0
  norm_num only at hsq
  grw [hs, hlin, hsq]
  unfold levelBound
  have hc := Nat.mul_le_mul_left (35 + 150 * c) (sum_cubes_add_sq_le n)
  have hn : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  nlinarith only [hc, hn, Nat.zero_le (c * n ^ 2)]


private def Dom (s t : Tree) := ∀ idx, W s idx ≤ W t idx
private theorem dom_refl (s : Tree) : Dom s s := fun _ => le_rfl

private theorem dom_seq {s s' t t' : Tree} (h : Dom s s') (g : Dom t t') :
    Dom (.seq s t) (.seq s' t') := fun idx => Nat.add_le_add_left (Nat.add_le_add (h idx) (g idx)) _

private theorem dom_alloc {s t : Tree} (fmt : StorageFormat) (n : IExp) (h : Dom s t) :
    Dom (.allocAs fmt n s) (.allocAs fmt n t) := by
  intro idx
  simp only [W, Stmt.instrument, stmtWeightedCost]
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
  simp [W, budgetTree, levelBudget, Stmt.instrument, stmtWeightedCost, tally, IExp.bookkeeping,
    IExp.evalList, IExp.eval, w, unitModel, Dense.resources, q, levelBound, pow_succ, Nat.mul_assoc]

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


/-- Worst-case work at order $n$, depth $L$ and Newton cap $c$, with unit scalar
instructions and classical matrix kernels charged at most one plus the cube of their
largest dimension. The bound is <!-- value SpectralSubdivision.classicalWorkBound n L c -->
$$Lc(300n^3+978n^2+117n)+L(194n^3+708n^2+612n+230)+166n^2+29n+243$$
The independent rational output checker runs after subdivision. -/
def classicalWorkBound (n L c : ℕ) : ℕ :=
  L * c * (300 * n ^ 3 + 978 * n ^ 2 + 117 * n) + L * (194 * n ^ 3 + 708 * n ^ 2 + 612 * n + 230) +
    166 * n ^ 2 + 29 * n + 243

private theorem normalized_work_le {K : Type} (R : ResourceModel DenseOp Queries)
    {I : Interp DenseOp Queries K} {τ : Tape K} {formats : Fin 5 → StorageFormat}
    {d : Fin 3 → ℕ} {m : Mem K} {st : St ChargedOp Queries K}
    (hr : exec schurProgram I R formats τ d m = some st) :
    unitModel.work st.cost ≤ classicalWorkBound (d 0) (d 1) (d 2) := by
  unfold exec at hr
  split_ifs at hr with ht
  obtain ⟨raw, hraw, rfl⟩ := Option.map_eq_some_iff.mp hr
  have actual := evalCounted_weight_le w q hraw
  have hw : unitModel.work (raw.reserveQueries R).cost ≤ W schurProgram.body
      (Program.environment (b := 5) d).idx := by
    simpa only [St.init, map_zero, Nat.zero_add, St.reserveQueries, ResourceModel.work] using actual
  apply (hw.trans (outer_dominates _)).trans
  apply (W_le_poly outer.body (Program.boundedBy_sizeBounds d)).trans
  have tree : poly outer.body (Program.sizeBounds 3 5) =
      [(243, []), (230, [1]), (117, [0, 1, 2]), (978, [0, 0, 1, 2]), (300, [0, 0, 0, 1, 2]),
       (708, [0, 0, 1]), (194, [0, 0, 0, 1]), (612, [0, 1]), (29, [0]), (166, [0, 0])] := by
    kernel_rfl
  rw [tree]
  apply le_of_eq
  poly_eval [classicalWorkBound]

private theorem max_le_sum (ds : List ℕ) : ds.foldr max 0 ≤ ds.sum := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih => simp only [List.foldr_cons, List.sum_cons]; omega

private theorem scaled_work_le (matrixWork workspace : MatrixOp → List ℕ → ℕ)
    (κ : ℕ) (hκ : 1 ≤ κ)
    (hwork : ∀ o ds, matrixWork o ds ≤ κ * (1 + (ds.foldr max 0) ^ 3))
    (cost : Count ChargedOp Queries) :
    (Dense.resources matrixWork workspace).work cost ≤ κ * unitModel.work cost := by
  classical
  induction cost using Finsupp.induction with
  | zero => simp
  | @single_add key x rest _ _ ih =>
    rw [map_add, map_add, Nat.mul_add]
    apply Nat.add_le_add _ ih
    rcases key with ⟨(op | test), ds⟩
    · cases op with
      | inr core => simpa [ResourceModel.work, Count.lift_single, Dense.resources, unitModel,
          smul_eq_mul] using Nat.mul_le_mul_right x hκ
      | inl op =>
        cases op with
        | matrix o =>
          have h := (hwork o ds).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
            (Nat.pow_le_pow_left (max_le_sum ds) 3) 1))
          simpa [ResourceModel.work, Count.lift_single, Dense.resources, unitModel,
            kernelCharge, smul_eq_mul, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
            using Nat.mul_le_mul_left x h
        | _ => simpa [ResourceModel.work, Count.lift_single, Dense.resources, unitModel,
            smul_eq_mul] using Nat.mul_le_mul_right x hκ
    · simpa [ResourceModel.work, Count.lift_single, Dense.resources, unitModel, smul_eq_mul]
        using Nat.mul_le_mul_right x hκ

/-- **Cubic work for the native Schur algorithm.** At order $n$, depth $L$ and Newton
cap $c$, let multiplication and QR cost at most $\kappa(1+k^3)$ at largest dimension
$k$, with $\kappa\ge1$. Every returned execution of $\mathsf{schurProgram}(A,L,c)$
costs at most <!-- value SpectralSubdivision.classicalWorkBound n L c -->
$$\kappa\big[Lc(300n^3+978n^2+117n)+L(194n^3+708n^2+612n+230)+166n^2+29n+243\big].$$
This includes setup, block selection, basis updates and fallback. The bound uses the rank
cap checked by the executable program. No printed source.
Result: spectral-subdivision-cubic-work -/
theorem schurProgram_work_le {K : Type} (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    (matrixWork workspace : MatrixOp → List ℕ → ℕ) (κ : ℕ) (hκ : 1 ≤ κ)
    (hwork : ∀ o ds, matrixWork o ds ≤ κ * (1 + (ds.foldr max 0) ^ 3))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {formats : Fin 5 → StorageFormat}
    {d : Fin 3 → ℕ} {m : Mem K} {st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) K}
    (hr : exec schurProgram I R formats τ d m = some st) :
    (Dense.resources matrixWork workspace).work st.cost ≤
      κ * classicalWorkBound (d 0) (d 1) (d 2) :=
  (scaled_work_le _ _ _ hκ hwork _).trans (Nat.mul_le_mul_left _ (normalized_work_le R hr))

end NLAlib.SpectralSubdivision
