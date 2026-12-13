/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.OperationCount
public import NLAlib.Ops.Logic.WeightedLoop
public import NLAlib.Ops.Reference.Accounting

/-!
# Instruction bounds on instrumented subprograms and loops

A subprogram may start with nonzero offsets and an existing instruction history. The bounds
here charge just the increment, including structural instructions. A loop may use a
different estimate on each iteration, selected by an invariant of the source program.

## Main results

* `NLAlib.Ops.evalCounted_weight_le_countPoly`: the instruction polynomial at local indices.
* `NLAlib.Ops.instrumented_loop_weight_of_writes`: sum the per-round bounds of a source loop.
-/

@[expose] public section

namespace NLAlib.Ops

variable {Op Tst K : Type}

/-- A list of index values is bounded by the corresponding coordinate polynomials. -/
theorem boundedBy_vars (idx : List ℕ) :
    BoundedBy idx idx ((List.range idx.length).map CountPoly.var) := by
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i hi hj => ?_⟩
  simp [List.getD_eq_getElem?_getD, hi]

/-- A successful statement execution adds at most its instruction polynomial evaluated at the
actual indices, including operand offsets, under any weights at most one. -/
theorem evalCounted_weight_le_countPoly
    (op : Op → List ℕ → ℕ) (q : Tst → List ℕ → ℕ)
    (hop : ∀ o d, op o d ≤ 1) (hq : ∀ t d, q t d ≤ 1)
    {I : Interp Op Tst K} {W : Op → List ℕ → ℕ} {τ : Tape K}
    {s : Stmt Op Tst} {ρ : Env} {a b : St Op Tst K}
    (hr : evalCounted I W τ s ρ a = some b) :
    Count.lift (Sum.elim op q) b.cost ≤ Count.lift (Sum.elim op q) a.cost +
      CountPoly.eval ρ.idx (s.countPoly ((List.range ρ.idx.length).map CountPoly.var)) :=
  (evalCounted_weight_le op q hr).trans (Nat.add_le_add_left
    (stmtWeightedCost_le_countPoly hop hq s (boundedBy_vars _)) _)

/-- The source postcondition also holds after execution with structural accounting.
Incoming cost and scratch history are arbitrary. -/
theorem Wp.post_of_instrumented {I : Interp Op Tst K} {τ : Tape K}
    {R : ResourceModel Op Tst} {s : Stmt Op Tst} {ρ : Env} {Q : Mem K → Prop}
    {a b : Reference.State Op Tst K} (h : Wp .total I τ s ρ Q a.mem)
    (hr : Reference.instrumented I R τ s ρ a = some b) : Q b.mem := by
  obtain ⟨m, hm, hQ⟩ := h
  have hrun := run_of_exec hr
  rw [run_instrument, hm] at hrun
  exact Option.some.inj hrun ▸ hQ

/-- A successful instrumented frame enters its operand environment with the exact
address, dimension and frame charges. Liveness follows from the given execution. -/
theorem instrumented_frame_body {I : Interp Op Tst K} {τ : Tape K}
    {R : ResourceModel Op Tst} {ρ : Env} {a b : Reference.State Op Tst K}
    {ds : List IExp} {args : List Operand} {body : Stmt Op Tst}
    {d : List ℕ} {xs : List (ℕ × ℕ)}
    (hd : IExp.evalList ρ.idx ds = some d) (hx : Operand.evalList ρ args = some xs)
    (ha : a.cur ≤ a.peak)
    (hr : Reference.instrumented I R τ (.frame ds args body) ρ a = some b) :
    Reference.instrumented I R τ body (Env.frame d xs) (Reference.charge
      (Reference.dimensions ds + Reference.operands args + Reference.core .frame) a) = some b := by
  have h := run_of_exec hr
  rw [run_instrument] at h
  have hl : a.mem.Live xs := by
    by_contra hn
    simp [eval, hd, hx, hn] at h
  rwa [Reference.instrumented_frame I R τ _ _ _ _ _ ha hd hx hl] at hr

/-- A loop's instrumented execution adds its entry charge, one round instruction per
iteration and the actual round estimates. Source memory invariants supply each estimate. -/
theorem instrumented_loop_weight_of_writes {I : Interp Op Tst K} {τ : Tape K}
    {R : ResourceModel Op Tst} {ρ : Env} {a b : Reference.State Op Tst K}
    {n : IExp} {N : ℕ} {body : Stmt Op Tst}
    (hn : n.eval ρ.idx = some N) (F : ℕ → Fp) (hF : ∀ i < N, F i ≤ F (i + 1))
    (P : ℕ → Mem K → Prop) (h0 : P 0 a.mem)
    (hstep : ∀ i < N, ∀ m', a.mem.store.EqOff (F i) m'.store → P i m' →
      Writes .total I τ body (ρ.pushIdx i) (F (i + 1)) (P (i + 1)) m')
    (weight : Count (Op ⊕ Bookkeeping) Tst →+ ℕ) (w : ℕ → ℕ)
    (hweight : ∀ i < N, ∀ x y : Reference.State Op Tst K,
      a.mem.store.EqOff (F i) x.mem.store → P i x.mem → x.cur ≤ x.peak →
      Reference.instrumented I R τ body (ρ.pushIdx i) x = some y →
        weight y.cost ≤ weight x.cost + w i)
    (ha : a.cur ≤ a.peak) (hr : Reference.instrumented I R τ (.loop n body) ρ a = some b) :
    weight b.cost ≤ weight a.cost + weight (Reference.index n + Reference.core .loop) +
      ∑ i ∈ Finset.range N, (weight (Reference.core .round) + w i) := by
  rw [Reference.instrumented_loop I R τ _ _ _ _ ha hn] at hr
  refine (iter_weight_le_of_invariant_upto
    (s := Reference.charge (Reference.index n + Reference.core .loop) a)
    (P := fun i x => a.mem.store.EqOff (F i) x.mem.store ∧ P i x.mem ∧ x.cur ≤ x.peak)
    (weight := weight) (w := fun i => weight (Reference.core .round) + w i)
    (fun i hi x y hx hxy => ?_) ⟨Store.EqOff.refl _ _, h0, ha⟩ hr).2.trans_eq ?_
  · rw [Reference.eval_after_tally I R τ _ _ _ _ hx.2.2] at hxy
    simp only [Reference.charges_cons, Reference.charges_nil, add_zero] at hxy
    have hw := hweight i hi (Reference.charge (Reference.core .round) x) y hx.1 hx.2.1 hx.2.2 hxy
    have hm := (hstep i hi x.mem hx.1 hx.2.1).post_of_instrumented
      (R := R) (a := Reference.charge (Reference.core .round) x) hxy
    refine ⟨⟨(hx.1.mono (hF i hi)).trans hm.1, hm.2,
      Reference.consistent_of_evalCounted hxy hx.2.2⟩, ?_⟩
    simpa only [Reference.charge, map_add, Nat.add_assoc] using hw
  · simp [Reference.charge]

end NLAlib.Ops
