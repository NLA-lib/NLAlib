/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.SlotWork
public import NLAlib.Eigensolvers.SpectralBisection.Alg
public import NLAlib.Ops.LoopOperationCount
public import NLAlib.Ops.Profiles.DenseWork
public import NLAlib.Ops.Reference.Accounting

/-!
# Instruction costs for spectral bisection reconstruction

After reading the order at a slot, the work polynomial of the instrumented terminal or
reconstruction body depends only on this order. The offsets, level number and root order
drop out. Summing such quadratic polynomials therefore charges the occupied partition.

## Main results

* `NLAlib.SpectralBisection.eval_countPoly_upNode`: reconstruction at a known block order.
* `NLAlib.SpectralBisection.eval_countPoly_bottomResult`: terminal initialization.
* `NLAlib.SpectralBisection.sum_slot_quadratic_le`: aggregation at a fixed depth.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops

local notation "Src" => Stmt DenseOp (CmpTst ⊕ IdxTst)

private theorem up_poly :
    (upNode : Src).instrument.countPoly ((List.range 10).map CountPoly.var) =
      [(40, [3, 3]), (415, []), (48, [3])] := by kernel_rfl

private theorem bottom_poly :
    (bottomResult : Src).instrument.countPoly ((List.range 3).map CountPoly.var) =
      [(12, [0, 0]), (18, [0]), (16, [])] := by kernel_rfl

/-- The reconstruction polynomial at an order-`k` node and arbitrary offsets. -/
theorem eval_countPoly_upNode (n d lo k : ℕ) (offs : List ℕ) (hlen : offs.length = 6) :
    CountPoly.eval ([n, d, lo, k] ++ offs)
      ((upNode : Src).instrument.countPoly ((List.range (4 + offs.length)).map CountPoly.var)) =
      40 * k ^ 2 + 48 * k + 415 := by
  rw [hlen, up_poly]
  simp [CountPoly.eval, CountPoly.monoEval, pow_two]
  ring

/-- The polynomial for writing the identity basis and zero spectrum of a terminal node. -/
theorem eval_countPoly_bottomResult (k : ℕ) (offs : List ℕ) (hlen : offs.length = 2) :
    CountPoly.eval ([k] ++ offs)
      ((bottomResult : Src).instrument.countPoly ((List.range (1 + offs.length)).map
        CountPoly.var)) = 12 * k ^ 2 + 18 * k + 16 := by
  rw [hlen, bottom_poly]
  simp [CountPoly.eval, CountPoly.monoEval, pow_two]
  ring

/-- At a fixed depth, the quadratic and linear parts of a local charge sum at the root
dimension. The constant is charged once per scanned slot, including empty slots. -/
theorem sum_slot_quadratic_le {K : Type} (F : FloatMachine K ℕ ℕ) (n fuel : ℕ)
    (R0 eps beta : K) (ell : ℕ) (A : Matrix (Fin n) (Fin n) (K × K)) (d a b c : ℕ) :
    (∑ lo ∈ Finset.range n,
      let k := (nodeAtSlot F n fuel R0 beta ⟨n, A, R0, eps, ell⟩ d lo).k
      a * k ^ 2 + b * k + c) ≤ a * n ^ 2 + b * n + n * c := by
  have hs := sum_slotWork_le F n fuel R0 eps beta ell A d
    (T := fun k => a * k ^ 2 + b * k)
    (fun i j h => Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
      (Nat.mul_le_mul_left _ h))
    (fun i j => by nlinarith [Nat.zero_le (a*i*j)])
  simpa [Finset.sum_add_distrib] using
    Nat.add_le_add_right hs (n * c)

local notation "Work" => ResourceModel.work (Dense.resources (fun _ _ => 0) (fun _ _ => 0))
local notation "Rs" => ResourceModel DenseOp (CmpTst ⊕ IdxTst)
local notation "State" => Reference.State DenseOp (CmpTst ⊕ IdxTst)

private def selected (s : Src) : Src :=
  match s with
  | .loop _ (.bindIdx _ _ _ b) => b
  | _ => .abort

/-- The statement for one iteration of a slot scan. -/
abbrev slotIteration {Op Tst : Type} (s : Stmt Op Tst) : Stmt Op Tst :=
  match s with
  | .loop _ b => b
  | _ => .abort

private def sizeOperand (sz off lo : ℕ) : Operand :=
  ⟨sz, (.var off + .var 0 * .var 1) + .var lo⟩

private theorem query_weight_le {K : Type} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {R : Rs} {τ : Tape K} {ρ : Env} {s : Src} {a b : State K}
    {sz off lo : ℕ} {xs : List (ℕ × ℕ)} {bound k w : ℕ}
    (hxs : Operand.evalList ρ [sizeOperand sz off lo] = some xs)
    (hn : (.sub (.var 0) (.var lo) : IExp).eval ρ.idx = some bound)
    (hq : I.index (Has.inj IdxTst.toNat) xs a.mem = some k) (hk : k ≤ bound)
    (hpoly : CountPoly.eval (ρ.pushIdx k).idx
      (s.instrument.countPoly ((List.range (ρ.pushIdx k).idx.length).map CountPoly.var)) ≤ w)
    (ha : a.cur ≤ a.peak)
    (hr : Reference.instrumented I R τ
      (.bindIdx (Has.inj IdxTst.toNat) [sizeOperand sz off lo] (.sub (.var 0) (.var lo)) s) ρ a =
        some b) :
    Work b.cost ≤ Work a.cost + (13 + w) := by
  rw [Reference.instrumented_bindIdx I R τ _ _ _ _ _ _ ha hxs hn hq hk] at hr
  have h := evalCounted_weight_le_countPoly
    (Sum.elim (Dense.resources (fun _ _ => 0) (fun _ _ => 0)).operationWork
      (fun (_ : Bookkeeping) _ => 1)) (fun (_ : CmpTst ⊕ IdxTst) _ => 1)
    (fun o _ => by cases o with
                   | inl o => cases o <;> simp [Dense.resources]
                   | inr _ => exact le_rfl) (fun _ _ => le_rfl) hr
  refine (h.trans (Nat.add_le_add_left hpoly _)).trans_eq ?_
  simp [Reference.charge, Reference.operands, Reference.index, Reference.core, sizeOperand,
    ResourceModel.work, Count.one, Count.test, Count.lift_single, Dense.resources, Nat.add_assoc]

private theorem up_selected_poly :
    (selected (upNodes : Src)).instrument.countPoly ((List.range 11).map CountPoly.var) =
      [(40, [10, 10]), (439, []), (48, [10])] := by kernel_rfl

set_option maxRecDepth 8192 in
/-- The up slot scan pays for its size query and the actual selected order. -/
theorem upSlot_operationCount_le_of_exec {K : Type}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {R : Rs} {τ : Tape K}
    {dec : K → ℝ} (hQ : IsToNat dec I) {n d lo k : ℕ} {ua qa ea sz kd kp t : ℕ × ℕ} {w : K}
    {a b : State K} (hSize : a.mem.store.get sz.1 (sz.2 + n * d + lo) = some w)
    (hDecode : dec w = k) (hBound : k ≤ n - lo) (ha : a.cur ≤ a.peak)
    (hr : Reference.instrumented I R τ (slotIteration (upNodes : Src))
      ((Env.frame [n, d] [ua, qa, ea, sz, kd, kp, t]).pushIdx lo) a = some b) :
    Work b.cost ≤ Work a.cost + (40 * k ^ 2 + 48 * k + 452) := by
  have h := query_weight_le (sz := 3) (off := 5) (lo := 9)
    (ρ := (Env.frame [n, d] [ua, qa, ea, sz, kd, kp, t]).pushIdx lo)
    (s := selected (upNodes : Src)) (w := 40 * k ^ 2 + 48 * k + 439)
    rfl rfl (hQ.index_eq_of_decode_nat hSize hDecode) hBound ?_ ha hr
  · omega
  · simp only [Env.idx_pushIdx, Env.idx_frame, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd, up_selected_poly]
    simp [CountPoly.eval, CountPoly.monoEval, pow_two]
    omega

private theorem bottom_selected_poly :
    (selected (bottomLevel : Src)).instrument.countPoly ((List.range 7).map CountPoly.var) =
      [(12, [6, 6]), (18, [6]), (49, [])] := by kernel_rfl

/-- The bottom slot scan pays for its size query and the actual selected order. -/
theorem bottomSlot_operationCount_le_of_exec {K : Type}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {R : Rs} {τ : Tape K}
    {dec : K → ℝ} (hQ : IsToNat dec I) {n d lo k : ℕ} {sz ua ea : ℕ × ℕ} {w : K}
    {a b : State K} (hSize : a.mem.store.get sz.1 (sz.2 + n * d + lo) = some w)
    (hDecode : dec w = k) (hBound : k ≤ n - lo) (ha : a.cur ≤ a.peak)
    (hr : Reference.instrumented I R τ (slotIteration (bottomLevel : Src))
      ((Env.frame [n, d] [sz, ua, ea]).pushIdx lo) a = some b) :
    Work b.cost ≤ Work a.cost + (12 * k ^ 2 + 18 * k + 62) := by
  have h := query_weight_le (sz := 0) (off := 2) (lo := 5)
    (ρ := (Env.frame [n, d] [sz, ua, ea]).pushIdx lo)
    (s := selected (bottomLevel : Src)) (w := 12 * k ^ 2 + 18 * k + 49)
    rfl rfl (hQ.index_eq_of_decode_nat hSize hDecode) hBound ?_ ha hr
  · omega
  · simp only [Env.idx_pushIdx, Env.idx_frame, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd, bottom_selected_poly]
    simp [CountPoly.eval, CountPoly.monoEval, pow_two]
    omega

end NLAlib.SpectralBisection
