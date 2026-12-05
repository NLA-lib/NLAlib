/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.ShiftedQR.BlockCopy
public import NLAlib.Ops.BoundedLaunch
public import NLAlib.Ops.BoundedScalar

/-!
# Finite-resource transfers of an active shifted-QR block

The checked entrypoint runs the existing outer frame in each direction. Its index and
instruction checks include the computation of the diagonal-block base, even for an empty copy.

## Main results

* `NLAlib.ShiftedQR.BlockTransfer.run` executes either original transfer tree on checked views.
* `NLAlib.ShiftedQR.BlockTransfer.run_toWork` gives dimension-only budgets for the gather
  and identifies its exact output on the parent matrix and dense work buffer.
-/

@[expose] public section

namespace NLAlib.ShiftedQR

open Ops

/-- Direction of a shifted-QR diagonal-block transfer. -/
inductive BlockTransfer where
  /-- Gather the diagonal block into the dense workspace. -/
  | toWork
  /-- Scatter the dense workspace back into the diagonal block. -/
  | toGlobal
  deriving DecidableEq

/-- Run the selected original scalar tree, with `parent` the parent matrix's base address
and `work` the workspace base address in both directions. Only the touched cells need storage. -/
def BlockTransfer.run {K : Type} (dir : BlockTransfer) (M : Machine K) (τ : Tape K)
    (fmt : StorageFormat) (L : KernelLimits) (n lo d : ℕ) (parent work : ℕ × ℕ)
    (m : Mem K) : Except KernelFault (Mem K) := do
  unless lo + d ≤ n do throw .layout
  let x : MatLayout := ⟨parent.1, parent.2 + 2 * (lo * n + lo), d, d, n⟩
  let y : MatLayout := ⟨work.1, work.2, d, d, d⟩
  unless x.apart y 2 do throw .overlap
  let dims := [n, lo, d]
  match dir with
  | .toWork => copyToWork.runScalarBounded M τ fmt L (Env.frame dims [parent, work]) m
  | .toGlobal => copyToGlobal.runScalarBounded M τ fmt L (Env.frame dims [work, parent]) m

private theorem access_toWork {K : Type} (M : Machine K) (fmt : StorageFormat) (L : KernelLimits)
    (n lo d live gas : ℕ) (hr : lo + d ≤ n)
    (width : max 2 (2 * (n * n + n)) < L.indexValues) (hm : live ≤ L.payloadBytes)
    (hg : 19 + d * (3 + d * 45) ≤ gas) (testLens : Empty → List ℕ → List ℕ) :
    (copyToWork (Op := ScalarOp) (Tst := Empty)).checkAccess (scalarKernelResources M fmt)
      (.ofFns M.fn testLens) L .checked ⟨[n, lo, d, 0, 0], [0, 1]⟩
      [2 * (n * n), 2 * (d * d)] live gas = .ok (gas - (19 + d * (3 + d * 45))) := by
  have ⟨h2, hcap⟩ := max_lt_iff.mp width
  have hN : n < L.indexValues := by omega
  have hlo : lo < L.indexValues := by omega
  have hd : d < L.indexValues := by omega
  have hmul : lo * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
  have hmul' : lo * n < L.indexValues := by omega
  have hbase : 2 * (lo * n + lo) < L.indexValues := by omega
  have hsum : lo * n + lo < L.indexValues := by omega
  have h0 : 0 < L.indexValues := by omega
  have h1 : 1 < L.indexValues := by omega
  simp only [copyToWork, copyStrided, unaryMap, Stmt.checkAccess, bind, Except.bind,
    List.mapM_cons, Bounded.value, IExp.evalUnsigned, Option.filter, List.length_cons,
    List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceLT, getElem?_pos, List.getElem_cons_succ,
    List.getElem_cons_zero, hd, decide_true, ↓reduceIte, Option.elim_some, Nat.ofNat_pos, hN,
    List.mapM_nil, pure, Except.pure, Bounded.args, Order.lt_two_iff, zero_le, h0, h2,
    Nat.one_lt_ofNat, hlo, Option.bind_some, hmul', hsum, hbase, Std.le_refl, h1, Nat.lt_add_one,
    Bounded.charge, indexBookkeeping, List.flatMap_cons, IExp.bookkeeping, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, operandBookkeeping,
    show 17 ≤ gas by omega, Env.frame, List.map_cons, List.map_nil, show 2 ≤ gas - 17 by omega,
    Env.idx_pushIdx, Env.buf_pushIdx, decide_eq_true_eq, List.length_map, lt_add_iff_pos_left,
    Order.lt_add_one_iff, List.getElem?_map, List.length_append, List.getElem?_cons_succ]
  conv_rhs =>
    rw [show gas - (19 + d * (3 + d * 45)) = gas - 17 - 2 - d * (3 + d * 45) by omega]
  apply Bounded.rounds_charge (rate := 3 + d * 45)
  · intro j _ hj g hjg
    simp only [show 1 ≤ g by omega, reduceIte, show 2 ≤ g - 1 by omega]
    conv_rhs => rw [show g - (3 + d * 45) = g - 1 - 2 - d * 45 by omega]
    apply Bounded.rounds_charge (rate := 45)
    · intro i _ hi v hv
      have hgi : lo + i < n := by omega
      have hgj : lo + j < n := by omega
      have hglob := Idx.add_lt_mul hgj hgi
      have haddr : 2 * (lo * n + lo) + 2 * (j * n + i) + 2 ≤ 2 * (n * n) := by
        rw [Nat.add_mul] at hglob
        omega
      have hloc := Idx.add_lt_mul (show j < d by omega) (show i < d by omega)
      have hdd : d * d ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
      have hiw : i < L.indexValues := by omega
      have hjw : j < L.indexValues := by omega
      have hjn : j * n < L.indexValues := by omega
      have hjd : j * d < L.indexValues := by omega
      have hcn : j * n + i < L.indexValues := by omega
      have hcd : j * d + i < L.indexValues := by omega
      have hpn : 2 * (j * n + i) < L.indexValues := by omega
      have hpd : 2 * (j * d + i) < L.indexValues := by omega
      have ha : 2 * (lo * n + lo) + 2 * (j * n + i) < L.indexValues := by omega
      simp only [show 1 ≤ v by omega, ↓reduceIte, hjw, Option.bind_some, hjn, hiw, hcn, hpn, ha,
        Option.elim_some, hjd, hcd, hpd, show 22 ≤ v - 1 by omega, show 2 ≤ v - 1 - 22 by omega,
        List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Order.lt_two_iff, zero_le,
        getElem?_pos, List.getElem_cons_zero, Option.map_some, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, Nat.lt_add_one, List.getElem_cons_succ, Std.le_refl,
        Nat.one_lt_ofNat]
      conv_rhs => rw [show v - 45 = v - 1 - 22 - 2 - 2 * 10 by omega]
      apply Bounded.rounds_charge (rate := 10)
      · intro c _ hc f hf
        have hc' : c < 2 := by omega
        let src := 2 * (lo * n + lo) + 2 * (j * n + i) + c
        let dst := 2 * (j * d + i) + c
        have hs : src + 1 ≤ 2 * (n * n) := by dsimp [src]; omega
        have ht : dst + 1 ≤ 2 * (d * d) := by dsimp [dst]; omega
        have hsw : src + 1 ≤ L.indexValues := by omega
        have htw : dst + 1 ≤ L.indexValues := by omega
        have hsi : src < L.indexValues := by omega
        have hti : dst < L.indexValues := by omega
        dsimp only [src, dst] at hs ht hsw htw hsi hti
        simp [show c < L.indexValues by omega, h0, h1, show 1 ≤ f by omega,
          show 9 ≤ f - 1 by omega, hsi, hti,
          show Has.inj ScalarOp.copy = ScalarOp.copy from rfl,
          Bounded.checkBlocks, OperandExtents.ofFns, Machine.fn, BlockFn.un, hs, ht, hsw, htw,
          scalarKernelResources, hm]
        omega
      · omega
    · omega
  · omega

/-- Packed BGS active-block gather from the global matrix to its dense work buffer.
The extra term in the index limit covers the computed base when an empty view starts just
past the last column. The work bound counts the outer frame, both matrix loops and both
component copies. All words outside the workspace are preserved. -/
theorem BlockTransfer.run_toWork (M : Machine ℝ) (τ : Tape ℝ) (fmt : StorageFormat)
    (L : KernelLimits) {n lo d : ℕ} {m : Mem ℝ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hH : HoldsMatrix (0, 0) H m.store) (hr : lo + d ≤ n + 1)
    (shape : m.store.shape = [2 * ((n + 1) * (n + 1)), 2 * (d * d)])
    (width : max 2 (2 * ((n + 1) * (n + 1) + (n + 1))) < L.indexValues)
    (memory : (2 * ((n + 1) * (n + 1)) + 2 * (d * d)) * fmt.bytes ≤ L.payloadBytes)
    (work : 19 + d * (3 + d * 45) ≤ L.instructions) :
    ∃ out, BlockTransfer.toWork.run M τ fmt L (n + 1) lo d (0, 0) (1, 0) m = .ok out ∧
      m.store.EqOff (Store.inBlock 1 0 (2 * (d * d))) out.store ∧ out.pos = m.pos ∧
      HoldsMatrix (1, 0) (subBlock H (lo, d)) out.store := by
  have length : m.store.length = 2 := by simpa [Store.shape] using congrArg List.length shape
  have room : m.store.len 1 = 2 * (d * d) := by
    have := congrArg (fun sh : List ℕ => (sh[1]?).getD 0) shape
    simpa [Store.shape, Store.len, List.getElem?_map] using this
  have ht : (copyToWork (Op := ScalarOp) (Tst := Empty)).wellTyped
      (scalarKernelResources M fmt) [fmt, fmt] = true := by
    simp [copyToWork, copyStrided, unaryMap, Stmt.wellTyped, scalarKernelResources, Machine.fn,
      BlockFn.un, Operand.formatList, show Has.inj ScalarOp.copy = ScalarOp.copy from rfl]
  have h2 := (max_lt_iff.mp width).1
  have hn : n + 1 < L.indexValues := by have := (max_lt_iff.mp width).2; omega
  have hidx : lo < L.indexValues ∧ d < L.indexValues := by omega
  have ha := access_toWork M fmt L (n + 1) lo d _ L.instructions hr width memory work
  have hadm : (copyToWork (Op := ScalarOp) (Tst := Empty)).checkScalar M fmt L
      (Env.frame [n + 1, lo, d] [(0, 0), (1, 0)]) m = .ok () := by
    simp [Stmt.checkScalar, Env.frame, hn, hidx.1, hidx.2, show 0 < L.indexValues by omega,
      show 1 < L.indexValues by omega, length, ht, shape, memory, ha]
    rfl
  have hw := copyToWork_writes (Op := ScalarOp) (Tst := Empty) (τ := τ) (w := (1, 0))
    (isScalar_ofFns M M.fn fun _ => rfl) (by simp [Mem.Live, length]) hH hr
    (by simp [room] : 0 + 2 * (d * d) ≤ m.store.len 1) (Fp.disj_inBlock_of_ne Nat.zero_ne_one)
  obtain ⟨out, run, post⟩ := Stmt.exists_runScalarBounded_of_wp hadm hw
  exact ⟨out, by simpa [BlockTransfer.run, hr, MatLayout.apart] using run, post⟩

end NLAlib.ShiftedQR
