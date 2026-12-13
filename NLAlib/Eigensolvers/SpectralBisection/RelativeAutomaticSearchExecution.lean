/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticRequestSearch
public import NLAlib.Ops.Reference.Equivalence
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticSearchAccounting

/-!
# Counted execution of a dyadic request search

A scratch buffer holds a copy of the request and a literal one. Each successful comparison
is followed by one rounded addition. The final comparison returns the loop index.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.request_search_rounds` counts the rounds.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops Ops.Reference

variable {Op Tst : Type} [Has ScalarOp Op] [Has CmpTst Tst]

/-- A word at a constant offset in the request or scratch buffer. -/
def requestCell (buf off : ℕ) : Operand := ⟨buf, .const off⟩

/-- Copy the indicated resident word and put a literal one in the second scratch requestCell. -/
def requestSearchInit (request scratch : ℕ) : Stmt Op Tst :=
  .seq (.call (Has.inj ScalarOp.copy) [] [requestCell request 0] [requestCell scratch 0])
    (.call (Has.inj (ScalarOp.lit 1)) [] [] [requestCell scratch 1])

/-- The operands of the comparison between the running power and one. -/
def requestSearchTest (scratch : ℕ) : List Operand := [requestCell scratch 0, requestCell scratch 1]

/-- The loop body adds the current scratch word to itself. -/
def requestSearchRound (scratch : ℕ) : Stmt Op Tst :=
  .call (Has.inj ScalarOp.add) [] [requestCell scratch 0, requestCell scratch 0]
    [requestCell scratch 0]

/-- The resident store with the search scratch words on top. -/
def scratchMem (m : Mem ℝ) (words : Buf ℝ) : Mem ℝ := ⟨m.store ++ [words], m.pos⟩

/-- Counted state immediately before the next comparison. -/
noncomputable def atRound (M : Machine ℝ) (x : ℝ) (m : Mem ℝ)
    (cost : SearchCharges Op Tst) (live peak i : ℕ) : State Op Tst ℝ :=
  ⟨scratchMem m [some (requestPower M x i), some 1], cost + i • requestRoundCharge, live, peak⟩

private theorem cell_eval {ρ : Env} {k b : ℕ} (h : ρ.buf[k]? = some b) (off : ℕ) :
    (requestCell k off).eval ρ = some (b, off) := by simp [requestCell, Operand.eval, h]

omit [Has CmpTst Tst] in
private theorem scalar_derives {M : Machine ℝ} {I : Interp Op Tst ℝ}
    (s : IsScalar M I) (R : ResourceModel Op Tst) (τ : Tape ℝ) (ρ : Env)
    (a : State Op Tst ℝ) (o : ScalarOp) (ins : List Operand) (out : Operand)
    {xs : List (ℕ × ℕ)} {out' : ℕ × ℕ} (hins : Operand.evalList ρ ins = some xs)
    (hout : out.eval ρ = some out') {vs : List ℝ} {v : ℝ}
    (hreads : xs.mapM (fun z => a.mem.store.get z.1 z.2) = some vs)
    (hroom : out'.2 < a.mem.store.len out'.1) (hvalue : M.eval o vs = some v) :
    Derives I R τ (.call (Has.inj o) [] ins [out]) ρ a
      (called R (Has.inj o) [] (a.mem.upd out' v) (charge (operands (ins ++ [out])) a)) := by
  have live : a.mem.Live (xs ++ [out']) := by
    rw [Mem.live_append]
    exact ⟨live_of_mapM hreads, by simpa using Store.lt_length_of_lt_len hroom⟩
  obtain ⟨hl, hr, hs⟩ := Interp.callS_eq_some_iff.mp
    (s.scalarCall o xs out' τ a.mem vs v live hreads hroom hvalue)
  simpa [dimensions] using Derives.call (I := I) (R := R) (τ := τ)
    (ρ := ρ) (ds := []) (ins := ins) (outs := [out]) (a := a) rfl hins
    (by simp [hout]) hl hr hs

private theorem at_round_step {M : Machine ℝ} {I : Interp Op Tst ℝ} (s : IsScalar M I)
    (R : ResourceModel Op Tst) (w : ∀ o : ScalarOp, R.workspace (Has.inj o) [] = 0)
    (τ : Tape ℝ) {ρ : Env} {k : ℕ} (m : Mem ℝ) (hbuf : ρ.buf[k]? = some m.store.length)
    (x : ℝ) (cost : SearchCharges Op Tst) (live peak : ℕ) (hle : live ≤ peak) (i : ℕ) :
    Derives I R τ (requestSearchRound k) (ρ.pushIdx i)
      (charge (requestTestCharge + dimensions [] + operands (requestSearchTest k) + core .round)
        (atRound M x m cost live peak i)) (atRound M x m cost live peak (i + 1)) := by
  let h := @cell_eval (ρ.pushIdx i) k m.store.length hbuf
  let y := requestPower M x i
  let st := charge
    (requestTestCharge + dimensions [] + operands (requestSearchTest k) + core .round)
    (atRound M x m cost live peak i)
  have hy : st.mem.store.get m.store.length 0 = some y := Store.get_append_top _ _ _
  have hz : 0 < st.mem.store.len m.store.length := by
    change 0 < (m.store ++ [[some y, some 1]]).len m.store.length
    simp
  have call := scalar_derives s R τ (ρ.pushIdx i) st .add
    [requestCell k 0, requestCell k 0] (requestCell k 0)
    (xs := [(m.store.length, 0), (m.store.length, 0)]) (by simp [h]) (h 0)
    (vs := [y, y]) (by simp [List.mapM_cons, hy]) hz rfl
  convert call using 1
  all_goals try rfl
  simp [st, atRound, scratchMem, Mem.upd, Store.upd_append_top, Reference.charge,
    Reference.called, w, hle, requestSearchTest, operands, dimensions, requestCell,
    Reference.index, requestRoundCharge, requestTestCharge, requestAddCharge, requestAddressCharge,
    requestPower,
    succ_nsmul, y, add_assoc]
  ac_rfl

/-- Execute every true comparison and doubling from index $i$ through the first crossing
$j$, charging the stopping comparison. The two scratch words stay at the top of the store. -/
theorem request_search_rounds {M : Machine ℝ} {I : Interp Op Tst ℝ} (s : IsScalar M I)
    (c : IsCmp id I) (R : ResourceModel Op Tst)
    (w : ∀ o : ScalarOp, R.workspace (Has.inj o) [] = 0)
    (τ : Tape ℝ) {ρ : Env} {k : ℕ} (m : Mem ℝ) (hbuf : ρ.buf[k]? = some m.store.length)
    (x : ℝ) (cost : SearchCharges Op Tst) (live peak : ℕ) (hle : live ≤ peak)
    (j : ℕ) (before : ∀ i < j, requestPower M x i < 1) (endTest : 1 ≤ requestPower M x j)
    (i rem : ℕ) (h : i + rem = j) :
    While I R τ (Has.inj CmpTst.lt) [] (requestSearchTest k) (requestSearchRound k) ρ
      (rem + 1) i (atRound M x m cost live peak i) j
      (charge requestTestCharge (atRound M x m cost live peak j)) := by
  induction rem generalizing i with
  | zero =>
    obtain rfl : i = j := by omega
    apply While.stop (d := []) (xs := [(m.store.length, 0), (m.store.length, 1)]) rfl
    · simp [requestSearchTest, cell_eval (ρ := ρ.pushIdx i) hbuf]
    · have ht := c.test_lt (d := []) (m := (atRound M x m cost live peak i).mem)
        (x := (m.store.length, 0)) (y := (m.store.length, 1))
        (a := requestPower M x i) (b := 1) (Store.get_append_top _ _ _)
        (Store.get_append_top _ _ _)
      simpa [not_lt_of_ge endTest] using ht
  | succ rem ih =>
    apply While.step (d := []) (xs := [(m.store.length, 0), (m.store.length, 1)]) rfl
    · simp [requestSearchTest, cell_eval (ρ := ρ.pushIdx i) hbuf]
    · have ht := c.test_lt (d := []) (m := (atRound M x m cost live peak i).mem)
        (x := (m.store.length, 0)) (y := (m.store.length, 1))
        (a := requestPower M x i) (b := 1) (Store.get_append_top _ _ _)
        (Store.get_append_top _ _ _)
      simpa [before i (by omega)] using ht
    · exact at_round_step s R w τ m hbuf x cost live peak hle i
    · exact ih (i + 1) (by omega)

/-- State just after the search initializer, before the loop entry charge. -/
noncomputable def requestInitialized (x : ℝ) (a : State Op Tst ℝ) : State Op Tst ℝ :=
  ⟨scratchMem a.mem [some x, some 1], a.cost + requestSetupCharge, a.cur + 2,
    max a.peak (a.cur + 2)⟩

omit [Has CmpTst Tst] in
/-- Initialize both scratch cells, preserving all resident words and the random tape. -/
theorem request_search_init {M : Machine ℝ} {I : Interp Op Tst ℝ} (s : IsScalar M I)
    (one : M.lit 1 = 1) (R : ResourceModel Op Tst)
    (w : ∀ o : ScalarOp, R.workspace (Has.inj o) [] = 0) (τ : Tape ℝ) (ρ : Env)
    (a : State Op Tst ℝ) {request buf : ℕ} (hreq : ρ.buf[request]? = some buf)
    {x : ℝ} (hx : a.mem.store.get buf 0 = some x) :
    Derives I R τ (requestSearchInit request ρ.buf.length) (ρ.pushBuf a.mem.store.length)
      (charge (core .sequence) (allocated .cell 2 (charge (Reference.index (.const 2)) a)))
      (requestInitialized x a) := by
  let env := ρ.pushBuf a.mem.store.length
  let st := charge (core .sequence) (charge (core .sequence)
    (allocated .cell 2 (charge (Reference.index (.const 2)) a)))
  have hreq' : env.buf[request]? = some buf := by
    change (ρ.buf ++ [a.mem.store.length])[request]? = some buf
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hreq).1, hreq]
  have hk : env.buf[ρ.buf.length]? = some a.mem.store.length := by simp [env]
  have room : 0 < st.mem.store.len a.mem.store.length := by
    change 0 < (a.mem.store ++ [[none, none]]).len a.mem.store.length
    simp
  have get : st.mem.store.get buf 0 = some x :=
    (Store.get_append_of_lt (Store.lt_length_of_get hx) _ _).trans hx
  have cp := scalar_derives s R τ env st .copy [requestCell request 0]
    (requestCell ρ.buf.length 0) (xs := [(buf, 0)])
    (by simp [cell_eval hreq']) (cell_eval hk 0) (vs := [x])
    (by simp [List.mapM_cons, get]) room rfl
  let mid := called R (Has.inj ScalarOp.copy) [] (st.mem.upd (a.mem.store.length, 0) x)
    (charge (operands ([requestCell request 0] ++ [requestCell ρ.buf.length 0])) st)
  have litRoom : 1 < mid.mem.store.len a.mem.store.length := by
    change 1 < ((a.mem.store ++ [[none, none]]).upd a.mem.store.length 0 x).len a.mem.store.length
    simp [Store.upd_append_top]
  have lit := scalar_derives s R τ env mid (.lit 1) [] (requestCell ρ.buf.length 1)
    (xs := []) rfl (cell_eval hk 1) (vs := []) rfl litRoom rfl
  apply Derives.seq cp
  convert lit using 1
  simp [mid, st, requestInitialized, scratchMem, Mem.upd, Store.push, Reference.allocated,
    Store.upd_append_top, Reference.charge, Reference.called, w, requestCell, operands,
    requestSetupCharge, requestAddressCharge, Reference.index, two_nsmul, one,
    add_assoc, StorageFormat.bytes_cell]
  ac_rfl

end NLAlib.SpectralBisection.RelativeAutomatic
