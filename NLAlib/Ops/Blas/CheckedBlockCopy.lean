/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Blas.BlockCopy
public import NLAlib.Ops.BoundedIndex
public import NLAlib.Ops.CheckedLayout

/-!
# Bounded execution of the full rectangular complex matrix copy

The inputs use the full-matrix convention of LAPACK ZLACPY. Leading dimensions count
complex entries, offsets count scalar words, and each entry occupies two consecutive words.
The host validates both views before running the existing scalar-copy tree. All store buffers
use the same word format and are placed consecutively starting at byte zero.

## Main results

* `NLAlib.Ops.countedIndicesFit_copyStrided` bounds every evaluated index subexpression.
* `NLAlib.Ops.size_stmtCost_copyStrided` identifies the instrumented instruction count.
* `NLAlib.Ops.copyStridedChecked_of_holdsEntries` gives the result of each admitted copy.
-/

@[expose] public section

namespace NLAlib.Ops

/-- Unit-cost source instructions charged by the instrumented copy tree. -/
def copyStridedWork (rows cols : ℕ) : ℕ := 2 + cols * (3 + 45 * rows)

/-- The full matrix copy issues exactly two scalar calls per complex entry. -/
theorem stmtCost_copyStrided {Op Tst : Type} [Has ScalarOp Op]
    (rows cols srcLd dstLd srcOff dstOff : ℕ) :
    stmtCost (copyStrided (Op := Op) (Tst := Tst)) [rows, cols, srcLd, dstLd, srcOff, dstOff] =
      (cols * rows * 2) • Count.one (Has.inj ScalarOp.copy) [] := by
  simp [copyStrided, stmtCost, stmtCost_unaryMap, IExp.evalList, IExp.eval, mul_smul]

/-- The launch budget includes both components, index expressions, address resolution, frames
and loop control. Zero rows still incur the outer loop's per-column work. -/
theorem size_stmtCost_copyStrided (rows cols srcLd dstLd srcOff dstOff : ℕ) :
    Count.lift (A := ℕ) (fun _ _ => 1)
      (stmtCost (copyStrided (Op := ScalarOp) (Tst := Empty)).instrument
        [rows, cols, srcLd, dstLd, srcOff, dstOff]) = copyStridedWork rows cols := by
  simp [copyStrided, unaryMap, stmtCost, useCost, Stmt.instrument, tally, IExp.evalList,
    IExp.eval, indexBookkeeping, operandBookkeeping, IExp.bookkeeping, Count.one,
    Count.lift_single, copyStridedWork]
  ring

/-- Admission of a full interleaved matrix copy. Validation uses unbounded host arithmetic
and runs before the bounded Ops tree. -/
def checkCopyStrided {K : Type} (fmt : StorageFormat) (limits : KernelLimits) (x y : MatLayout)
    (s : Store K) : Except KernelFault Unit := do
  unless x.rows = y.rows ∧ x.cols = y.cols do throw .layout
  x.checkWords s limits.indexValues 2
  y.checkWords s limits.indexValues 2
  unless s.shape.sum * fmt.bytes ≤ limits.payloadBytes do throw .memory
  unless copyStridedWork x.rows x.cols ≤ limits.instructions do throw .work
  unless x.apart y 2 do throw .overlap

/-- The individual tests guaranteed by admission, including upper bounds for the work and
the entire resident store. -/
theorem checkCopyStrided_eq_ok_iff {K : Type} (fmt : StorageFormat) (limits : KernelLimits)
    (x y : MatLayout) (s : Store K) :
    checkCopyStrided fmt limits x y s = .ok () ↔
      (x.rows = y.rows ∧ x.cols = y.cols) ∧
      x.checkWords s limits.indexValues 2 = .ok () ∧
      y.checkWords s limits.indexValues 2 = .ok () ∧
      s.shape.sum * fmt.bytes ≤ limits.payloadBytes ∧
      copyStridedWork x.rows x.cols ≤ limits.instructions ∧
      x.apart y 2 = true := by
  cases hx : x.checkWords s limits.indexValues 2 <;>
    cases hy : y.checkWords s limits.indexValues 2 <;>
    simp [checkCopyStrided, hx, hy, bind, Except.bind, pure, Except.pure, throw] <;>
    split_ifs <;> simp [*] <;> grind

/-- Admission bounds every intermediate index and resolved handle in the actual Ops tree,
including evaluation of the frame arguments and the two component accesses. -/
theorem countedIndicesFit_copyStrided {K Op Tst : Type} [Has ScalarOp Op] {fmt : StorageFormat}
    {limits : KernelLimits} {x y : MatLayout} {s : Store K}
    (h : checkCopyStrided fmt limits x y s = .ok ()) :
    (copyStrided (Op := Op) (Tst := Tst)).CountedIndicesFit limits.indexValues
      (Env.frame [x.rows, x.cols, x.ld, y.ld] [(x.buf, x.off), (y.buf, y.off)]) := by
  obtain ⟨⟨hr, hc⟩, hx, hy, _⟩ := (checkCopyStrided_eq_ok_iff ..).mp h
  obtain ⟨_, ⟨xb, xo, xr, xc, xd⟩, _, xw⟩ := (x.checkWords_eq_ok_iff ..).mp hx
  obtain ⟨_, ⟨yb, yo, _, _, yd⟩, _, _⟩ := (y.checkWords_eq_ok_iff ..).mp hy
  simp only [copyStrided, unaryMap, Env.frame, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, Stmt.CountedIndicesFit, IExp.FitsUnsigned, IExp.eval, List.length_cons,
    List.length_nil, zero_add, Nat.reduceAdd, Nat.one_lt_ofNat, getElem?_pos,
    List.getElem_cons_succ, List.getElem_cons_zero, Option.some.injEq, exists_eq_left', xc,
    and_self, Option.getD_some, Env.pushIdx, Nat.ofNat_pos, xr, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq, and_true, Operand.FitsUnsigned, forall_eq_or_imp, Order.lt_two_iff,
    zero_le, Nat.reduceLT, Nat.lt_add_one, Std.le_refl, IExp.evalList, Operand.evalList,
    Operand.eval, List.append_assoc, IsEmpty.forall_iff, implies_true, List.getElem?_map,
    Option.map_eq_some_iff, Prod.exists, exists_and_right, exists_eq_right, true_and,
    exists_and_left, ↓existsAndEq, List.length_append, lt_add_iff_pos_left, add_pos_iff,
    or_true, Prod.mk.injEq, Order.lt_add_one_iff]
  intro j hj i hi
  have hw := (xw (by omega) (by omega)).1
  have wx := lt_of_lt_of_le (x.word_lt_of_checkWords hx hi hj (z := 1) (by omega))
    (min_le_left ..)
  have wy := lt_of_lt_of_le (y.word_lt_of_checkWords hy (hr ▸ hi) (hc ▸ hj) (z := 1) (by omega))
    (min_le_left ..)
  refine ⟨hw, ?_, hw, ?_⟩
  · repeat' apply And.intro <;> omega
  · intro z hz
    repeat' apply And.intro <;> omega

/-- Run the existing scalar-copy tree after checking dimensions, live buffers, every reachable
word index, payload bytes, work and aliasing. The same buffer is accepted for disjoint entries.
An empty view has no addressed cells. -/
def copyStridedChecked {K : Type} (M : Machine K) (τ : Tape K) (fmt : StorageFormat)
    (limits : KernelLimits) (x y : MatLayout) (m : Mem K) : Except KernelFault (Mem K) := do
  checkCopyStrided fmt limits x y m.store
  let ρ := Env.frame [x.rows, x.cols, x.ld, y.ld] [(x.buf, x.off), (y.buf, y.off)]
  match eval (Interp.ofFns M.fn : Interp ScalarOp Empty K) τ copyStrided ρ m with
  | some result => return result
  | none => throw .execution

/-- Every admitted copy of initialized entries succeeds. It produces those same entries in
the destination, preserves every word outside the destination entries (including padding)
and preserves the tape position. -/
theorem copyStridedChecked_of_holdsEntries {K : Type} [Inhabited K] (M : Machine K)
    (τ : Tape K) (fmt : StorageFormat) (limits : KernelLimits) (x y : MatLayout) (m : Mem K)
    (A : ℕ → ℕ → K × K) (hadm : checkCopyStrided fmt limits x y m.store = .ok ())
    (hX : m.store.HoldsEntries (EntryCodec.pair K) x A) :
    ∃ m', copyStridedChecked M τ fmt limits x y m = .ok m' ∧
      m.store.EqOff ((EntryCodec.pair K).rowsFp y (fun _ => y.rows)) m'.store ∧
      m'.store.HoldsEntries (EntryCodec.pair K) y A ∧ m'.pos = m.pos := by
  obtain ⟨⟨hr, hc⟩, hx, hy, _, _, hsep⟩ := (checkCopyStrided_eq_ok_iff ..).mp hadm
  have hxl := ((x.checkWords_eq_ok_iff ..).mp hx).2.2.1
  obtain ⟨hld, _, hyl, _⟩ := (y.checkWords_eq_ok_iff ..).mp hy
  have hl : m.Live [(x.buf, x.off), (y.buf, y.off)] := by simp [Mem.Live, hxl, hyl]
  have hroom : ∀ j < x.cols, ∀ i < x.rows, y.off + 2 * (j * y.ld + i) + 2 ≤
      m.store.len y.buf := by
    intro j hj i hi
    have hh := y.word_lt_of_checkWords hy (hr ▸ hi) (hc ▸ hj) (z := 1) (by omega)
    omega
  have hs : Fp.Disj ((EntryCodec.pair K).rowsFp x (fun _ => x.rows))
      ((EntryCodec.pair K).rowsFp y (fun _ => y.rows)) := by
    exact MatLayout.disj_rowsFp_of_apart (EntryCodec.pair K) hsep
  have hw := copyStrided_writes (Op := ScalarOp) (Tst := Empty) (τ := τ)
    (isScalar_ofFns M M.fn (fun _ => rfl)) (m := m) (x := (x.buf, x.off)) (y := (y.buf, y.off))
    (srcLd := x.ld) (dstLd := y.ld) (rows := x.rows) (cols := x.cols) A hl hX
    (hr ▸ (le_max_right 1 y.rows).trans hld) hroom
    (by simpa only [EntryCodec.rowsFp, hr, hc] using hs)
  obtain ⟨m', hrun, hframe, hcopy, hpos⟩ := hw
  refine ⟨m', ?_, ?_, ?_, hpos⟩
  · simp [copyStridedChecked, hadm, hrun, bind, Except.bind, pure, Except.pure]
  · simpa only [hr, hc] using hframe
  · simpa only [hr, hc] using hcopy

end NLAlib.Ops
