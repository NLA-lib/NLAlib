/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Blas.CheckedBlockCopy
public import NLAlib.Ops.RAM.StridedCopy

/-!
# From the checked Ops matrix copy to RAM instructions

Buffers are placed in a single addressed data segment. A placement preserves every live cell,
uses a faithful one-word data encoding, separates distinct cells, and fits the machine. Both views
can refer to the same buffer. The copy uses the pair codec, exactly as in the checked Ops routine.

## Main results

* `copy_reduction` relates successful executions on the two memories.
* `instructions_le_copyStridedWork` compares the two cost conventions.
-/

@[expose] public section

namespace NLAlib.RAM.StridedCopy

open NLAlib.Ops

/-- A placement of the live Ops words in the RAM heap. Holes between buffers are allowed. -/
structure Placement {K W : Type} (encode : K ↪ W) (cap : ℕ) (base : ℕ → ℕ) (s : Store K)
    (μ : ℕ → Option W) : Prop where
  /-- Every live buffer fits in the address segment. -/
  fits : ∀ b < s.length, base b + Store.len s b ≤ cap
  /-- Two live words have the same address only when both logical coordinates agree. -/
  unique : ∀ b < s.length, ∀ k < s.len b, ∀ c < s.length, ∀ l < s.len c,
    base b + k = base c + l → b = c ∧ k = l
  /-- The initial memories agree throughout each live buffer. -/
  get : ∀ b < s.length, ∀ k < s.len b, μ (base b + k) = (s.get b k).map encode

/-- Word base of a buffer under consecutive packing in store order. -/
def packedBase {K : Type} (s : Store K) (b : ℕ) := (s.shape.take b).sum

/-- Flat image of the word store, retaining uninitialized words. -/
def packedHeap {K : Type} (s : Store K) (a : ℕ) : Option K := (s.flatten[a]?).join

private theorem packedBase_succ {K : Type} (buf : Buf K) (s : Store K) (b : ℕ) :
    packedBase (buf :: s) (b + 1) = buf.length + packedBase s b := by
  simp [packedBase, Store.shape]

/-- Concatenating the buffers implements a placement whenever their total word count fits. -/
theorem placement_packed {K W : Type} (encode : K ↪ W) {cap : ℕ} (s : Store K)
    (room : s.shape.sum ≤ cap) :
    Placement encode cap (packedBase s) s (fun a => (packedHeap s a).map encode) := by
  induction s generalizing cap with
  | nil => exact ⟨by simp, by simp, by simp⟩
  | cons buf s ih =>
    change buf.length + (Store.shape s).sum ≤ cap at room
    have tail := ih (cap := cap - buf.length) (by omega)
    constructor
    · intro b hb
      cases b with
      | zero => simpa [packedBase, Store.len] using (show buf.length ≤ cap by omega)
      | succ b =>
        have h := tail.fits b (by simpa using hb)
        rw [packedBase_succ]
        change buf.length + packedBase s b + Store.len s b ≤ cap
        omega
    · intro b hb k hk c hc l hl eqn
      cases b <;> cases c
      case zero.zero =>
        exact ⟨rfl, Nat.add_left_cancel eqn⟩
      case zero.succ c =>
        change k < buf.length at hk
        rw [packedBase_succ] at eqn
        change 0 + k = _ at eqn
        omega
      case succ.zero b =>
        change l < buf.length at hl
        rw [packedBase_succ] at eqn
        change _ = 0 + l at eqn
        omega
      case succ.succ b c =>
        rw [packedBase_succ, packedBase_succ] at eqn
        obtain ⟨rfl, rfl⟩ := tail.unique b (by simpa using hb) k hk c (by simpa using hc)
          l hl (by omega)
        exact ⟨rfl, rfl⟩
    · intro b hb k hk
      cases b with
      | zero =>
        change ((buf ++ s.flatten)[0 + k]?).join.map encode = (buf[k]?).join.map encode
        rw [Nat.zero_add, List.getElem?_append_left (show k < buf.length from hk)]
      | succ b =>
        rw [packedBase_succ]
        change ((buf ++ s.flatten)[buf.length + packedBase s b + k]?).join.map encode =
          (Store.get s b k).map encode
        rw [List.getElem?_append_right (by omega)]
        simpa only [packedHeap, Nat.add_assoc, Nat.add_sub_cancel_left] using
          tail.get b (by simpa using hb) k hk

/-- Register arguments for the fixed assembly, measured in individual scalar words. -/
def ofViews (base : ℕ → ℕ) (x y : MatLayout) : Layout :=
  ⟨base x.buf + x.off, base y.buf + y.off, 2 * x.ld, 2 * y.ld, 2 * x.rows, x.cols⟩

/-- The target needs at most twice the instrumented source work, including empty shapes. -/
theorem instructions_le_copyStridedWork (base : ℕ → ℕ) (x y : MatLayout) :
    instructions (ofViews base x y) ≤ 2 * copyStridedWork x.rows x.cols := by
  change 4 + x.cols * (5 + 11 * (2 * x.rows)) ≤ 2 * (2 + x.cols * (3 + 45 * x.rows))
  have h := Nat.mul_le_mul_left x.cols
    (show 5 + 11 * (2 * x.rows) ≤ 2 * (3 + 45 * x.rows) by omega)
  simpa only [Nat.mul_add, Nat.mul_left_comm 2 x.cols, Nat.reduceMul] using Nat.add_le_add_left h 4

private def offset (x : MatLayout) (j k : ℕ) := x.off + 2 * (j * x.ld + k / 2) + k % 2

private theorem addr_eq (base : ℕ → ℕ) (x : MatLayout) (j k : ℕ) :
    j * (2 * x.ld) + (base x.buf + x.off) + k = base x.buf + offset x j k := by
  simp only [offset, Nat.mul_add, Nat.mul_left_comm j 2]
  omega

private theorem mem_offset {K : Type} {x : MatLayout} {j k : ℕ} (hj : j < x.cols)
    (hk : k < 2 * x.rows) :
    (EntryCodec.pair K).rowsFp x (fun _ => x.rows) x.buf (offset x j k) := by
  refine ⟨k / 2, j, Or.inl ⟨hj, show k / 2 < x.rows by omega⟩, rfl, ?_, ?_⟩
  · change x.off + 2 * (j * x.ld + k / 2) ≤ offset x j k
    unfold offset
    omega
  · change offset x j k < x.off + 2 * (j * x.ld + k / 2) + 2
    unfold offset
    omega

private theorem offset_lt {K : Type} {s : Store K} {x : MatLayout} {n j k : ℕ}
    (hx : x.checkWords s n 2 = .ok ()) (hj : j < x.cols) (hk : k < 2 * x.rows) :
    offset x j k < s.len x.buf :=
  lt_of_lt_of_le (x.word_lt_of_checkWords hx (i := k / 2) (z := k % 2) (by omega) hj (by omega))
    (min_le_right ..)

private theorem placement_after {K W : Type} {encode : K ↪ W} {cap : ℕ} {base : ℕ → ℕ}
    {u v : Store K} {μ ν : ℕ → Option W} {x y : MatLayout} {n : ℕ}
    (h : Placement encode cap base u μ) (hy : y.checkWords u n 2 = .ok ())
    (hr : x.rows = y.rows) (hc : x.cols = y.cols)
    (off : u.EqOff ((EntryCodec.pair K).rowsFp y (fun _ => y.rows)) v)
    (frame : ∀ a, (ofViews base x y).Outside a → ν a = μ a)
    (copied : ∀ i < y.rows, ∀ j < y.cols, ∀ z : Fin 2,
      let k := y.off + 2 * (j * y.ld + i) + z
      ν (base y.buf + k) = (v.get y.buf k).map encode) : Placement encode cap base v ν := by
  have bl := Store.length_eq_of_shape off.1
  have lens := Store.len_eq_of_shape off.1
  refine ⟨by simpa only [bl, lens] using h.fits, by simpa only [bl, lens] using h.unique, ?_⟩
  intro b hb w hw
  by_cases inside : (EntryCodec.pair K).rowsFp y (fun _ => y.rows) b w
  · obtain ⟨i, j, ⟨hj, hi⟩ | ⟨_, he⟩, rfl, lo, up⟩ := inside <;> try omega
    change y.off + 2 * (j * y.ld + i) ≤ w at lo
    change w < y.off + 2 * (j * y.ld + i) + 2 at up
    let z : Fin 2 := ⟨w - (y.off + 2 * (j * y.ld + i)), by omega⟩
    have eqn : y.off + 2 * (j * y.ld + i) + z.val = w := by dsimp [z]; omega
    simpa only [eqn] using copied i hi j hj z
  · rw [off.2 b w inside, ← h.get b (bl ▸ hb) w (lens b ▸ hw)]
    apply frame
    intro j hj k hk eqn
    change j < x.cols at hj
    change k < 2 * x.rows at hk
    rw [show (ofViews base x y).writeAt j k = _ from addr_eq base y j k] at eqn
    have by' := ((y.checkWords_eq_ok_iff ..).mp hy).2.2.1
    obtain ⟨rfl, rfl⟩ := h.unique b (bl ▸ hb) w (lens b ▸ hw) y.buf by' _
      (offset_lt hy (hc ▸ hj) (hr ▸ hk)) eqn
    exact inside (mem_offset (hc ▸ hj) (hr ▸ hk))

/-- Both programs return the same component values at every destination word. Each execution
preserves the complement of its destination footprint. The target count starts at routine
entry with six argument registers supplied by the caller. -/
theorem copy_reduction {K W : Type} [Inhabited K] (M : Machine K) (τ : Tape K)
    (encode : K ↪ W) (backend : Arithmetic W) (fmt : StorageFormat) (limits : KernelLimits)
    (x y : MatLayout)
    (m : Mem K) (A : ℕ → ℕ → K × K) (adm : checkCopyStrided fmt limits x y m.store = .ok ())
    (src : m.store.HoldsEntries (EntryCodec.pair K) x A) {cap : ℕ} (base : ℕ → ℕ)
    (s : State Reg Unit W cap) (placed : Placement encode cap base m.store s.heap)
    (codeFits : 18 ≤ cap) (entry : s.pc = 0) (args : Inputs (ofViews base x y) s) :
    ∃ out t, copyStridedChecked M τ fmt limits x y m = .ok out ∧
      run backend code (instructions (ofViews base x y)) s = .done t ∧
      (∀ i < y.rows, ∀ j < y.cols, ∀ z : Fin 2,
        let k := y.off + 2 * (j * y.ld + i) + z
        t.heap (base y.buf + k) = (out.store.get y.buf k).map encode) ∧
      Placement encode cap base out.store t.heap ∧
      m.store.EqOff ((EntryCodec.pair K).rowsFp y (fun _ => y.rows)) out.store ∧
      (∀ a, (ofViews base x y).Outside a → t.heap a = s.heap a) ∧ out.pos = m.pos := by
  obtain ⟨⟨hr, hc⟩, hx, hy, _, _, hsep⟩ := (checkCopyStrided_eq_ok_iff ..).mp adm
  have bx := ((x.checkWords_eq_ok_iff ..).mp hx).2.2.1
  have by' := ((y.checkWords_eq_ok_iff ..).mp hy).2.2.1
  let p := ofViews base x y
  have xr (j k) : p.readAt j k = base x.buf + offset x j k := addr_eq base x j k
  have yw (j k) : p.writeAt j k = base y.buf + offset y j k := addr_eq base y j k
  have fit : p.Fits cap := by
    refine ⟨codeFits, fun j hj k hk => ?_⟩
    change j < x.cols at hj
    change k < 2 * x.rows at hk
    rw [xr, yw]
    exact ⟨lt_of_lt_of_le (Nat.add_lt_add_left (offset_lt hx hj hk) _) (placed.fits _ bx),
      lt_of_lt_of_le (Nat.add_lt_add_left (offset_lt hy (hc ▸ hj) (hr ▸ hk)) _)
        (placed.fits _ by')⟩
  have apart : ∀ j < p.cols, ∀ k < p.height, p.Outside (p.readAt j k) := by
    intro j hj k hk l hl d hd eqn
    change j < x.cols at hj
    change l < x.cols at hl
    change k < 2 * x.rows at hk
    change d < 2 * x.rows at hd
    rw [xr, yw] at eqn
    obtain ⟨hb, ho⟩ := placed.unique _ bx _ (offset_lt hx hj hk) _ by' _
      (offset_lt hy (hc ▸ hl) (hr ▸ hd)) eqn
    exact MatLayout.disj_rowsFp_of_apart (EntryCodec.pair K) hsep _ _
      (mem_offset hj hk) (hb ▸ ho ▸ mem_offset (hc ▸ hl) (hr ▸ hd))
  let value (j k : ℕ) := encode ((EntryCodec.pair K).words (A (k / 2) j)
    ⟨k % 2, Nat.mod_lt k (by omega : 0 < 2)⟩)
  have read : ∀ j < p.cols, ∀ k < p.height, s.heap (p.readAt j k) = some (value j k) := by
    intro j hj k hk
    change k < 2 * x.rows at hk
    rw [xr, placed.get _ bx _ (offset_lt hx hj hk)]
    exact congrArg (Option.map encode) (src (k / 2) (by omega) j hj
      ⟨k % 2, Nat.mod_lt k (by omega : 0 < 2)⟩)
  have ld := ((y.checkWords_eq_ok_iff ..).mp hy).1
  have hld : p.height ≤ p.dstStride := by change 2 * x.rows ≤ 2 * y.ld; omega
  obtain ⟨t, ram, _, copied, frame⟩ := run_correct backend fit args entry hld apart value read
  obtain ⟨out, ops, off, holds, pos⟩ := copyStridedChecked_of_holdsEntries M τ fmt limits x y m A
    adm src
  suffices same : ∀ i < y.rows, ∀ j < y.cols, ∀ z : Fin 2,
      let k := y.off + 2 * (j * y.ld + i) + z
      t.heap (base y.buf + k) = (out.store.get y.buf k).map encode from
    ⟨out, t, ops, ram, same, placement_after placed hy hr hc off frame same, off, frame, pos⟩
  intro i hi j hj z
  have hj' : j < p.cols := show j < x.cols from hc.symm ▸ hj
  have hk : 2 * i + z.val < p.height := by change _ < 2 * x.rows; omega
  have word := copied j hj' (2 * i + z.val) hk
  rw [yw] at word
  have div : (2 * i + z.val) / 2 = i := by omega
  have rem : (2 * i + z.val) % 2 = z.val := by omega
  simpa only [offset, value, div, rem, holds i hi j hj z, Option.map_some] using word

end NLAlib.RAM.StridedCopy
