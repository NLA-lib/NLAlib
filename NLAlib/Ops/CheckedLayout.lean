/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Logic.EntryRows

/-!
# Checked strided views in a finite address space

The view checker accounts for every word of a fixed-width entry, including the final
component of the final column. Bytes are addressed in a packed concatenation of the store's
buffers. Aliasing is decided using actual column intervals.

## Main results

* `NLAlib.Ops.MatLayout.word_lt_of_checkWords` bounds component offsets.
* `NLAlib.Ops.MatLayout.byte_lt_of_checkWords` bounds physical byte addresses.
* `NLAlib.Ops.MatLayout.disj_rowsFp_of_apart` transfers the alias check to logical footprints.
-/

@[expose] public section

namespace NLAlib.Ops

namespace MatLayout

/-- Exclusive end in scalar words, with an empty view occupying no words. -/
def wordEnd (L : MatLayout) (width : ℕ) : ℕ :=
  if L.rows = 0 ∨ L.cols = 0 then L.off
  else L.off + width * ((L.cols - 1) * L.ld + L.rows)

/-- Every component of every visited entry lies below the exclusive end, including on
the final column when the leading dimension includes padding. -/
theorem word_lt_wordEnd (L : MatLayout) {width i j z : ℕ}
    (hi : i < L.rows) (hj : j < L.cols) (hz : z < width) :
    L.off + width * (j * L.ld + i) + z < L.wordEnd width := by
  rw [wordEnd, if_neg (by omega)]
  have hc := Nat.mul_le_mul_right L.ld (show j ≤ L.cols - 1 by omega)
  have hh := Nat.mul_le_mul_left width
    (show j * L.ld + i + 1 ≤ (L.cols - 1) * L.ld + L.rows by omega)
  rw [Nat.mul_succ] at hh
  omega

/-- Scan two ordered sequences of column intervals. Each step drops one column whose end
precedes the other interval, or detects an intersection. -/
def columnsApart (xLen xStep yLen yStep : ℕ) : (nx ny x y : ℕ) → Bool
  | 0, _, _, _ | _, 0, _, _ => true
  | nx + 1, ny + 1, x, y =>
    if x + xLen ≤ y then columnsApart xLen xStep yLen yStep nx (ny + 1) (x + xStep) y
    else if y + yLen ≤ x then columnsApart xLen xStep yLen yStep (nx + 1) ny x (y + yStep)
    else false
termination_by nx ny _ _ => nx + ny

/-- The column scan accepts precisely when every pair of intervals is ordered. -/
theorem columnsApart_eq_true_iff (xl xs yl ys nx ny x y : ℕ) :
    columnsApart xl xs yl ys nx ny x y = true ↔
      ∀ i < nx, ∀ j < ny, x + i * xs + xl ≤ y + j * ys ∨ y + j * ys + yl ≤ x + i * xs := by
  fun_induction columnsApart xl xs yl ys nx ny x y with
  | case1 | case2 => simp
  | case3 nx ny x y h ih =>
    rw [ih]
    constructor
    · intro h' i hi j hj
      cases i with
      | zero => simp only [Nat.zero_mul, Nat.add_zero]; exact Or.inl (by omega)
      | succ i => simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
                    using h' i (by omega) j hj
    · intro h' i hi j hj
      simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        using h' (i + 1) (by omega) j hj
  | case4 nx ny x y _ h ih =>
    rw [ih]
    constructor
    · intro h' i hi j hj
      cases j with
      | zero => simp only [Nat.zero_mul, Nat.add_zero]; exact Or.inr (by omega)
      | succ j => simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
                    using h' i hi j (by omega)
    · intro h' i hi j hj
      simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        using h' i hi (j + 1) (by omega)
  | case5 nx ny x y h₁ h₂ =>
    simp only [Bool.false_eq_true, false_iff]
    intro h
    simpa [h₁, h₂] using h 0 (by omega) 0 (by omega)

/-- Decide disjointness of two strided views, allowing padding of one to contain entries of
the other. Separated spans and distinct buffers take the fast path. -/
def apart (x y : MatLayout) (width : ℕ) : Bool :=
  x.rows = 0 || y.rows = 0 || x.cols = 0 || y.cols = 0 || x.buf != y.buf ||
    x.wordEnd width ≤ y.off || y.wordEnd width ≤ x.off ||
    columnsApart (width * x.rows) (width * x.ld) (width * y.rows) (width * y.ld)
      x.cols y.cols x.off y.off

end MatLayout

/-- Limits for an unsigned index, a uniformly formatted store starting at byte zero, and
the unit-cost instrumented Ops tree. The index bound is exclusive. Both budgets are inclusive. -/
structure KernelLimits where
  /-- Number of distinct index values, including zero. -/
  indexValues : ℕ
  /-- Available bytes of addressable payload across all live buffers. -/
  payloadBytes : ℕ
  /-- Maximum number of unit-cost source instructions. -/
  instructions : ℕ

/-- A rejected checked kernel launch or a failed primitive execution. -/
inductive KernelFault where
  /-- Incompatible logical shapes or an invalid leading dimension. -/
  | layout
  /-- An index, handle or word offset is unrepresentable. -/
  | index
  /-- A buffer is absent or a component is outside its buffer. -/
  | buffer
  /-- The store exceeds the addressable byte budget. -/
  | memory
  /-- The source instruction budget is too small. -/
  | work
  /-- Source and destination entries in the same buffer overlap. -/
  | overlap
  /-- The underlying kernel execution failed. -/
  | execution
  deriving DecidableEq, Repr

/-- Validate a fixed-width view and its index arguments, including the width supplied to a
component loop on a nonempty view. Empty views require live handles but access no cells. -/
def MatLayout.checkWords {K : Type} (L : MatLayout) (s : Store K) (limit width : ℕ) :
    Except KernelFault Unit :=
  if max 1 L.rows > L.ld then .error .layout
  else if ¬(L.buf < limit ∧ L.off < limit ∧ L.rows < limit ∧ L.cols < limit ∧ L.ld < limit) then
    .error .index
  else if L.buf ≥ s.length then .error .buffer
  else if L.rows = 0 ∨ L.cols = 0 then .ok ()
  else if width ≥ limit ∨ L.wordEnd width > limit then .error .index
  else if L.wordEnd width > s.len L.buf then .error .buffer
  else .ok ()

/-- Successful validation characterizes the scalar arguments and the highest accessed word.
The end and width checks are needed precisely when the matrix is nonempty. -/
theorem MatLayout.checkWords_eq_ok_iff {K : Type} (L : MatLayout) (s : Store K)
    (limit width : ℕ) :
    L.checkWords s limit width = .ok () ↔
      max 1 L.rows ≤ L.ld ∧
      (L.buf < limit ∧ L.off < limit ∧ L.rows < limit ∧ L.cols < limit ∧ L.ld < limit) ∧
      L.buf < s.length ∧ (0 < L.rows → 0 < L.cols →
        width < limit ∧ L.wordEnd width ≤ limit ∧ L.wordEnd width ≤ s.len L.buf) := by
  unfold checkWords
  repeat' split
  all_goals simp [*] <;> omega

/-- The successful view check covers the physical word of every component and the complete
buffer range, even when the word immediately after the view is unrepresentable. -/
theorem MatLayout.word_lt_of_checkWords {K : Type} {L : MatLayout} {s : Store K}
    {limit width i j z : ℕ} (h : L.checkWords s limit width = .ok ())
    (hi : i < L.rows) (hj : j < L.cols) (hz : z < width) :
    L.off + width * (j * L.ld + i) + z < min limit (s.len L.buf) := by
  obtain ⟨_, hlim, hbuf⟩ := ((L.checkWords_eq_ok_iff ..).mp h).2.2.2 (by omega) (by omega)
  exact lt_of_lt_of_le (L.word_lt_wordEnd hi hj hz) (le_min hlim hbuf)

private theorem prefix_add_len_le {K : Type} (s : Store K) (b : ℕ) :
    (s.shape.take b).sum + s.len b ≤ s.shape.sum := by
  induction s generalizing b with
  | nil => simp [Store.shape, Store.len]
  | cons a s ih =>
    cases b with
    | zero => simp [Store.shape, Store.len]
    | succ b => simpa [Store.shape, Store.len, Nat.add_assoc] using
                  Nat.add_le_add_left (ih b) a.length

/-- In the concatenation of the store's buffers, every byte of an accepted component lies
inside the caller's payload address budget, including the last byte of a multi-byte word. -/
theorem MatLayout.byte_lt_of_checkWords {K : Type} {L : MatLayout} {s : Store K}
    {limit width budget i j z byte : ℕ} {fmt : StorageFormat}
    (h : L.checkWords s limit width = .ok ()) (hm : s.shape.sum * fmt.bytes ≤ budget)
    (hi : i < L.rows) (hj : j < L.cols) (hz : z < width) (hb : byte < fmt.bytes) :
    ((s.shape.take L.buf).sum + (L.off + width * (j * L.ld + i) + z)) * fmt.bytes + byte <
      budget := by
  have hw := lt_of_lt_of_le (L.word_lt_of_checkWords h hi hj hz) (min_le_right ..)
  have hp := prefix_add_len_le s L.buf
  have he := Nat.mul_le_mul_right fmt.bytes
    (show (s.shape.take L.buf).sum + (L.off + width * (j * L.ld + i) + z) + 1 ≤
      s.shape.sum by omega)
  rw [Nat.succ_mul] at he
  omega

private theorem bounds_of_mem_rowsFp {K E : Type} (C : EntryCodec K E) (L : MatLayout)
    {b w : ℕ} (h : C.rowsFp L (fun _ => L.rows) b w) :
    b = L.buf ∧ L.off ≤ w ∧ w < L.wordEnd C.width ∧ 0 < L.rows ∧ 0 < L.cols := by
  obtain ⟨i, j, ⟨hj, hi⟩ | ⟨_, he⟩, hb, hlo, hhi⟩ := h
  · change i < L.rows at hi
    change L.off + C.width * (j * L.ld + i) ≤ w at hlo
    change w < L.off + C.width * (j * L.ld + i) + C.width at hhi
    have hp := C.width_pos
    have he := L.word_lt_wordEnd hi hj (show C.width - 1 < C.width by omega)
    exact ⟨hb, by omega, by omega, by omega, by omega⟩
  · omega

/-- Successful separation guarantees disjoint entry footprints even when a column of one
view uses only padding of the other. -/
theorem MatLayout.disj_rowsFp_of_apart {K E : Type} (C : EntryCodec K E) {x y : MatLayout}
    (hsep : x.apart y C.width = true) :
    Fp.Disj (C.rowsFp x (fun _ => x.rows)) (C.rowsFp y (fun _ => y.rows)) := by
  intro b w ha hb
  have ha' := bounds_of_mem_rowsFp _ _ ha
  have hb' := bounds_of_mem_rowsFp _ _ hb
  change b = x.buf ∧ x.off ≤ w ∧ w < x.wordEnd C.width ∧ _ at ha'
  change b = y.buf ∧ y.off ≤ w ∧ w < y.wordEnd C.width ∧ _ at hb'
  simp only [MatLayout.apart, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
    MatLayout.columnsApart_eq_true_iff] at hsep
  obtain ⟨i, j, ⟨hj, hi⟩ | ⟨_, he⟩, _, hlo, hhi⟩ := ha <;> try omega
  obtain ⟨k, l, ⟨hl, hk⟩ | ⟨_, he⟩, _, glo, ghi⟩ := hb <;> try omega
  change i < x.rows at hi
  change k < y.rows at hk
  change x.off + C.width * (j * x.ld + i) ≤ w at hlo
  change w < x.off + C.width * (j * x.ld + i) + C.width at hhi
  change y.off + C.width * (l * y.ld + k) ≤ w at glo
  change w < y.off + C.width * (l * y.ld + k) + C.width at ghi
  rcases hsep with hsep | sep
  · omega
  · have hh := sep j hj l hl
    have hix := Nat.mul_le_mul_left C.width (show i + 1 ≤ x.rows by omega)
    have hky := Nat.mul_le_mul_left C.width (show k + 1 ≤ y.rows by omega)
    rw [Nat.mul_succ] at hix hky
    rw [Nat.mul_left_comm j C.width x.ld, Nat.mul_left_comm l C.width y.ld] at hh
    simp only [Nat.mul_add] at hlo hhi glo ghi
    omega

end NLAlib.Ops
