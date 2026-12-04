/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.RAM.Machine

/-!
# A fixed strided-copy assembly program

The interface uses flat word addresses. Height and both leading dimensions are in data words,
so an interleaved pair occupies two consecutive rows of this word-level view. Code size is
independent of the input dimensions. Outer and inner loop tests, increment and back edges
are ordinary machine instructions. Scratch consists of five address and one data register.

## Main results

* `NLAlib.RAM.StridedCopy.code` is the fixed program.
* `NLAlib.RAM.StridedCopy.instructions` counts every instruction through halt.
-/

@[expose] public section

namespace NLAlib.RAM.StridedCopy

/-- Six input registers and five working address registers. -/
inductive Reg where
  /-- Source base. -/
  | src
  /-- Destination base. -/
  | dst
  /-- Source stride in words. -/
  | srcStride
  /-- Destination stride in words. -/
  | dstStride
  /-- Words per column. -/
  | height
  /-- Number of columns. -/
  | cols
  /-- Constant one. -/
  | one
  /-- Column counter. -/
  | col
  /-- Word counter within a column. -/
  | row
  /-- Source address scratch. -/
  | readPtr
  /-- Destination address scratch. -/
  | writePtr
  deriving DecidableEq, Repr

open Reg

/-- The program expects dimensions and bases in the six input registers. -/
def code : List (Instr Reg Unit) :=
  [.imm one 1, .imm col 0, .branchLT col cols 4, .halt,
   .imm row 0, .branchLT row height 8, .index .add col col one, .jump 2,
   .index .mul readPtr col srcStride, .index .add readPtr readPtr src,
   .index .add readPtr readPtr row, .index .mul writePtr col dstStride,
   .index .add writePtr writePtr dst, .index .add writePtr writePtr row,
   .load () readPtr, .store writePtr (), .index .add row row one, .jump 5]

/-- Layout of both flat views, in word units. -/
structure Layout where
  /-- Source base address. -/
  src : ℕ
  /-- Destination base address. -/
  dst : ℕ
  /-- Source column stride. -/
  srcStride : ℕ
  /-- Destination column stride. -/
  dstStride : ℕ
  /-- Words copied in each column. -/
  height : ℕ
  /-- Number of columns. -/
  cols : ℕ

/-- Source physical address of a component. -/
def Layout.readAt (p : Layout) (j i : ℕ) := j * p.srcStride + p.src + i

/-- Destination physical address of a component. -/
def Layout.writeAt (p : Layout) (j i : ℕ) := j * p.dstStride + p.dst + i

/-- All touched words and the fixed code fit. Intermediate address calculations are
bounded by the final address because the operands are nonnegative. -/
def Layout.Fits (p : Layout) (cap : ℕ) : Prop :=
  18 ≤ cap ∧ ∀ j < p.cols, ∀ i < p.height, p.readAt j i < cap ∧ p.writeAt j i < cap

/-- Count through the terminating halt, for inputs already in the designated registers. -/
def instructions (p : Layout) : ℕ := 4 + p.cols * (5 + 11 * p.height)

/-- Register allocation for the input data. Scratch register contents are unrestricted. -/
structure Inputs {K : Type} {cap : ℕ} (p : Layout) (s : State Reg Unit K cap) : Prop where
  /-- Source base agrees with the layout. -/
  src : (s.addr .src).val = p.src
  /-- Destination base agrees with the layout. -/
  dst : (s.addr .dst).val = p.dst
  /-- Source stride in words agrees with the layout. -/
  srcStride : (s.addr .srcStride).val = p.srcStride
  /-- Destination stride in words agrees with the layout. -/
  dstStride : (s.addr .dstStride).val = p.dstStride
  /-- Words per column agrees with the layout. -/
  height : (s.addr .height).val = p.height
  /-- Number of columns agrees with the layout. -/
  cols : (s.addr .cols).val = p.cols

variable {K : Type} {cap : ℕ} {p : Layout} (M : Arithmetic K)

private theorem word_step {s : State Reg Unit K cap} (fit : p.Fits cap) (h : Inputs p s)
    (pc : s.pc = 5) (unit : (s.addr one).val = 1) {j i : ℕ}
    (col : (s.addr .col).val = j) (row : (s.addr .row).val = i)
    (hj : j < p.cols) (hi : i < p.height) {v : K} (read : s.heap (p.readAt j i) = some v) :
    ∃ t, Steps M code 11 s t ∧ t.pc = 5 ∧ Inputs p t ∧
      (t.addr one).val = 1 ∧ (t.addr .col).val = j ∧ (t.addr .row).val = i + 1 ∧
      t.heap = Function.update s.heap (p.writeAt j i) (some v) := by
  obtain ⟨hc, fits⟩ := fit
  obtain ⟨hx, hy⟩ := fits j hj i hi
  have hheight := (s.addr .height).isLt
  rw [h.height] at hheight
  have ha : j * p.srcStride < cap := by unfold Layout.readAt at hx; omega
  have hb : j * p.srcStride + p.src < cap := by unfold Layout.readAt at hx; omega
  have hc' : j * p.dstStride < cap := by unfold Layout.writeAt at hy; omega
  have hd : j * p.dstStride + p.dst < cap := by unfold Layout.writeAt at hy; omega
  have he : i + 1 < cap := by omega
  unfold Layout.readAt at hx read
  unfold Layout.writeAt at hy ⊢
  apply Exists.intro
  constructor
  · apply steps_of_advance
    simp [advance, step, decode, code, State.setAddr, State.setData, pc, hc, Fin.lt_def, col, row,
      unit, hi, h.height, h.srcStride, h.dstStride, h.src, h.dst, Function.update,
      ha, hb, hc', hd, hx, hy, he, read]
    rfl
  · refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩
    · exact ⟨h.src, h.dst, h.srcStride, h.dstStride, h.height, h.cols⟩
    · exact unit
    · exact col

private theorem enter {s : State Reg Unit K cap} (hc : 18 ≤ cap) (h : Inputs p s)
    (pc : s.pc = 2) (unit : (s.addr one).val = 1) {j : ℕ}
    (col : (s.addr .col).val = j) (hj : j < p.cols) :
    ∃ t, Steps M code 2 s t ∧ t.pc = 5 ∧ Inputs p t ∧ (t.addr one).val = 1 ∧
      (t.addr .col).val = j ∧ (t.addr .row).val = 0 ∧ t.heap = s.heap := by
  have hz : 0 < cap := by omega
  apply Exists.intro
  constructor
  · apply steps_of_advance
    simp [advance, step, decode, code, State.setAddr, pc, hc, Fin.lt_def, col, h.cols, hj, hz]
    rfl
  · exact ⟨rfl, ⟨h.src, h.dst, h.srcStride, h.dstStride, h.height, h.cols⟩, unit, col, rfl, rfl⟩

private theorem leave {s : State Reg Unit K cap} (hc : 18 ≤ cap) (h : Inputs p s)
    (pc : s.pc = 5) (unit : (s.addr one).val = 1) {j : ℕ}
    (col : (s.addr .col).val = j) (row : (s.addr .row).val = p.height) (hj : j < p.cols) :
    ∃ t, Steps M code 3 s t ∧ t.pc = 2 ∧ Inputs p t ∧ (t.addr one).val = 1 ∧
      (t.addr .col).val = j + 1 ∧ t.heap = s.heap := by
  have hb := (s.addr .cols).isLt
  rw [h.cols] at hb
  have hs : j + 1 < cap := by omega
  apply Exists.intro
  constructor
  · apply steps_of_advance
    simp [advance, step, decode, code, State.setAddr, pc, hc, Fin.lt_def, col, row, h.height,
      unit, hs]
    rfl
  · exact ⟨rfl, ⟨h.src, h.dst, h.srcStride, h.dstStride, h.height, h.cols⟩, unit, rfl, rfl⟩

private theorem start {s : State Reg Unit K cap} (hc : 18 ≤ cap) (h : Inputs p s)
    (pc : s.pc = 0) :
    ∃ t, Steps M code 2 s t ∧ t.pc = 2 ∧ Inputs p t ∧ (t.addr one).val = 1 ∧
      (t.addr .col).val = 0 ∧ t.heap = s.heap := by
  have hz : 0 < cap := by omega
  have ho : 1 < cap := by omega
  apply Exists.intro
  constructor
  · apply steps_of_advance
    simp [advance, step, decode, code, State.setAddr, pc, hc, ho, hz]
    rfl
  · exact ⟨rfl, ⟨h.src, h.dst, h.srcStride, h.dstStride, h.height, h.cols⟩, rfl, rfl, rfl⟩

variable (P : ℕ → ℕ → (ℕ → Option K) → Prop)

/-- Invariant obligation for a single load and store. It also proves the load is initialized. -/
def Layout.WordUpdate (p : Layout) (P : ℕ → ℕ → (ℕ → Option K) → Prop) : Prop :=
  ∀ j < p.cols, ∀ i < p.height, ∀ μ, P j i μ → ∃ v, μ (p.readAt j i) = some v ∧
    P j (i + 1) (Function.update μ (p.writeAt j i) (some v))

private theorem rows {s : State Reg Unit K cap} (fit : p.Fits cap) (h : Inputs p s)
    (pc : s.pc = 5) (unit : (s.addr one).val = 1) {j : ℕ}
    (col : (s.addr .col).val = j) (row : (s.addr .row).val = 0) (hj : j < p.cols)
    (update : p.WordUpdate P) (init : P j 0 s.heap) (k : ℕ) (hk : k ≤ p.height) :
    ∃ t, Steps M code (11 * k) s t ∧ t.pc = 5 ∧ Inputs p t ∧ (t.addr one).val = 1 ∧
      (t.addr .col).val = j ∧ (t.addr .row).val = k ∧ P j k t.heap := by
  induction k with
  | zero => exact ⟨s, .nil _, pc, h, unit, col, row, init⟩
  | succ k ih =>
    obtain ⟨t, path, hp, ht, hu, hj', hk', inv⟩ := ih (by omega)
    obtain ⟨v, read, post⟩ := update j hj k (by omega) t.heap inv
    obtain ⟨u, tick, hp', ht', hu', hj'', hk'', heap⟩ :=
      word_step M fit ht hp hu hj' hk' hj (by omega) read
    exact ⟨u, by simpa only [Nat.mul_succ] using path.append tick,
      hp', ht', hu', hj'', hk'', heap ▸ post⟩

private theorem columns {s : State Reg Unit K cap} (fit : p.Fits cap) (h : Inputs p s)
    (pc : s.pc = 2) (unit : (s.addr one).val = 1) (col : (s.addr .col).val = 0)
    (update : p.WordUpdate P) (next : ∀ j < p.cols, ∀ μ, P j p.height μ → P (j + 1) 0 μ)
    (init : P 0 0 s.heap) (k : ℕ) (hk : k ≤ p.cols) :
    ∃ t, Steps M code (k * (5 + 11 * p.height)) s t ∧ t.pc = 2 ∧ Inputs p t ∧
      (t.addr one).val = 1 ∧ (t.addr .col).val = k ∧ P k 0 t.heap := by
  induction k with
  | zero => exact ⟨s, by simpa only [Nat.zero_mul] using Steps.nil (M := M) (code := code) s,
      pc, h, unit, col, init⟩
  | succ k ih =>
    have hj : k < p.cols := by omega
    obtain ⟨t, path, hp, ht, hu, hj', inv⟩ := ih (by omega)
    obtain ⟨u, entry, hp', ht', hu', hcol, hrow, heap⟩ := enter M fit.1 ht hp hu hj' hj
    obtain ⟨v, body, hp'', ht'', hu'', hcol', hrow', post⟩ :=
      rows M P fit ht' hp' hu' hcol hrow hj update (heap ▸ inv) p.height le_rfl
    obtain ⟨z, back, hpz, htz, huz, hcz, heapz⟩ := leave M fit.1 ht'' hp'' hu'' hcol' hrow' hj
    refine ⟨z, ?_, hpz, htz, huz, hcz, heapz ▸ next k hj _ post⟩
    convert ((path.append entry).append body).append back using 1
    rw [Nat.succ_mul]
    omega

/-- Runs the loop under an arbitrary heap invariant. The prefix ends just before halt, so its
length also witnesses exhaustion of a budget one instruction short. -/
theorem reaches_halt {s : State Reg Unit K cap} (fit : p.Fits cap) (h : Inputs p s)
    (pc : s.pc = 0) (update : p.WordUpdate P)
    (next : ∀ j < p.cols, ∀ μ, P j p.height μ → P (j + 1) 0 μ) (init : P 0 0 s.heap) :
    ∃ t, Steps M code (instructions p - 1) s t ∧ step M code t = .halt t ∧ P p.cols 0 t.heap := by
  obtain ⟨u, start', hp, hu, unit, col, heap⟩ := start M fit.1 h pc
  obtain ⟨v, body, hp', hv, _, col', post⟩ :=
    columns M P fit hu hp unit col update next (heap ▸ init) p.cols le_rfl
  let t := { v with pc := 3 }
  have branch : step M code v = .next t := by
    simp [step, decode, code, hp', fit.1, Fin.lt_def, col', hv.cols, t]
  refine ⟨t, ?_, ?_, post⟩
  · have oneStep := Steps.cons branch (Steps.nil t)
    convert (start'.append body).append oneStep using 1
    unfold instructions
    omega
  · simp [step, decode, code, t, fit.1]

/-- Physical addresses outside all selected destination words, including stride padding. -/
def Layout.Outside (p : Layout) (a : ℕ) : Prop :=
  ∀ j < p.cols, ∀ i < p.height, a ≠ p.writeAt j i

private theorem write_before (hld : p.height ≤ p.dstStride) {c k j i : ℕ} (hk : k < p.height)
    (earlier : c < j ∨ c = j ∧ k < i) : p.writeAt c k < p.writeAt j i := by
  unfold Layout.writeAt
  rcases earlier with hc | ⟨rfl, hi⟩
  · have h := Nat.mul_le_mul_right p.dstStride (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at h
    omega
  · omega

/-- A disjoint initialized copy returns the original words, preserves padding and all other
unwritten cells, and exhausts a budget one instruction shorter than its exact cost. -/
theorem run_correct {s : State Reg Unit K cap} (fit : p.Fits cap) (h : Inputs p s)
    (pc : s.pc = 0) (hld : p.height ≤ p.dstStride)
    (apart : ∀ j < p.cols, ∀ i < p.height, p.Outside (p.readAt j i))
    (value : ℕ → ℕ → K) (read : ∀ j < p.cols, ∀ i < p.height,
      s.heap (p.readAt j i) = some (value j i)) :
    ∃ t, run M code (instructions p) s = .done t ∧
      run M code (instructions p - 1) s = .exhausted t ∧
      (∀ j < p.cols, ∀ i < p.height, t.heap (p.writeAt j i) = some (value j i)) ∧
      ∀ a, p.Outside a → t.heap a = s.heap a := by
  let P (j i : ℕ) (μ : ℕ → Option K) :=
    (∀ a, p.Outside a → μ a = s.heap a) ∧
    ∀ c < p.cols, ∀ k < p.height, c < j ∨ c = j ∧ k < i →
      μ (p.writeAt c k) = some (value c k)
  have init : P 0 0 s.heap := ⟨fun _ _ => rfl, fun _ _ _ _ h => by omega⟩
  have update : p.WordUpdate P := by
    intro j hj i hi μ inv
    refine ⟨value j i, (inv.1 _ (apart j hj i hi)).trans (read j hj i hi), ?_, ?_⟩
    · intro a ha
      rw [Function.update_of_ne (ha j hj i hi), inv.1 _ ha]
    · intro c hc k hk hprev
      by_cases same : c = j ∧ k = i
      · obtain ⟨rfl, rfl⟩ := same
        exact Function.update_self ..
      · have earlier : c < j ∨ c = j ∧ k < i := by omega
        rw [Function.update_of_ne (write_before hld hk earlier).ne]
        exact inv.2 c hc k hk earlier
  have next : ∀ j < p.cols, ∀ μ, P j p.height μ → P (j + 1) 0 μ := by
    intro j _ μ inv
    exact ⟨inv.1, fun c hc k hk prev => inv.2 c hc k hk (by omega)⟩
  obtain ⟨t, path, halt, post⟩ := reaches_halt M P fit h pc update next init
  refine ⟨t, ?_, ?_, fun j hj i hi => post.2 j hj i hi (Or.inl hj), post.1⟩
  · have eqn : instructions p = (instructions p - 1) + 1 := by unfold instructions; omega
    rw [eqn, path.run_add, run, halt]
  · simpa only [Nat.add_zero, run] using path.run_add 0

end NLAlib.RAM.StridedCopy
