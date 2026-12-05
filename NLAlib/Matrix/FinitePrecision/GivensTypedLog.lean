/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.GivensReplay
public import NLAlib.Ops.Profiles.ScalarInteger

/-!
# Slotted Givens logs with integer metadata

Each slot of width $w$ has $1+w$ unsigned words (acceptance and planes) and $4w$ scalar
words (the two complex coefficient inputs for each entry). The producer writes the plane
directly from the loop index. The consumer reads acceptance with bound one, reads the
plane with the last legal adjacent pair as its bound, then runs the Givens coefficient and
row or column rotation programs on the stored numerical inputs.

## Main results

* `NLAlib.GivensTypedLog.clear`, `NLAlib.GivensTypedLog.write`, and
  `NLAlib.GivensTypedLog.validate` produce the split log.
* `NLAlib.GivensTypedLog.runReplay` executes a checked row or column replay.
* `NLAlib.GivensTypedLog.read` decodes the entries used by the mathematical rotation product.
-/

@[expose] public section

namespace NLAlib.GivensTypedLog

open Ops
open TypedMemory

local notation "O" => ScalarIndex.Operation
local notation "Q" => ScalarIndex.Queries

/-- Zero the validity and plane words in the unsigned buffer and both complex input pairs
in the scalar buffer using the machine's zero literal. In the standard arithmetic model
the zero coefficient pair gives the identity rotation. -/
def clear : Program O Q 2 2 := ⟨ops% [ns, w] () → (Meta, Pairs) {
  for t < ns * (1 + w) {
    call (Has.inj IndexOp.lit) [0] () → (Meta[t])
  };
  for t < ns * (4 * w) {
    call (Has.inj (ScalarOp.lit 0)) [] () → (Pairs[t])
  }
}⟩

/-- Record a plane and the two complex inputs of its coefficient computation in slot order.
An index outside the slot width fails before any write. The four buffers are the source
pairs, the metadata, and the coefficient inputs. -/
def write : Program O Q 4 4 := ⟨ops% [w, j, i, r] (P, Qw) → (Meta, Pairs) {
  ifZero (w - i) { abort };
  call (Has.inj IndexOp.lit) [r] () → (Meta[j * (1 + w) + 1 + i]);
  call (Has.inj ScalarOp.copy) [] (P) → (Pairs[4 * (j * w + i)]);
  call (Has.inj ScalarOp.copy) [] (P[1]) → (Pairs[4 * (j * w + i) + 1]);
  call (Has.inj ScalarOp.copy) [] (Qw) → (Pairs[4 * (j * w + i) + 2]);
  call (Has.inj ScalarOp.copy) [] (Qw[1]) → (Pairs[4 * (j * w + i) + 3])
}⟩

/-- Mark the slot accepted by writing unsigned one. Rejected slots retain unsigned zero. -/
def validate : Program O Q 2 1 := ⟨ops% [w, j] () → (Meta) {
  call (Has.inj IndexOp.lit) [1] () → (Meta[j * (1 + w)])
}⟩

/-- Initialize the two buffers on the finite machine. -/
def runClear {V : StorageFormat → Type} {bits : ℕ} (P : ScalarInteger.Profile V bits)
    (L : KernelLimits) (τ : Tape (Word V)) (d : Fin 2 → ℕ) (m : Mem (Word V)) :=
  P.run clear ![IntegerMemory.indexFormat bits, P.scalar] L τ d m

/-- Write an entry with two scalar sources, an unsigned plane destination, and a scalar
pair destination. -/
def runWrite {V : StorageFormat → Type} {bits : ℕ} (P : ScalarInteger.Profile V bits)
    (L : KernelLimits) (τ : Tape (Word V)) (d : Fin 4 → ℕ) (m : Mem (Word V)) :=
  P.run write ![P.scalar, P.scalar, IntegerMemory.indexFormat bits, P.scalar] L τ d m

/-- Mark an existing slot accepted on the finite machine. -/
def runValidate {V : StorageFormat → Type} {bits : ℕ} (P : ScalarInteger.Profile V bits)
    (L : KernelLimits) (τ : Tape (Word V)) (d : Fin 2 → ℕ) (m : Mem (Word V)) :=
  P.run validate ![IntegerMemory.indexFormat bits] L τ d m

/-- Recompute both coefficients from the stored input pairs and rotate the selected region.
The four dimension arguments are the original leading dimension, absolute plane, and range. -/
def rotateWith (rot : Stmt O Q) : Stmt O Q :=
    ops% [ld, plane, start, count] (P, Qw, A, Cf, T) → () {
  ifZero (ld - (plane + 1)) { abort };
  run (coefficients (Op := O) (Tst := Q)) [] (P, Qw, Cf, Cf[2]);
  run rot [ld, plane, start, count] (A, Cf, Cf[2], T, A)
}

/-- The plane word is an unsigned operand. The offset `lo` is added by an index instruction
before the recomputed rotation is applied to the matrix. -/
def replayEntry (rot : Stmt O Q) : Stmt O Q :=
    ops% [ld, lo, start, count] (R, P, Qw, A, Cf, T) → () {
  let r ← index (Has.inj IdxTst.toNat) (R) ≤ ld - lo - 2;
  run (rotateWith rot) [ld, lo + r, start, count] (P, Qw, A, Cf, T)
}

/-- Replay the entries of one accepted slot, with views starting at its first plane
and first coefficient pair. -/
def replayEntries (rot : Stmt O Q) : Stmt O Q :=
    ops% [ld, lo, start, count, w] (Planes, Pairs, A, Cf, T) → () {
  for i < w {
    run (replayEntry rot) [ld, lo, start, count]
      (Planes[i], Pairs[4 * i], Pairs[4 * i + 2], A, Cf, T)
  }
}

/-- Decode the validity word with bound one. Exactly one pass through the slot runs when
the word is one, and no entry is read when it is zero. -/
def replaySlot (rot : Stmt O Q) : Stmt O Q :=
    ops% [ld, lo, start, count, w] (Flag, Planes, Pairs, A, Cf, T) → () {
  let active ← index (Has.inj IdxTst.toNat) (Flag) ≤ 1;
  for once < active {
    run (replayEntries rot) [ld, lo, start, count, w] (Planes, Pairs, A, Cf, T)
  }
}

/-- Accepted slots contribute their entries in increasing order. A validity word above one or
a plane beyond the last adjacent pair fails before the numerical rotation. -/
def replayWith (rot : Stmt O Q) : Program O Q 6 3 := ⟨ops% [ld, lo, start, count, ns, w]
    (Meta, Pairs, A) → () {
  let Cf ← alloc 4;
  let T ← alloc 10;
  for j < ns {
    run (replaySlot rot) [ld, lo, start, count, w]
      (Meta[j * (1 + w)], Meta[j * (1 + w) + 1], Pairs[4 * (j * w)], A, Cf, T)
  }
}⟩

/-- Which matrix coordinate the adjacent Givens rotation acts on. -/
inductive Direction where
  /-- Rotate two adjacent rows over the specified range of columns. -/
  | rows
  /-- Rotate two adjacent columns over the specified range of rows. -/
  | columns

/-- The existing Givens kernel for the selected matrix coordinate. -/
def Direction.rotation : Direction → Stmt O Q
  | .rows => rotateRowsOn (Op := O) (Tst := Q)
  | .columns => rotateColumnsOn (Op := O) (Tst := Q)

/-- Read the unsigned metadata and scalar pairs and update the supplied matrix in place. -/
def runReplay {V : StorageFormat → Type} {bits : ℕ} (P : ScalarInteger.Profile V bits)
    (direction : Direction) (L : KernelLimits) (τ : Tape (Word V)) (d : Fin 6 → ℕ)
    (m : Mem (Word V)) :=
  P.run (replayWith direction.rotation) ![IntegerMemory.indexFormat bits, P.scalar, P.scalar]
    L τ d m

/-- Bounded replay returns the same storage and tape cursor as executing the split log's
unsigned selection, coefficient program and matrix rotations. -/
theorem eval_of_runReplay {V : StorageFormat → Type} {bits : ℕ} (P : ScalarInteger.Profile V bits)
    {direction : Direction} {L : KernelLimits} {τ : Tape (Word V)} {d : Fin 6 → ℕ}
    {m : Mem (Word V)} {out} (h : runReplay P direction L τ d m = .ok out) :
    eval P.kernel.machine.abstractInterp
      τ (replayWith direction.rotation).body (Program.environment (b := 3) d) m = some out.mem :=
  TypedMemory.eval_of_run (P.typed_of_run h).2

/-- On an initialized metadata word the actual replay entry selects exactly the unsigned
plane. The coefficient routine and the rotation receive the original scalar buffers. -/
theorem eval_replayEntry {V : StorageFormat → Type} {bits : ℕ} (P : ScalarInteger.Profile V bits)
    (rot : Stmt O Q) (τ : Tape (Word V)) (ld lo start count : ℕ)
    (r p q a c t : ℕ × ℕ) (m : Mem (Word V)) (v : V (IntegerMemory.indexFormat bits))
    (hv : m.store.get r.1 r.2 = some ⟨_, v⟩) (live : m.Live [p, q, a, c, t]) :
    let I := P.kernel.machine.abstractInterp
    let k := IntegerMemory.load P.unsigned v
    eval I τ (replayEntry rot) (Env.frame [ld, lo, start, count] [r, p, q, a, c, t]) m =
      if k ≤ ld - lo - 2 then eval I τ (rotateWith rot)
        (Env.frame [ld, lo + k, start, count] [p, q, a, c, t]) m else none := by
  let I := P.kernel.machine.abstractInterp
  have hk := IntegerMemory.index_of_get (P.scalars.model P.scalar) P.unsigned P.dimensionCast hv
  change (I.index (.inr .toNat) [r] m).bind _ = _
  rw [show I.index (.inr .toNat) [r] m = _ from hk]
  dsimp only [Option.bind_some]
  split
  · change (if m.Live [p, q, a, c, t] then _ else _) = _
    rw [if_pos live]
  · rfl

/-- The unsigned validity word selects zero passes, one pass, or an index fault. In
particular rejected slots can contain uninitialized planes and numerical data. -/
theorem eval_replaySlot {V : StorageFormat → Type} {bits : ℕ} (P : ScalarInteger.Profile V bits)
    (rot : Stmt O Q) (τ : Tape (Word V)) (ld lo start count w : ℕ)
    (flag planes pairs a c t : ℕ × ℕ) (m : Mem (Word V)) (v : V (IntegerMemory.indexFormat bits))
    (hv : m.store.get flag.1 flag.2 = some ⟨_, v⟩) (live : m.Live [planes, pairs, a, c, t]) :
    let I := P.kernel.machine.abstractInterp
    let k := IntegerMemory.load P.unsigned v
    eval I τ (replaySlot rot)
      (Env.frame [ld, lo, start, count, w] [flag, planes, pairs, a, c, t]) m =
      match k with
      | 0 => some m
      | 1 => eval I τ (replayEntries rot)
          (Env.frame [ld, lo, start, count, w] [planes, pairs, a, c, t]) m
      | _ + 2 => none := by
  let I := P.kernel.machine.abstractInterp
  have hk := IntegerMemory.index_of_get (P.scalars.model P.scalar) P.unsigned P.dimensionCast hv
  change (I.index (.inr .toNat) [flag] m).bind _ = _
  rw [show I.index (.inr .toNat) [flag] m = _ from hk]
  cases IntegerMemory.load P.unsigned v with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      change (if m.Live [planes, pairs, a, c, t] then _ else _) = _
      rw [if_pos live]
    | succ k => rfl

/-- An accessor for every metadata word and every scalar word of the two views. -/
structure View where
  /-- Unsigned words, decoded exactly. -/
  metadata : ℕ → ℕ
  /-- Real values of the stored coefficient input words. -/
  scalar : ℕ → ℝ

/-- The mathematical observation of initialized split storage. Uninitialized words are
reported as zero in this total observation. Checked execution fails on an uninitialized read. -/
noncomputable def view {V : StorageFormat → Type} {bits : ℕ} (P : ScalarInteger.Profile V bits)
    (decode : V P.scalar → ℝ) (flags pairs : ℕ × ℕ) (s : Store (Word V)) : View where
  metadata i := (((s.get flags.1 (flags.2 + i)).bind (TypedMemory.read _)).map
    (IntegerMemory.load P.unsigned)).getD 0
  scalar i := (((s.get pairs.1 (pairs.2 + i)).bind (TypedMemory.read _)).map decode).getD 0

/-- Read the accepted slots, plane indices, and complex pairs from the split layout. -/
noncomputable def read (v : View) (ns w : ℕ) : List (Option (List GivensEntry)) :=
  (List.range ns).map fun j =>
    if 0 < v.metadata (j * (1 + w)) then some ((List.range w).map fun i =>
      let k := 4 * (j * w + i)
      (v.metadata (j * (1 + w) + 1 + i), ⟨v.scalar k, v.scalar (k + 1)⟩,
        ⟨v.scalar (k + 2), v.scalar (k + 3)⟩)) else none

/-- The packed and split observations agree when their flag, unsigned plane and four
scalar words agree at each accepted entry. No arithmetic model is assumed. -/
theorem read_eq_slottedLogRead (v : View) (lg : ℕ × ℕ) (s : Store ℝ) (ns w : ℕ)
    (flag : ∀ j < ns, (0 < v.metadata (j * (1 + w))) ↔
      0 < (s.get lg.1 (lg.2 + j * (1 + 5 * w) + 0)).getD 0)
    (entry : ∀ j < ns, 0 < v.metadata (j * (1 + w)) → ∀ i < w,
      let x := fun t => (s.get lg.1 (lg.2 + j * (1 + 5 * w) + t)).getD 0
      v.metadata (j * (1 + w) + 1 + i) = ⌊x (1 + 5 * i + 0)⌋₊ ∧
        ∀ k < 4, v.scalar (4 * (j * w + i) + k) = x (1 + 5 * i + (k + 1))) :
    read v ns w = slottedLogRead lg ns w s := by
  apply List.map_congr_left
  intro j hj
  have h := flag j (List.mem_range.mp hj)
  by_cases ha : 0 < v.metadata (j * (1 + w))
  · simp only [if_pos ha, if_pos (h.mp ha), Option.some.injEq]
    apply List.map_congr_left
    intro i hi
    obtain ⟨hp, hz⟩ := entry j (List.mem_range.mp hj) ha i (List.mem_range.mp hi)
    rw [hp, ← Nat.add_zero (4 * (j * w + i)), hz 0 (by omega)]
    simp only [Nat.add_zero]
    rw [hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]
  · simp only [if_neg ha, if_neg (mt h.mpr ha)]

/-- For a closed log satisfying the packed representation invariant, wordwise agreement
therefore gives the same accepted rotations and padding. -/
theorem slotEntries_eq {v : View} {lg : ℕ × ℕ} {s : Store ℝ} {ns w : ℕ}
    {L : List (Option (List GivensEntry))} (h : HoldsSlottedLog lg ns w L [] s)
    (closed : L.length = ns) (hr : read v ns w = slottedLogRead lg ns w s) :
    slotEntries w (read v ns w) = slotEntries w L := by
  rw [hr, ← h.slotEntries_read closed]

/-- The same Givens product used by the probability theorems is measurable for a split
log whenever the unsigned metadata and scalar observations are measurable coordinatewise. -/
theorem measurable_givensLog_read {X : Type*} [MeasurableSpace X] (v : X → View)
    (hi : ∀ k, Measurable fun x => (v x).metadata k)
    (hs : ∀ k, Measurable fun x => (v x).scalar k) (ns w n : ℕ) :
    Measurable fun x => givensLog n (slotEntries w (read (v x) ns w)) := by
  simp only [slotEntries, read, List.flatMap_map, givensLog_flatMap]
  refine measurable_list_matrix_prod _ fun j _ => ?_
  refine measurable_givensLog_slot (measurableSet_lt measurable_const (hi _)) ?_
  simp only [padEntries, List.length_map, List.length_range, Nat.sub_self, List.replicate_zero,
    List.append_nil, givensLog, List.map_map]
  refine measurable_list_matrix_prod _ fun i _ => ?_
  refine (continuous_star.measurable.comp (measurable_givensAt n)).comp ?_
  refine (hi _).prodMk (Measurable.prodMk ?_ ?_)
  · exact Complex.equivRealProdCLM.symm.continuous.measurable.comp ((hs _).prodMk (hs _))
  · exact Complex.equivRealProdCLM.symm.continuous.measurable.comp ((hs _).prodMk (hs _))

end NLAlib.GivensTypedLog
