/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Blocks
public import NLAlib.Ops.SelectedWork

/-!
# Decoding word representations through program execution

A word map preserves empty cells, buffer lengths and the tape position. Agreement of
primitive calls and queries on successful inputs transports a complete successful evaluation,
including data-dependent control, aliasing and scoped allocations.

## Main results

* `NLAlib.Ops.Interp.MapsWords.eval` sends a successful evaluation to the same evaluation
  on the decoded memory.
-/

@[expose] public section

namespace NLAlib.Ops

variable {K V Op Tst : Type}

/-- Decode each initialized cell and retain the cursor and all buffer capacities. -/
def Mem.mapWords (f : K → V) (m : Mem K) : Mem V :=
  ⟨m.store.map (List.map (Option.map f)), m.pos⟩

/-- Decode the samples from each stream at the same cursor positions. -/
def Tape.mapWords (f : K → V) (τ : Tape K) : Tape V := fun i s => f (τ i s)

private theorem get_mapWords (f : K → V) (m : Mem K) (b i : ℕ) :
    (m.mapWords f).store.get b i = (m.store.get b i).map f := by
  simp only [Mem.mapWords, Store.get, List.getElem?_map]
  cases h : m.store[b]? with
  | none => rfl
  | some buf =>
    simp only [Option.map_some, Option.bind_some, List.getElem?_map]
    cases buf[i]? with | none => rfl | some v => cases v <;> rfl

private theorem readBlock_map (f : K → V) (m : Mem K) (b i n : ℕ) :
    (m.mapWords f).store.readBlock b i n = (m.store.readBlock b i n).map (List.map f) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [Store.readBlock, get_mapWords, ih]
    cases m.store.get b i <;> cases m.store.readBlock b (i + 1) n <;> rfl

/-- Reading any list of blocks after decoding maps exactly the words originally read. -/
theorem Mem.readBlocks_mapWords (f : K → V) (m : Mem K) (xs : List (ℕ × ℕ)) (ns : List ℕ) :
    (m.mapWords f).readBlocks xs ns = (m.readBlocks xs ns).map (List.map (List.map f)) := by
  induction xs generalizing ns with
  | nil => cases ns <;> rfl
  | cons x xs ih =>
    cases ns with
    | nil => rfl
    | cons n ns =>
      simp only [readBlocks, readBlock_map, ih]
      cases m.store.readBlock x.1 x.2 n <;> cases m.readBlocks xs ns <;> rfl

private theorem map_upd (f : K → V) (s : Store K) (b i : ℕ) (v : K) :
    (s.upd b i v).map (List.map (Option.map f)) =
      Store.upd (s.map (List.map (Option.map f))) b i (f v) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, Store.getElem?_upd]
  cases s[j]? <;> by_cases h : b = j <;> simp [h, List.map_set]

private theorem map_updBlock (f : K → V) (s : Store K) (b i : ℕ) (xs : List K) :
    (s.updBlock b i xs).map (List.map (Option.map f)) =
      Store.updBlock (s.map (List.map (Option.map f))) b i (xs.map f) := by
  induction xs generalizing s i with
  | nil => rfl
  | cons x xs ih => simp [Store.updBlock, ih, map_upd]

private theorem map_updBlocks (f : K → V) (m : Mem K) (xs : List (ℕ × ℕ)) (ys : List (List K)) :
    (m.updBlocks xs ys).mapWords f = (m.mapWords f).updBlocks xs (ys.map (List.map f)) := by
  induction xs generalizing m ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons, Mem.updBlocks_cons, ih]
      congr 1
      simp [Mem.mapWords, Mem.updBlock, map_updBlock]

/-- Mapping stored words preserves the room available for each block of a routine. -/
theorem Mem.room_mapWords (f : K → V) (m : Mem K) (xs : List (ℕ × ℕ)) (ns : List ℕ)
    (hr : m.Room xs ns) : (m.mapWords f).Room xs ns := by
  induction xs generalizing ns with
  | nil => cases ns <;> exact hr
  | cons x xs ih =>
    cases ns with
    | nil => exact hr
    | cons n ns =>
      refine ⟨?_, ih _ hr.2⟩
      have hl : (m.mapWords f).store.len x.1 = m.store.len x.1 := by
        simp [Mem.mapWords, Store.len, List.getElem?_map, Function.comp_def]
      simpa [hl] using hr.1

/-- A local agreement of block functions lifts through memory addressing, writes, aliasing
and sampling. The source and reference have matching extents and tape consumption. -/
theorem BlockFn.apply_mapWords {F : BlockFn K} {G : BlockFn V} (f : K → V)
    (hnd : F.nd = G.nd) (hstream : F.stream = G.stream) (hwin : F.win = G.win)
    (hi : F.inLens = G.inLens) (ho : F.outLens = G.outLens)
    (hf : ∀ d samples xs ys, F.fn d samples xs = some ys →
      G.fn d (samples.map f) (xs.map (List.map f)) = some (ys.map (List.map f)))
    {d ins outs τ m m'} (h : F.apply d ins outs τ m = some m') :
    G.apply d ins outs (τ.mapWords f) (m.mapWords f) = some (m'.mapWords f) := by
  obtain ⟨hd, hl, xs, ys, hx, hy, hlen, hr, rfl⟩ := BlockFn.apply_eq_some_iff.mp h
  refine BlockFn.apply_eq_some_iff.mpr ⟨hd.trans hnd, by simpa [Mem.Live, Mem.mapWords] using hl,
    xs.map (List.map f), ys.map (List.map f), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hi, Mem.readBlocks_mapWords, hx]; rfl
  · simpa [Tape.window, Tape.mapWords, List.map_map, Function.comp_def, Mem.mapWords,
      hstream, hwin] using hf _ _ _ _ hy
  · simpa [List.map_map, Function.comp_def, ← ho] using hlen
  · rw [← ho]; exact Mem.room_mapWords _ _ _ _ hr
  · have h := map_updBlocks f m outs ys
    simpa [Mem.mapWords, Mem.advance, hwin] using congrArg (Mem.advance · (G.win d)) h

/-- Local simulation obligations for a word representation. Only the successful source
steps require an image. The abstract arithmetic may be defined on a larger domain. -/
structure Interp.MapsWords (f : K → V) (I : Interp Op Tst K) (J : Interp Op Tst V) : Prop where
  /-- A primitive call commutes with decoding of its memory and tape. -/
  call : ∀ o d xs ys τ m m', I.call o d xs ys τ m = some m' →
    J.call o d xs ys (τ.mapWords f) (m.mapWords f) = some (m'.mapWords f)
  /-- A Boolean query returns the same branch. -/
  test : ∀ q d xs m v, I.test q d xs m = some v → J.test q d xs (m.mapWords f) = some v
  /-- An index query returns exactly the same natural. -/
  index : ∀ q xs m v, I.index q xs m = some v → J.index q xs (m.mapWords f) = some v

/-- Local word simulation for a selected source vocabulary. Excluded operations impose
no numerical contracts. Tests and data-dependent index reads preserve their answers. -/
structure Interp.MapsWordsOn (excluded : Op → Bool) (f : K → V)
    (I : Interp Op Tst K) (J : Interp Op Tst V) : Prop where
  /-- A successful source call at a permitted opcode agrees with the decoded computation. -/
  call : ∀ o, excluded o = false → ∀ d xs ys τ m m', I.call o d xs ys τ m = some m' →
    J.call o d xs ys (τ.mapWords f) (m.mapWords f) = some (m'.mapWords f)
  /-- A Boolean query returns the same branch. -/
  test : ∀ q d xs m v, I.test q d xs m = some v → J.test q d xs (m.mapWords f) = some v
  /-- An index query returns exactly the same natural. -/
  index : ∀ q xs m v, I.index q xs m = some v → J.index q xs (m.mapWords f) = some v

variable {f : K → V} {I : Interp Op Tst K} {J : Interp Op Tst V}

private theorem map_callS {excluded : Op → Bool} (h : I.MapsWordsOn excluded f J)
    {o d xs ys τ m m'} (ho : excluded o = false)
    (hc : I.callS o d xs ys τ m = some m') :
    J.callS o d xs ys (τ.mapWords f) (m.mapWords f) = some (m'.mapWords f) := by
  obtain ⟨hl, hc, hs⟩ := Interp.callS_eq_some_iff.mp hc
  refine Interp.callS_eq_some_iff.mpr ⟨by simpa [Mem.Live, Mem.mapWords] using hl,
    h.call _ ho _ _ _ _ _ _ hc, ?_⟩
  simpa [Store.shape, Mem.mapWords, List.map_map, Function.comp_def] using hs

private theorem map_iter_some {α β : Type} (g : α → β) {t : ℕ → α → Option α}
    {u : ℕ → β → Option β} (ht : ∀ i a b, t i a = some b → u i (g a) = some (g b))
    {n a b} (h : iter t n a = some b) : iter u n (g a) = some (g b) := by
  induction n generalizing b with
  | zero => cases h; rfl
  | succ n ih =>
    obtain ⟨c, hc, hb⟩ := Option.bind_eq_some_iff.mp h
    simp [iter, ih hc, ht _ _ _ hb]

private theorem map_while {α β : Type} (g : α → β) {q : ℕ → α → Option Bool}
    {s : ℕ → β → Option Bool} {t : ℕ → α → Option α} {u : ℕ → β → Option β}
    (hq : ∀ i a v, q i a = some v → s i (g a) = some v)
    (ht : ∀ i a b, t i a = some b → u i (g a) = some (g b)) {n i a j b}
    (h : whileIter (fun k m => (q k m).map (·, m)) t n i a = some (j, b)) :
    whileIter (fun k m => (s k m).map (·, m)) u n i (g a) = some (j, g b) := by
  induction n generalizing i a with
  | zero => cases h; rfl
  | succ n ih =>
    cases hv : q i a with
    | none => simp [whileIter, hv] at h
    | some v =>
      have hs := hq _ _ _ hv
      cases v with
      | false =>
        obtain ⟨rfl, rfl⟩ : i = j ∧ a = b := by simpa [whileIter, hv] using h
        simp [whileIter, hs]
      | true =>
        obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp
          (show (t i a).bind _ = some (j, b) by simpa [whileIter, hv] using h)
        simpa [whileIter, hs, ht _ _ _ hc] using ih h

/-- A decoder only needs to simulate operation symbols that occur in this tree. -/
theorem Interp.MapsWordsOn.eval {excluded : Op → Bool} (h : I.MapsWordsOn excluded f J)
    (τ : Tape K) (s : Stmt Op Tst) (uses : s.hasCall excluded = false)
    (ρ : Env) {m m' : Mem K} (he : Ops.eval I τ s ρ m = some m') :
    Ops.eval J (τ.mapWords f) s ρ (m.mapWords f) = some (m'.mapWords f) := by
  induction s generalizing ρ m m' with
  | skip => cases he; rfl
  | abort => cases he
  | seq s t hs ht =>
    obtain ⟨sl, sr⟩ := Bool.or_eq_false_iff.mp uses
    obtain ⟨c, hc, hb⟩ := Option.bind_eq_some_iff.mp he
    simp [Ops.eval, hs sl _ hc, ht sr _ hb]
  | call o ds xs ys =>
    simp only [Ops.eval, Option.bind_eq_some_iff] at he ⊢
    obtain ⟨d, hd, a, ha, b, hb, hc⟩ := he
    exact ⟨d, hd, a, ha, b, hb, map_callS h uses hc⟩
  | ite q ds xs s t hs ht =>
    obtain ⟨sl, sr⟩ := Bool.or_eq_false_iff.mp uses
    simp only [Ops.eval, Option.bind_eq_some_iff] at he ⊢
    obtain ⟨d, hd, a, ha, v, hv, he⟩ := he
    refine ⟨d, hd, a, ha, v, h.test _ _ _ _ _ hv, ?_⟩
    cases v <;> first | exact hs sl _ he | exact ht sr _ he
  | bindIdx q xs bound t ih =>
    simp only [Ops.eval, Option.bind_eq_some_iff] at he ⊢
    obtain ⟨a, ha, n, hn, v, hv, he⟩ := he
    refine ⟨a, ha, n, hn, v, h.index _ _ _ _ hv, ?_⟩
    split at he
    · rename_i hle
      rw [if_pos hle]
      exact ih uses _ he
    · cases he
  | allocAs fmt len s ih =>
    simp only [Ops.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he ⊢
    obtain ⟨n, hn, b, hb, rfl⟩ := he
    refine ⟨n, hn, b.mapWords f, ?_, ?_⟩
    · simpa [Mem.mapWords, Store.push] using ih uses _ hb
    · simp [Mem.mapWords, Store.pop, List.map_dropLast]
  | loop n s ih =>
    obtain ⟨k, hk, hs⟩ := Option.bind_eq_some_iff.mp he
    refine Option.bind_eq_some_iff.mpr ⟨k, hk, ?_⟩
    exact map_iter_some (Mem.mapWords f) (fun i _ _ => ih uses (ρ.pushIdx i)) hs
  | frame ds args s ih =>
    simp only [Ops.eval, Option.bind_eq_some_iff] at he ⊢
    obtain ⟨d, hd, a, ha, he⟩ := he
    refine ⟨d, hd, a, ha, ?_⟩
    split at he
    · rename_i hl
      rw [if_pos (by simpa [Mem.Live, Mem.mapWords] using hl)]
      exact ih uses _ he
    · cases he
  | whileFuel bound q ds xs s t hs ht =>
    obtain ⟨sl, sr⟩ := Bool.or_eq_false_iff.mp uses
    simp only [Ops.eval, Option.bind_eq_some_iff] at he ⊢
    obtain ⟨n, hn, ⟨j, b⟩, hb, he⟩ := he
    refine ⟨n, hn, (j, b.mapWords f), ?_, ht sr _ he⟩
    refine map_while (Mem.mapWords f)
      (q := fun i => I.testAt q ds xs (ρ.pushIdx i))
      (s := fun i => J.testAt q ds xs (ρ.pushIdx i)) ?_
      (fun i _ _ => hs sl (ρ.pushIdx i)) hb
    intro i a v hv
    simp only [Interp.testAt, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨d, hd, args, ha, hq⟩ := hv
    exact ⟨d, hd, args, ha, h.test _ _ _ _ _ hq⟩
  | note _ s ih => exact ih uses _ he

/-- Every returned memory maps to the returned memory of the decoded execution. -/
theorem Interp.MapsWords.eval (h : I.MapsWords f J) (τ : Tape K) (s : Stmt Op Tst)
    (ρ : Env) {m m' : Mem K} (he : Ops.eval I τ s ρ m = some m') :
    Ops.eval J (τ.mapWords f) s ρ (m.mapWords f) = some (m'.mapWords f) := by
  have total : I.MapsWordsOn (fun _ => false) f J :=
    ⟨fun o _ => h.call o, h.test, h.index⟩
  have empty (t : Stmt Op Tst) : t.hasCall (fun _ => false) = false := by
    induction t <;> simp [Stmt.hasCall, *]
  exact total.eval τ s (empty s) ρ he

end NLAlib.Ops
