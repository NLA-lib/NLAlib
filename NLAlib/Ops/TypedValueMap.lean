/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.TypedMemory
public import NLAlib.Ops.ValueMap

/-!
# Decoding typed blocks through primitive execution

## Main results

* `NLAlib.Ops.TypedMemory.uniform_apply` realizes a uniform primitive on its scalar carrier.
-/

@[expose] public section

namespace NLAlib.Ops.TypedMemory

variable {V : StorageFormat → Type}

/-- The tag check identifies each stored word in the block. -/
theorem words_of_read {fmt : StorageFormat} {xs : List (Word V)} {ys : List (V fmt)}
    (h : xs.mapM (TypedMemory.read fmt) = some ys) : xs = ys.map (Sigma.mk fmt) := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rcases x with ⟨tag, x⟩
    by_cases he : tag = fmt
    · subst tag
      rw [List.mapM_cons, show TypedMemory.read fmt (Sigma.mk fmt x) = some x from dif_pos rfl] at h
      change ((xs.mapM (TypedMemory.read fmt)).bind fun tail => some (x :: tail)) = some ys at h
      obtain ⟨tail, ht, heq⟩ := Option.bind_eq_some_iff.mp h
      cases heq
      rw [List.map_cons, ih ht]
    · simp [List.mapM_cons, TypedMemory.read, he] at h

/-- Decode checked words into a separate mathematical carrier. -/
theorem map_read {B : Type} (f : StorageFormat) (g : Word V → B) (decode : V f → B)
    (hg : ∀ x, g ⟨f, x⟩ = decode x) {xs : List (Word V)} {ys : List (V f)}
    (h : xs.mapM (read f) = some ys) : xs.map g = ys.map decode := by
  rw [words_of_read h]
  simp [List.map_map, Function.comp_def, hg]

/-- Successful block checks reconstruct the original tagged words. -/
theorem pack_of_read {fs : List StorageFormat} {xs : List (List (Word V))} {bs}
    (h : readBlocks fs xs = some bs) : xs = pack bs := by
  induction fs generalizing xs with
  | nil => cases xs <;> cases h; rfl
  | cons f fs ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      change ((x.mapM (TypedMemory.read f)).bind fun head =>
        (readBlocks fs xs).bind fun tail => some (head, tail)) = some bs at h
      obtain ⟨ys, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail, ht, heq⟩ := Option.bind_eq_some_iff.mp h
      cases heq
      change x :: xs = ys.map (Sigma.mk f) :: @pack V fs tail
      rw [words_of_read hy, ih ht]

/-- A singleton query operand is a block of words of its declared format. -/
theorem index_read {fmt : StorageFormat} {xs : List (Word V)} {bs}
    (h : readBlocks [fmt] (xs.map List.singleton) = some bs) :
    xs = bs.1.map (Sigma.mk fmt) := by
  rcases bs with ⟨ys, u⟩
  have hx : (xs.map List.singleton).flatten = xs := by
    clear h
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [List.singleton] using congrArg (x :: ·) ih
  rw [← hx, pack_of_read h]
  change (ys.map (Sigma.mk fmt) :: []).flatten = _
  simp

/-- Decoding uniform input blocks agrees with unpacking their scalar operands. -/
theorem uniform_read_map {α B : Type} (f : StorageFormat) (g : Word V → B) (dec : V f → B)
    (hg : ∀ x, g ⟨f, x⟩ = dec x) (ls : List α) {xs bs}
    (h : readBlocks (ls.map fun _ => f) xs = some bs) :
    xs.map (List.map g) = (uniformInputs f ls bs).map (List.map dec) := by
  induction ls generalizing xs with
  | nil => cases xs <;> cases h; rfl
  | cons k ls ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      change ((x.mapM (TypedMemory.read f)).bind fun head =>
        (readBlocks (ls.map fun _ => f) xs).bind fun tail => some (head, tail)) = some bs at h
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail, ht, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      change x.map g :: xs.map (List.map g) =
        v.map dec :: (uniformInputs f ls tail).map (List.map dec)
      rw [map_read f g dec hg hv, ih ht]

/-- Packing uniform outputs preserves every word after decoding. -/
theorem uniform_pack_map {α B : Type} (f : StorageFormat) (g : Word V → B) (dec : V f → B)
    (hg : ∀ x, g ⟨f, x⟩ = dec x) (ls : List α) {ys bs} (h : uniformOutputs f ls ys = some bs) :
    (pack bs).map (List.map g) = ys.map (List.map dec) := by
  induction ls generalizing ys with
  | nil => cases ys <;> cases h; rfl
  | cons k ls ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      change ((uniformOutputs f ls ys).bind fun tail => some (y, tail)) = some bs at h
      obtain ⟨tail, ht, heq⟩ := Option.bind_eq_some_iff.mp h
      cases heq
      change (y.map (Sigma.mk f)).map g :: (@pack V _ tail).map (List.map g) =
        y.map dec :: ys.map (List.map dec)
      rw [ih ht]
      simp [List.map_map, Function.comp_def, hg]

/-- A homogeneous unpacking uses identity decoding on the scalar carrier. -/
theorem uniform_read {α : Type} (f : StorageFormat) (g : Word V → V f)
    (hg : ∀ x, g ⟨f, x⟩ = x) (ls : List α) {xs bs}
    (h : readBlocks (ls.map fun _ => f) xs = some bs) :
    xs.map (List.map g) = uniformInputs f ls bs := by
  simpa using uniform_read_map f g id hg ls h

/-- Successful block evaluations preserve decoded operands and samples, with the same
extent, stream and arity declarations on both carriers. -/
structure _root_.NLAlib.Ops.BlockFn.Refines {A B : Type} (dec : A → B)
    (source : BlockFn A) (target : BlockFn B) : Prop where
  /-- Identical dimension arity. -/
  nd : source.nd = target.nd
  /-- Identical random stream. -/
  stream : source.stream = target.stream
  /-- Identical sample windows. -/
  win : source.win = target.win
  /-- Identical input extents. -/
  inputs : source.inLens = target.inLens
  /-- Identical output extents. -/
  outputs : source.outLens = target.outLens
  /-- Numerical agreement at the values on which this source primitive succeeds. -/
  result : ∀ d ss xs ys, source.fn d ss xs = some ys →
    target.fn d (ss.map dec) (xs.map (List.map dec)) = some (ys.map (List.map dec))

/-- A value-level refinement for a scalar operation lifts through type checking, memory
addressing, blocks of operands and tape samples. -/
theorem uniform_apply_map {B : Type} {f : StorageFormat} (g : Word V → B) (dec : V f → B)
    (hg : ∀ x, g ⟨f, x⟩ = dec x) (sig : OperandSignature) {op : BlockFn (V f)} {op' : BlockFn B}
    (hr : op.Refines dec op') {d xs ys τ m m'}
    (h : (Block.uniform f sig op).erase.apply d xs ys τ m = some m') :
    op'.apply d xs ys (τ.mapWords g) (m.mapWords g) = some (m'.mapWords g) := by
  apply BlockFn.apply_mapWords g hr.nd hr.stream hr.win hr.inputs hr.outputs _ h
  intro dims samples inputs outputs he
  simp only [Block.erase, Block.uniform, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at he
  obtain ⟨ss, hss, bs, hbs, cs, ⟨zs, hz, hc⟩, rfl⟩ := he
  rw [map_read f g dec hg hss, uniform_read_map f g dec hg sig.inputs hbs,
    uniform_pack_map f g dec hg sig.outputs hc]
  exact hr.result _ _ _ _ hz

/-- An erased primitive with uniform operands acts on its original scalar carrier. -/
theorem uniform_apply {f : StorageFormat} (g : Word V → V f)
    (hg : ∀ x, g ⟨f, x⟩ = x) (sig : OperandSignature) (op : BlockFn (V f))
    {d xs ys τ m m'} (h : (Block.uniform f sig op).erase.apply d xs ys τ m = some m') :
    op.apply d xs ys (τ.mapWords g) (m.mapWords g) = some (m'.mapWords g) :=
  uniform_apply_map g id hg sig ⟨rfl, rfl, rfl, rfl, rfl, by simp⟩ h

end NLAlib.Ops.TypedMemory
