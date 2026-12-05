/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.TypedMemory
public import NLAlib.Ops.Catalog.Index

/-!
# Bounded integer buffers alongside scalar buffers

Integer stores consume evaluated dimensions and integer loads expose only initialized index
words. Scalar primitives retain their original block functions and costs. Frames and offsets
retain the backing buffer's format under the standard Ops type checker.

## Main results

* `NLAlib.Ops.IntegerMemory.run` runs an ordinary Ops program on both kinds of buffer.
* `NLAlib.Ops.IntegerMemory.load_store` reads a stored dimension exactly within range.
-/

@[expose] public section

namespace NLAlib.Ops.IntegerMemory

open TypedMemory

/-- Unsigned integer storage in a whole number of bytes, with a minimum of one byte. -/
def indexFormat (w : ℕ) : StorageFormat := ⟨5 + w, (w - 1) / 8⟩

variable {V : StorageFormat → Type} {Op Tst : Type} {w : ℕ}

/-- Write a representable dimension in the model's unsigned buffer format. -/
def store (e : V (indexFormat w) ≃ Fin (2 ^ w)) (n : ℕ) : Option (V (indexFormat w)) :=
  if hn : n < 2 ^ w then some (e.symm ⟨n, hn⟩) else none

/-- Load an exact unsigned integer from the model's integer format. -/
def load (e : V (indexFormat w) ≃ Fin (2 ^ w)) (x : V (indexFormat w)) : ℕ :=
  (e x).val

/-- Integer stores followed by loads are exact throughout the representable range. -/
theorem load_store (e : V (indexFormat w) ≃ Fin (2 ^ w)) (n : ℕ) :
    (store e n).map (load e) = if n < 2 ^ w then some n else none := by
  by_cases h : n < 2 ^ w <;> simp [store, load, h]

/-- The numerical destination, conversion rule and sequential cost for a bounded dimension. -/
structure DimensionCast (V : StorageFormat → Type) where
  /-- Resident format of the numerical result. -/
  scalar : StorageFormat
  /-- Convert or reject the dimension according to the numerical model. -/
  apply : ℕ → Option (V scalar)
  /-- Work and sequential span charged at the converted dimension. -/
  cost : ℕ → ℕ := fun _ => 1

/-- Unit work for integer storage and the declared conversion cost for scalar results. -/
def DimensionCast.work (C : DimensionCast V) : IndexOp → List ℕ → ℕ
  | .toScalar, d => C.cost (d.headD 0)
  | _, _ => 1

/-- Optional numerical floor. The backend rejects unsupported inputs, and the integer model
checks every returned value against its register width. -/
structure ScalarFloor (K : Type) where
  /-- Return the floor or reject this scalar, including negative inputs. -/
  apply : K → Option ℕ := fun _ => none
  /-- Work and sequential span of this numerical query. -/
  cost : ℕ := 1

/-- Canonical mathematical floor for scalar words decoded as reals. Executable backends
can implement the same partial operation on their native representation. -/
noncomputable def ScalarFloor.ofDecode {K : Type} (dec : K → ℝ) (cost : ℕ := 1) : ScalarFloor K :=
  ⟨fun x => toNatFn dec [x], cost⟩

/-- Preserve scalar, structural and query costs. Each added integer load or store costs one
operation and uses no primitive scratch. -/
def resources (w : ℕ) (R : ResourceModel Op Tst) (C : DimensionCast V) (floorWork : ℕ := 1) :
    ResourceModel (Op ⊕ IndexOp) (Tst ⊕ IdxTst) where
  formats := indexFormat w :: R.formats
  operation
    | .inl o => R.operation o
    | .inr o => o.signature (indexFormat w) C.scalar
  testInputs := Sum.elim R.testInputs (fun _ => [])
  indexInputs := Sum.elim R.indexInputs fun
    | .toNat => [indexFormat w]
    | .scalarFloor => [C.scalar]
  workspace := Sum.elim R.workspace (fun _ _ => 0)
  queryWorkspace := Sum.elim R.queryWorkspace (fun _ _ => 0)
  operationWork := Sum.elim R.operationWork C.work
  operationSpan := Sum.elim R.operationSpan C.work
  queryWork := Sum.elim R.queryWork (fun q _ => if q = .scalarFloor then floorWork else 1)
  querySpan := Sum.elim R.querySpan (fun q _ => if q = .scalarFloor then floorWork else 1)
  coreWork := R.coreWork
  coreSpan := R.coreSpan
  operation_span_le := fun o d => by cases o with
    | inl o => exact R.operation_span_le o d
    | inr _ => exact le_rfl
  query_span_le := fun q d => by cases q with
    | inl q => exact R.query_span_le q d
    | inr _ => exact le_rfl
  core_span_le := R.core_span_le

/-- Add integer store and load instructions to any format-indexed backend. Scalar
operations keep their original semantics, sample format and costs. -/
def model {R : ResourceModel Op Tst} (F : Model V R) (e : V (indexFormat w) ≃ Fin (2 ^ w))
    (C : DimensionCast V) (floor : ScalarFloor (V C.scalar) := {}) :
    Model V (resources w R C floor.cost) where
  operation
    | .inl o => F.operation o
    | .inr .lit => {
        nd := 1
        inLens _ := []
        outLens _ := [1]
        fn d _ _ := do return ([← store e (← d[0]?)], ()) }
    | .inr .toScalar => {
        nd := 1
        inLens _ := []
        outLens _ := [1]
        fn d _ _ := do return ([← C.apply (← d[0]?)], ()) }
    | .inr .copy => {
        inLens _ := [1]
        outLens _ := [1]
        fn _ _ xs := match xs.1 with
          | [x] => some ([x], ())
          | _ => none }
  testLens
    | .inl q => F.testLens q
    | .inr _ => fun _ => []
  test
    | .inl q => F.test q
    | .inr _ => fun _ _ => none
  index
    | .inl q => F.index q
    | .inr .toNat => fun xs => match xs.1 with
      | [x] => some (load e x)
      | _ => none
    | .inr .scalarFloor => fun xs => match xs.1 with
      | [x] => (floor.apply x).filter (· < 2 ^ w)
      | _ => none
  wordFits f x := f == indexFormat w || F.wordFits f x
  subtraction := F.subtraction

/-- The index query reads the exact unsigned payload at the selected address. -/
theorem index_of_get {R : ResourceModel Op Tst} (F : Model V R)
    (e : V (indexFormat w) ≃ Fin (2 ^ w)) (C : DimensionCast V) {m : Mem (Word V)} {a : ℕ × ℕ}
    {v : V (indexFormat w)} (h : m.store.get a.1 a.2 = some ⟨indexFormat w, v⟩) :
    (model F e C).machine.abstractInterp.index (.inr .toNat) [a] m = some (load e v) := by
  have hr : m.readBlocks [a] [1] = some [[⟨indexFormat w, v⟩]] :=
    BlockFn.readBlocks_cells_one.mpr ⟨_, h, rfl⟩
  change (m.readBlocks [a] [1]).bind _ = _
  rw [hr]
  let xs : Blocks V [indexFormat w] := ([v], ())
  change (readBlocks [indexFormat w] (@pack V [indexFormat w] xs)).bind _ = _
  rw [read_pack]
  rfl

/-- Reading a numerical cell through the floor query uses the configured conversion and
checks the register range. It cannot read a word of the unsigned format as a scalar. -/
theorem scalarFloor_of_get {R : ResourceModel Op Tst} (F : Model V R)
    (e : V (indexFormat w) ≃ Fin (2 ^ w)) (C : DimensionCast V) (floor : ScalarFloor (V C.scalar))
    {m : Mem (Word V)} {a : ℕ × ℕ} {v : V C.scalar} (h : m.store.get a.1 a.2 = some ⟨C.scalar, v⟩) :
    (model F e C floor).machine.abstractInterp.index (.inr .scalarFloor) [a] m =
      (floor.apply v).filter (· < 2 ^ w) := by
  have hr : m.readBlocks [a] [1] = some [[⟨C.scalar, v⟩]] :=
    BlockFn.readBlocks_cells_one.mpr ⟨_, h, rfl⟩
  change (m.readBlocks [a] [1]).bind _ = _
  rw [hr]
  let xs : Blocks V [C.scalar] := ([v], ())
  change (readBlocks [C.scalar] (@pack V [C.scalar] xs)).bind _ = _
  rw [read_pack]
  rfl

/-- Launch with matching widths for stored integer words and index registers. The generic
typed runner also permits distinct widths, with range checks at store and index conversion. -/
def run {r b : ℕ} {R : ResourceModel Op Tst}
    (p : Program (Op ⊕ IndexOp) (Tst ⊕ IdxTst) r b) (F : Model V R)
    (e : V (indexFormat w) ≃ Fin (2 ^ w)) (C : DimensionCast V) (formats : Fin b → StorageFormat)
    (L : KernelLimits) (τ : Tape (Word V)) (d : Fin r → ℕ) (m : Mem (Word V)) :=
  if L.indexValues != 2 ^ w then .error KernelFault.index
  else if R.formats.contains (indexFormat w) || C.scalar == indexFormat w then .error .layout
  else TypedMemory.run p (model F e C) formats L τ d m

end NLAlib.Ops.IntegerMemory
