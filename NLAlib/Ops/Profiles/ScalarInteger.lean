/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.IntegerMemory
public import NLAlib.Ops.TypedValueMap
public import NLAlib.Ops.Profiles.ScalarIndex

/-!
# Scalar arithmetic with bounded unsigned storage

The scalar carrier, comparison rules, scalar format and unsigned integer width are shared across
kernels. Each external and temporary buffer has one of these formats.

## Main definitions

* `NLAlib.Ops.ScalarInteger.Profile.run` launches a fixed tree with its declared buffer formats.
-/

@[expose] public section

namespace NLAlib.Ops.ScalarInteger

/-- The scalar portion of the model, including partial numerical operations. The
comparison receives only its declared scalar operands. -/
structure Scalars (K : Type) where
  /-- Scalar block implementations, including any range or domain checks. -/
  operation : ScalarOp → BlockFn K
  /-- Comparison of the supplied operand cells. -/
  compare : CmpTst → List (List K) → Option Bool
  /-- Admission of initialized scalar cells. -/
  fits : K → Bool := fun _ => true
  /-- Sequential work and span for converting one dimension to a numerical scalar. -/
  dimensionCost : ℕ → ℕ := fun _ => 1

variable {V : StorageFormat → Type} {w : ℕ}

/-- Scalar instruction sizes and unit costs in the selected resident scalar format. -/
def scalarResources (f : StorageFormat) : ResourceModel ScalarOp CmpTst where
  formats := [f]
  operation o := let sig := ScalarIndex.signature (.inl o)
                 ⟨sig.inputs.map (fun _ => f), sig.outputs.map (fun _ => f)⟩
  testInputs q := q.lens.map fun _ => f
  indexInputs _ := []
  workspace _ _ := 0
  queryWorkspace _ _ := 0
  operationWork _ _ := 1
  operationSpan _ _ := 1
  queryWork _ _ := 1
  querySpan _ _ := 1
  coreWork _ _ := 1
  coreSpan _ _ := 1
  operation_span_le _ _ := le_rfl
  query_span_le _ _ := le_rfl
  core_span_le _ _ := le_rfl

/-- Interpret the scalar part on the declared scalar element type. -/
def Scalars.model (f : StorageFormat) (S : Scalars (V f)) :
    TypedMemory.Model V (scalarResources f) where
  operation o := TypedMemory.Block.uniform f (ScalarIndex.signature (.inl o)) (S.operation o)
  testLens q _ := q.lens
  test q _ xs := S.compare q (TypedMemory.uniformInputs f q.lens xs)
  index _ _ := none
  wordFits g x := if h : g = f then S.fits (h ▸ x) else true
  subtraction := .saturating

/-- Scalar and integer representations shared by numerical programs with data-dependent control. -/
structure Profile (V : StorageFormat → Type) (w : ℕ) where
  /-- Storage format for all scalar buffers. -/
  scalar : StorageFormat
  /-- Arithmetic, comparison and range admission on scalar elements. -/
  scalars : Scalars (V scalar)
  /-- The exact unsigned integer representation at this width. -/
  unsigned : V (IntegerMemory.indexFormat w) ≃ Fin (2 ^ w)

/-- Dimension conversion uses the scalar literal implementation, including rounding or
failure. Its distinct opcode has the cost specified by the backend. -/
def Profile.dimensionCast (P : Profile V w) : IntegerMemory.DimensionCast V where
  scalar := P.scalar
  apply n := do
    let [[x]] ← (P.scalars.operation (.lit n)).fn [] [] [] | none
    return x
  cost := P.scalars.dimensionCost

/-- Primitive implementation shared by every typed program on this profile. -/
def Profile.kernel (P : Profile V w) :=
  IntegerMemory.model (P.scalars.model P.scalar) P.unsigned P.dimensionCast

/-- Run any fixed scalar and integer program under the profile and common finite limits. -/
def Profile.run (P : Profile V w) {r b : ℕ}
    (p : Program ScalarIndex.Operation ScalarIndex.Queries r b)
    (formats : Fin b → StorageFormat) (L : KernelLimits) (τ : Tape (TypedMemory.Word V))
    (d : Fin r → ℕ) (m : Mem (TypedMemory.Word V)) :=
  IntegerMemory.run p (P.scalars.model P.scalar) P.unsigned P.dimensionCast formats L τ d m

/-- A successful profile launch has distinct scalar and integer formats and runs the
typed kernel with the declared caller layout. -/
theorem Profile.typed_of_run (P : Profile V w) {r b : ℕ}
    {p : Program ScalarIndex.Operation ScalarIndex.Queries r b} {formats : Fin b → StorageFormat}
    {L : KernelLimits} {τ : Tape (TypedMemory.Word V)} {d : Fin r → ℕ}
    {m : Mem (TypedMemory.Word V)} {out} (h : P.run p formats L τ d m = .ok out) :
    IntegerMemory.indexFormat w ≠ P.scalar ∧
      TypedMemory.run p P.kernel
        formats L τ d m = .ok out := by
  unfold run IntegerMemory.run at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i ha
  refine ⟨?_, h⟩
  intro he
  simp [scalarResources, he] at ha

open TypedMemory

/-- The mathematical interpretation of a typed scalar/pivot word. Only proof-level
decoding uses the reference machine's natural-number literal. -/
def Profile.decode (P : Profile V w) (M : Machine (V P.scalar)) (x : Word V) : V P.scalar :=
  if h : x.1 = P.scalar then h ▸ x.2
  else if h : x.1 = IntegerMemory.indexFormat w then M.lit ((P.unsigned (h ▸ x.2)).val : ℕ)
  else M.lit 0

private theorem decode_scalar (P : Profile V w) (M : Machine (V P.scalar)) (x : V P.scalar) :
    P.decode M ⟨P.scalar, x⟩ = x := dif_pos rfl

private theorem decode_index (P : Profile V w) (M : Machine (V P.scalar))
    (hd : IntegerMemory.indexFormat w ≠ P.scalar) (v : V (IntegerMemory.indexFormat w)) :
    P.decode M ⟨IntegerMemory.indexFormat w, v⟩ = M.lit ((P.unsigned v).val : ℕ) := by
  simp [Profile.decode, hd]

/-- Successful numerical instructions and comparisons agree with their real interpretation.
The conversion law is needed only by programs that explicitly convert a dimension to a scalar. -/
structure Profile.PrimitivesOn {K : Type} (P : Profile V w)
    (excluded : ScalarIndex.Operation → Bool)
    (embed : V P.scalar → K) (M : Machine K) (dec : K → ℝ) : Prop where
  /-- Each admitted scalar operation agrees on the decoded operands and result. -/
  operation : ∀ o, excluded (.inl o) = false →
    (P.scalars.operation o).Refines embed (M.fn o)
  /-- Comparison sees the real values of the supplied numerical cells. -/
  compare : ∀ q xs v, P.scalars.compare q xs = some v → q.fn dec (xs.map (List.map embed)) = v
  /-- Each successful explicit dimension conversion agrees with its mathematical literal. -/
  cast : excluded (.inr .toScalar) = false →
    ∀ n x, P.dimensionCast.apply n = some x → embed x = M.lit (n : ℕ)

private theorem index_call_decoded {K : Type} (P : Profile V w) (M : Machine K)
    (dec : K → ℝ) (embed : V P.scalar → K) (word : Word V → K)
    (hSc : ∀ x, word ⟨P.scalar, x⟩ = embed x)
    (hIdx : ∀ x, word ⟨IntegerMemory.indexFormat w, x⟩ = M.lit ((P.unsigned x).val : ℕ))
    {excluded} (laws : P.PrimitivesOn excluded embed M dec)
    (o : IndexOp) (used : excluded (.inr o) = false) {d xs ys τ m m'}
    (h : P.kernel.machine.abstractInterp.call
      (.inr o) d xs ys τ m = some m') :
    (M.indexOperation o).apply d xs ys (τ.mapWords word)
      (m.mapWords word) = some (m'.mapWords word) := by
  cases o with
  | lit =>
    change (M.indexFn).apply d xs ys _ _ = _
    apply BlockFn.apply_mapWords word rfl rfl rfl rfl rfl _ h
    intro dims samples inputs outputs he
    obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨_, _, ho⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨n, hn', hz⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨z, hz, hb⟩ := Option.bind_eq_some_iff.mp hz
    cases hb
    cases he
    cases dims with
    | nil => cases hn'
    | cons k ds =>
      have hk : k = n := Option.some.inj hn'
      subst n
      unfold IntegerMemory.store at hz
      split at hz
      · cases hz
        change some [[M.lit (k : ℕ)]] =
          some [[word ⟨IntegerMemory.indexFormat w, _⟩]]
        simp [hIdx]
      · cases hz
  | toScalar =>
    change M.indexFn.apply d xs ys _ _ = _
    apply BlockFn.apply_mapWords word rfl rfl rfl rfl rfl _ h
    intro dims samples inputs outputs he
    obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨_, _, ho⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨n, hn, hz⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨z, hz, hb⟩ := Option.bind_eq_some_iff.mp hz
    cases hb
    cases he
    cases dims with
    | nil => cases hn
    | cons k ds =>
      have hk : k = n := Option.some.inj hn
      subst n
      change ((P.dimensionCast.apply k).bind fun x => some ([x], ())) = some ([z], ()) at hz
      obtain ⟨t, ht, heq⟩ := Option.bind_eq_some_iff.mp hz
      cases heq
      change some [[M.lit (k : ℕ)]] = some [[word ⟨P.scalar, z⟩]]
      exact congrArg (fun x : K => some [[x]]) ((laws.cast used k z ht).symm.trans (hSc z).symm)
  | copy =>
    change (BlockFn.un fun x => some x).apply d xs ys _ _ = _
    apply BlockFn.apply_mapWords word rfl rfl rfl rfl rfl _ h
    intro dims samples inputs outputs he
    obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨bs, hb, ho⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨zs, hz, he⟩ := Option.bind_eq_some_iff.mp ho
    cases he
    change readBlocks [IntegerMemory.indexFormat w] inputs = some bs at hb
    rw [pack_of_read hb]
    rcases bs with ⟨words, _⟩
    cases words with
    | nil => cases hz
    | cons x rest =>
      cases rest with
      | nil => cases hz; rfl
      | cons _ _ => cases hz

/-- Replay a selected source vocabulary on a separate mathematical carrier. Scalar cells
and unsigned indices have separate decoding laws. Only reference index literals must represent
all native unsigned values; scalar opcode compatibility is local to the source. -/
theorem Profile.mapsDecoded {K : Type} (P : Profile V w) (M : Machine K) (dec : K → ℝ)
    (embed : V P.scalar → K) (word : Word V → K)
    (hSc : ∀ x, word ⟨P.scalar, x⟩ = embed x)
    (hIdx : ∀ x, word ⟨IntegerMemory.indexFormat w, x⟩ = M.lit ((P.unsigned x).val : ℕ))
    (hn : IsExactNatLit dec M (2 ^ w)) {excluded} (laws : P.PrimitivesOn excluded embed M dec) :
    P.kernel.machine.abstractInterp.MapsWordsOn excluded word (ScalarIndex.interp M dec) := by
  constructor
  · intro o used d xs ys τ m m' h
    cases o with
    | inl o =>
      exact uniform_apply_map _ embed hSc _ (laws.operation o used) h
    | inr o => exact index_call_decoded P M dec embed word hSc hIdx laws o used h
  · intro q d args m v h
    cases q with
    | inl c =>
      change ((m.readBlocks args c.lens).bind fun xs => (readBlocks
        (c.lens.map fun _ => P.scalar) xs).bind fun bs =>
        P.scalars.compare c (uniformInputs P.scalar c.lens bs)) = some v at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨xs, hr, bs, hb, hv⟩ := h
      change ((m.mapWords _).readBlocks args c.lens).map (c.fn dec) = some v
      rw [Mem.readBlocks_mapWords, hr]
      simp [uniform_read_map P.scalar _ embed hSc c.lens hb,
        laws.compare _ _ _ hv]
    | inr q =>
      change ((m.readBlocks args []).bind fun xs =>
        (readBlocks (V := V) [] xs).bind fun _ => none) = _ at h
      simp at h
  · intro q args m v h
    cases q with
    | inl q =>
      simp [Profile.kernel, KernelMachine.abstractInterp, Model.machine, IntegerMemory.model,
        Scalars.model] at h
    | inr q =>
      cases q with
      | toNat =>
        change ((m.readBlocks args (List.replicate args.length 1)).bind fun blocks =>
          (readBlocks [IntegerMemory.indexFormat w] (blocks.flatten.map List.singleton)).bind
            fun bs => match bs.1 with
              | [x] => some (IntegerMemory.load P.unsigned x)
              | _ => none) = some v at h
        obtain ⟨bs, hb, rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨words, hw, hv⟩ := Option.bind_eq_some_iff.mp rest
        change ((m.mapWords _).readBlocks args (args.map fun _ => 1)).bind _ = _
        rw [List.map_const', Mem.readBlocks_mapWords, hb]
        change toNatFn dec (List.flatten (bs.map (List.map word))) = some v
        rw [← List.map_flatten]
        rw [index_read hw]
        rcases words with ⟨xs, _⟩
        cases xs with
        | nil => cases hv
        | cons x xs =>
          cases xs with
          | cons _ _ => cases hv
          | nil =>
            cases hv
            have bound := hn (P.unsigned x).val (P.unsigned x).isLt.le
            simp [toNatFn, hIdx, bound, IntegerMemory.load]
      | scalarFloor =>
        obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨xs, _⟩, _, hv⟩ := Option.bind_eq_some_iff.mp rest
        cases xs with
        | nil => cases hv
        | cons _ xs => cases xs <;> cases hv

/-- The mathematical scalar interpreter and the typed backend agree on successful
instructions when scalar arithmetic and comparisons implement that machine, and all stored
index literals decode exactly in the reference semantics. -/
theorem Profile.mapsWords (P : Profile V w) (M : Machine (V P.scalar))
    (dec : V P.scalar → ℝ) (hd : IntegerMemory.indexFormat w ≠ P.scalar)
    (hop : P.scalars.operation = M.fn)
    (hc : ∀ q xs, P.scalars.compare q xs = some (q.fn dec xs))
    (hn : IsExactNatLit dec M (2 ^ w)) :
    (P.kernel.machine.abstractInterp).MapsWords
      (P.decode M) (ScalarIndex.interp M dec) := by
  have laws : P.PrimitivesOn (fun _ => false) id M dec := by
    refine ⟨fun o _ => ?_, ?_, ?_⟩
    · rw [hop]
      exact ⟨rfl, rfl, rfl, rfl, rfl, by simp⟩
    · intro q xs v h
      simpa [hc] using h
    · intro _ k x h
      have eq : P.dimensionCast.apply k = some (M.lit k) := by
        simp [Profile.dimensionCast, hop, Machine.fn, BlockFn.const]
      exact Option.some.inj (h.symm.trans eq)
  have maps := P.mapsDecoded M dec id (P.decode M) (decode_scalar P M) (decode_index P M hd) hn laws
  exact ⟨fun o => maps.call o rfl, maps.test, maps.index⟩

end NLAlib.Ops.ScalarInteger
