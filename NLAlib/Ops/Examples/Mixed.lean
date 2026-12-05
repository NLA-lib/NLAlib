/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Blas.Sum
public import NLAlib.Ops.Catalog.Tagged
public import NLAlib.Ops.Profiles.ScalarIndex
public import NLAlib.Ops.TypedMemory
public import NLAlib.Ops.BoundedStraight

/-!
# Mixed-precision multiply-add

`NLAlib.Ops.Examples.mulAddMixed` computes `z := x y + w` with the product in the precision
`Lo`, a cast, and the sum in the precision `Hi`. The signature contains scalar arithmetic at two
tags and a cast between them. Two scoped cells hold the product before and after conversion.

## Main results

* `NLAlib.Ops.Examples.runs_mulAddMixed` proves the forward error estimate for relative
  rounding in the two machines and exact widening, counting one multiply, one cast and one add.
* `NLAlib.Ops.Examples.runMulAddMixed_result` gives the typed execution, memory and work.
* `NLAlib.Ops.Examples.exists_runMulAddMixed_of_mixedModel` bounds its stored output, including
  the absolute allowance at each arithmetic precision.
* `NLAlib.Ops.Examples.sumSeq_satisfies_at`: sequential summation at a tag is the same
  implementation
  with the same certificate; nothing is rewritten for a tag.
* `NLAlib.Ops.Examples.exists_isMixed`: the contracts of the two tags and of the cast can be met
  together.
-/

@[expose] public section

namespace NLAlib.Ops.Examples

open NLAlib.Ops

variable {K Op Tst : Type} {Lo Hi : Type} [Has (Tagged Lo ScalarOp) Op]
  [Has (Tagged Hi ScalarOp) Op] [Has (CastOp Lo Hi) Op]

/-- **`z := x y + w`, the product in the precision `Lo` and the sum in the precision `Hi`.**
Index variables: the offsets of `x`, `y`, `w`, `z`; buffer variables: `x`, `y`, `w`, `z`, then
a product cell at format `lo` and a converted product cell at format `hi`. -/
def mulAddMixed (Lo Hi : Type) (lo hi : StorageFormat) [Has (Tagged Lo ScalarOp) Op]
    [Has (Tagged Hi ScalarOp) Op] [Has (CastOp Lo Hi) Op] : Stmt Op Tst :=
  .allocAs lo (.const 1)
    (.allocAs hi (.const 1)
      (.seq (.call (Tagged.inj Lo ScalarOp.mul) [] [⟨0, .var 0⟩, ⟨1, .var 1⟩] [⟨4, .const 0⟩])
        (.seq (.call (Has.inj (CastOp.cast : CastOp Lo Hi)) [] [⟨4, .const 0⟩] [⟨5, .const 0⟩])
          (.call (Tagged.inj Hi ScalarOp.add) [] [⟨5, .const 0⟩, ⟨2, .var 2⟩] [⟨3, .var 3⟩]))))

/-- The counts of `mulAddMixed`, per tag. -/
noncomputable def mulAddMixedCount (Lo Hi : Type) [Has (Tagged Lo ScalarOp) Op]
    [Has (Tagged Hi ScalarOp) Op] [Has (CastOp Lo Hi) Op] : Count Op Tst :=
  Count.one (Tagged.inj Lo ScalarOp.mul) [] +
    (Count.one (Has.inj (CastOp.cast : CastOp Lo Hi)) [] +
      Count.one (Tagged.inj Hi ScalarOp.add) [])

private theorem abs_mixed_le_of_errors {uh E eta A B C p v : ℝ} (hh : 0 ≤ uh)
    (hp : |p - A * B| ≤ E)
    (hv : |v - (p + C)| ≤ uh * |p + C| + eta) :
    |v - (A * B + C)| ≤ uh * |A * B + C| + (1 + uh) * E + eta := by
  have h1 : |v - (A * B + C)| ≤ |v - (p + C)| + |p - A * B| := by
    have := abs_add_le (v - (p + C)) (p - A * B)
    rwa [show v - (p + C) + (p - A * B) = v - (A * B + C) by ring] at this
  have h2 : |p + C| ≤ |A * B + C| + |p - A * B| := by
    have := abs_add_le (A * B + C) (p - A * B)
    rwa [show A * B + C + (p - A * B) = p + C by ring] at this
  nlinarith [mul_le_mul_of_nonneg_left h2 hh, mul_le_mul_of_nonneg_left hp hh]

/-- The low product and high addition contribute their own relative error terms. -/
theorem abs_mixed_le {ul uh A B C p v : ℝ} (hh : 0 ≤ uh) (hp : |p - A * B| ≤ ul * |A * B|)
    (hv : |v - (p + C)| ≤ uh * |p + C|) :
    |v - (A * B + C)| ≤ uh * |A * B + C| + (1 + uh) * ul * |A * B| := by
  simpa [mul_assoc] using abs_mixed_le_of_errors (eta := 0) hh hp (by simpa using hv)

/-- An exact widening and a standard model per tag bound the error of the computed result.
The count includes one low multiplication, one widening and one high addition. -/
theorem runs_mulAddMixed (lo hi : StorageFormat) {Ml Mh : Machine K} {c : K → K}
    {ul uh : ℝ} {dec : K → ℝ}
    {I : Interp Op Tst K} (hLo : IsScalarAt Lo Ml I) (hHi : IsScalarAt Hi Mh I)
    (hC : IsCast Lo Hi c I) (hMl : StdModel ul dec Ml) (hMh : StdModel uh dec Mh)
    (hc : CastModel 0 dec c) (huh : 0 ≤ uh) (W : Op → List ℕ → ℕ) {τ : Tape K}
    {x y w z : ℕ × ℕ} {m : Mem K} {a b e : K} (hx : m.store.get x.1 x.2 = some a)
    (hy : m.store.get y.1 y.2 = some b) (hw : m.store.get w.1 w.2 = some e)
    (hz : z.2 < m.store.len z.1) :
    ConditionalRuns I W τ (mulAddMixed Lo Hi lo hi) ⟨[x.2, y.2, w.2, z.2], [x.1, y.1, w.1, z.1]⟩ m
      (mulAddMixedCount Lo Hi)
      (lo.bytes + (hi.bytes + max (W (Tagged.inj Lo ScalarOp.mul) [])
        (max (W (Has.inj (CastOp.cast : CastOp Lo Hi)) []) (W (Tagged.inj Hi ScalarOp.add) []))))
      fun m' => ∃ v, m' = m.upd z v ∧ |dec v - (dec a * dec b + dec e)| ≤
        uh * |dec a * dec b + dec e| + (1 + uh) * ul * |dec a * dec b| := by
  have hlx := Store.lt_length_of_get hx
  have hly := Store.lt_length_of_get hy
  have hlw := Store.lt_length_of_get hw
  have hlz := Store.lt_length_of_lt_len hz
  have hlow : ((m.store.push 1).push 1).len m.store.length = 1 := by
    rw [Store.len_push_of_lt (by simp), Store.len_push_top]
  have hhigh : ((m.store.push 1).push 1).len (m.store.length + 1) = 1 := by
    simpa only [Store.length_push] using Store.len_push_top (m.store.push 1) 1
  have hwp : Wp .total I τ (mulAddMixed Lo Hi lo hi) ⟨[x.2, y.2, w.2, z.2], [x.1, y.1, w.1, z.1]⟩
      (fun m' => ∃ v, m' = m.upd z v ∧ |dec v - (dec a * dec b + dec e)| ≤
        uh * |dec a * dec b + dec e| + (1 + uh) * ul * |dec a * dec b|) m := by
    refine wp_alloc rfl (wp_alloc rfl ?_)
    wp_call (hLo .mul)
    wp_call hC
    wp_call (hHi .add)
    refine ⟨Mh.add (c (Ml.mul a b)) e, by store_simp; rfl, ?_⟩
    have h1 := hMl.mul a b
    have h2 := hMh.add (c (Ml.mul a b)) e
    rw [hc.eq_of_zero] at h2
    exact abs_mixed_le huh h1 h2
  obtain ⟨m', hrun, hpost⟩ := hwp
  exact (ConditionalRuns.of_run hrun hpost W).mono
    (by simp [mulAddMixed, mulAddMixedCount, stmtCost, useCost])
    (by simp [mulAddMixed, stmtPeak]) fun _ h => h

/-! ### An implementation at a tag: nothing is rewritten -/

section AtTag

variable {π : Type} [Has (Tagged π ScalarOp) Op] [Inhabited K]

/-- Sequential summation at the tag `π`: the same tree, with the instance of the tag. -/
def sumSeqAt (π : Type) [Has (Tagged π ScalarOp) Op] : Impl Op Tst :=
  (@sumSeqRoutine Op Tst (Tagged.has π)).impl

/-- The certificate of sequential summation at a tag is the certificate of sequential
summation: the unit roundoff is that of the machine of the tag. -/
theorem sumSeq_satisfies_at {M : Machine K} {I : Interp Op Tst K} (hI : IsScalarAt π M I) {u : ℝ}
    {dec : K → ℝ} (hM : StdModel u dec M) (hu : 0 ≤ u) (ok : ℕ → Prop) :
    (sumSeqAt (Op := Op) (Tst := Tst) π).Satisfies I .total
      ((sumRel dec fun n => (1 + u) ^ (n - 1) - 1).spec (OutApart ok)) :=
  @sumSeq_satisfies K Op Tst (Tagged.has π) _ M I hI.isScalar u dec hM hu ok

end AtTag

/-! ### Witness -/

/-- The tag of the low precision in the witness. -/
inductive LoTag
/-- The tag of the high precision in the witness. -/
inductive HiTag

/-- A signature with scalar arithmetic at two tags and a cast between them. -/
inductive MixOp where
  /-- Scalar arithmetic at the low precision. -/
  | lo (a : ScalarOp)
  /-- Scalar arithmetic at the high precision. -/
  | hi (a : ScalarOp)
  /-- The cast from the low to the high precision. -/
  | cast
  deriving DecidableEq

instance : Has (Tagged LoTag ScalarOp) MixOp where
  inj t := .lo t.op
  proj
    | .lo a => some ⟨a⟩
    | _ => none
  proj_inj _ := rfl
  inj_of_proj o g h := by
    cases o with
    | lo a => cases h; rfl
    | hi a => cases h
    | cast => cases h

instance : Has (Tagged HiTag ScalarOp) MixOp where
  inj t := .hi t.op
  proj
    | .hi a => some ⟨a⟩
    | _ => none
  proj_inj _ := rfl
  inj_of_proj o g h := by
    cases o with
    | lo a => cases h
    | hi a => cases h; rfl
    | cast => cases h

instance : Has (CastOp LoTag HiTag) MixOp where
  inj _ := .cast
  proj
    | .cast => some .cast
    | _ => none
  proj_inj c := by cases c; rfl
  inj_of_proj o g h := by
    cases o with
    | lo a => cases h
    | hi a => cases h
    | cast => rfl

/-- Inflated low arithmetic, exact high arithmetic and the identity conversion jointly
realize the tagged contracts for nonnegative unit roundoffs. -/
theorem exists_isMixed {ul uh : ℝ} (hl : 0 ≤ ul) (hh : 0 ≤ uh) :
    ∃ (Ml Mh : Machine ℝ) (I : Interp MixOp Empty ℝ), StdModel ul id Ml ∧ StdModel uh id Mh ∧
      CastModel 0 id (id : ℝ → ℝ) ∧ IsScalarAt LoTag Ml I ∧ IsScalarAt HiTag Mh I ∧
      IsCast LoTag HiTag id I := by
  let F : MixOp → BlockFn ℝ
    | .lo a => (inflMachine ul).fn a
    | .hi a => exactMachine.fn a
    | .cast => .un fun a => some a
  exact ⟨inflMachine ul, exactMachine, Interp.ofFns F, stdModel_infl hl, stdModel_exact hh,
    fun a => by simp, fun a => Interp.ofFns_isFn F _ (.lo a) _,
    fun a => Interp.ofFns_isFn F _ (.hi a) _, Interp.ofFns_isFn F _ .cast _⟩

/-- The typed storage signatures and primitive prices for the two arithmetic tags. -/
def MixOp.resources (lo hi : StorageFormat) (price : MixOp → ℕ) : ResourceModel MixOp Empty where
  formats := [lo, hi]
  operation
    | .lo o => let s := ScalarIndex.signature (.inl o)
               ⟨s.inputs.map (fun _ => lo), s.outputs.map (fun _ => lo)⟩
    | .hi o => let s := ScalarIndex.signature (.inl o)
               ⟨s.inputs.map (fun _ => hi), s.outputs.map (fun _ => hi)⟩
    | .cast => ⟨[lo], [hi]⟩
  testInputs := Empty.elim
  indexInputs := Empty.elim
  workspace _ _ := 0
  queryWorkspace := Empty.elim
  operationWork o _ := price o
  operationSpan o _ := price o
  queryWork := Empty.elim
  querySpan := Empty.elim
  coreWork _ _ := 1
  coreSpan _ _ := 1
  operation_span_le _ _ := le_rfl
  query_span_le q := nomatch q
  core_span_le _ _ := le_rfl

/-- Interpret each scalar tag on its own carrier and implement the widening instruction
by the supplied conversion. -/
def MixOp.model {V : StorageFormat → Type} (lo hi : StorageFormat) (price : MixOp → ℕ)
    (Ml : Machine (V lo)) (Mh : Machine (V hi)) (c : V lo → V hi) :
    TypedMemory.Model V (MixOp.resources lo hi price) where
  operation
    | .lo o => .uniform lo (ScalarIndex.signature (.inl o)) (Ml.fn o)
    | .hi o => .uniform hi (ScalarIndex.signature (.inl o)) (Mh.fn o)
    | .cast => {
        inLens := fun _ => [1], outLens := fun _ => [1]
        fn := fun _ _ xs => match xs with
          | ([x], ()) => some ([c x], ())
          | _ => none }
  testLens := Empty.elim
  test q := nomatch q
  index q := nomatch q

/-- Binary32 multiplication followed by widening and binary64 addition. The four resident
singletons use 24 payload bytes and the two scratch cells use 12 more. -/
def mixProgram : Program MixOp Empty 0 4 := ⟨mulAddMixed LoTag HiTag .fp32 .fp64⟩

/-- The two input factors, addend and destination in their resident formats. -/
def MixOp.memory {V : StorageFormat → Type} (a b : V .fp32) (e : V .fp64) (z : Option (V .fp64)) :
    Mem (TypedMemory.Word V) :=
  ⟨[[some ⟨.fp32, a⟩], [some ⟨.fp32, b⟩], [some ⟨.fp64, e⟩], [z.map (Sigma.mk .fp64)]], 0⟩

/-- Launch the fixed typed program on two low-format factors and a high-format addend. -/
def runMulAddMixed {V : StorageFormat → Type} (price : MixOp → ℕ) (Ml : Machine (V .fp32))
    (Mh : Machine (V .fp64)) (c : V .fp32 → V .fp64) (τ : Tape (TypedMemory.Word V))
    (L : KernelLimits) (a b : V .fp32) (e : V .fp64) :=
  TypedMemory.run mixProgram (MixOp.model .fp32 .fp64 price Ml Mh c)
    ![.fp32, .fp32, .fp64, .fp64] L τ Fin.elim0 (MixOp.memory a b e none)

private theorem typed_eval {V : StorageFormat → Type} (price : MixOp → ℕ)
    (Ml : Machine (V .fp32)) (Mh : Machine (V .fp64)) (c : V .fp32 → V .fp64)
    (τ : Tape (TypedMemory.Word V)) (a b : V .fp32) (e : V .fp64) (indexValues : ℕ) :
    eval ((MixOp.model .fp32 .fp64 price Ml Mh c).machine.interp indexValues) τ mixProgram.body
      (Program.environment (r := 0) (b := 4) Fin.elim0) (MixOp.memory a b e none) =
      some (MixOp.memory a b e (some (Mh.add (c (Ml.mul a b)) e))) := by
  rfl

private theorem typed_admitted {V : StorageFormat → Type} (price : MixOp → ℕ)
    (Ml : Machine (V .fp32)) (Mh : Machine (V .fp64)) (c : V .fp32 → V .fp64)
    (a b : V .fp32) (e : V .fp64) (L : KernelLimits)
    (hi : 6 ≤ L.indexValues) (hm : 36 ≤ L.payloadBytes) (hw : 27 ≤ L.instructions) :
    mixProgram.checkBounds (MixOp.model .fp32 .fp64 price Ml Mh c).machine
      (MixOp.resources .fp32 .fp64 price) ![.fp32, .fp32, .fp64, .fp64]
      L Fin.elim0 (MixOp.memory a b e none) = .ok () := by
  rcases L with ⟨idx, bytes, gas⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hw
  rfl

/-- Six index values address the four resident and two scratch buffers. With 36 payload bytes
and 27 instructions, the launch returns the computed word, uses 12 scratch bytes and charges
the selected prices for multiplication, conversion and addition plus 24 bookkeeping steps. -/
theorem runMulAddMixed_result {V : StorageFormat → Type} (price : MixOp → ℕ)
    (Ml : Machine (V .fp32)) (Mh : Machine (V .fp64)) (c : V .fp32 → V .fp64)
    (τ : Tape (TypedMemory.Word V)) (a b : V .fp32) (e : V .fp64) (L : KernelLimits)
    (hi : 6 ≤ L.indexValues) (hm : 36 ≤ L.payloadBytes) (hw : 27 ≤ L.instructions) :
    ∃ out, runMulAddMixed price Ml Mh c τ L a b e = .ok out ∧
      out.mem.store.get 3 0 = some ⟨.fp64, Mh.add (c (Ml.mul a b)) e⟩ ∧ out.peak = 12 ∧
      (MixOp.resources .fp32 .fp64 price).work out.toSt.cost =
        24 + price (.lo .mul) + price .cast + price (.hi .add) := by
  let F := MixOp.model .fp32 .fp64 price Ml Mh c
  let R := MixOp.resources .fp32 .fp64 price
  let fs : Fin 4 → StorageFormat := ![.fp32, .fp32, .fp64, .fp64]
  let m := MixOp.memory a b e none
  let m' := MixOp.memory a b e (some (Mh.add (c (Ml.mul a b)) e))
  have hpeak : staticPeak R mixProgram Fin.elim0 = 12 := by
    rw [staticPeak_eq, R.queryReserve_of_zero (fun q => nomatch q), Nat.add_zero]
    rfl
  have hwork : Count.lift (A := ℕ) (fun _ _ => 1) (staticCost mixProgram Fin.elim0) = 27 := by
    simp [mixProgram, mulAddMixed, staticCost, stmtCost, useCost, Stmt.instrument, tally,
      IExp.evalList, IExp.eval, indexBookkeeping, operandBookkeeping, IExp.bookkeeping,
      Count.one, Count.lift_single]
  have hs : mixProgram.body.Straight := by trivial
  have hr : mixProgram.run (F.machine.interp L.indexValues) R fs τ Fin.elim0 m = some m' :=
    typed_eval price Ml Mh c τ a b e L.indexValues
  obtain ⟨out, ho, hmem, hpk, hcost⟩ := Program.exists_execBounded_of_straight
    (F := F.machine) (L := L) (R := R) (formats := fs) (d := Fin.elim0) hs hr
    (typed_admitted price Ml Mh c a b e L hi hm hw) (by rwa [hpeak]) (hwork ▸ hw)
  refine ⟨out, ?_, by rw [hmem]; rfl, hpk.trans hpeak, ?_⟩
  · change (do
      let st ← mixProgram.execBounded F.machine R fs L τ Fin.elim0 m
      unless TypedMemory.buffersFit fs st.mem do throw KernelFault.layout
      return st) = .ok out
    rw [ho]
    simp only [bind, Except.bind, hmem]
    rfl
  · rw [hcost]
    simp [ResourceModel.work, mixProgram, mulAddMixed, staticCost, stmtCost, useCost,
      Stmt.instrument, tally, IExp.evalList, IExp.eval, indexBookkeeping, operandBookkeeping,
      IExp.bookkeeping, Count.one, Count.lift_single, MixOp.resources, Tagged.inj, Has.inj]
    omega

/-- The typed multiply-add satisfies the two-precision error bound when the exact low
product and the high sum with the widened product are in their arithmetic ranges.
Each format has its own absolute allowance for underflow. -/
theorem exists_runMulAddMixed_of_mixedModel {V : StorageFormat → Type} (price : MixOp → ℕ)
    {Ml : Machine (V .fp32)} {Mh : Machine (V .fp64)} {c : V .fp32 → V .fp64}
    {dl : V .fp32 → ℝ} {dh : V .fp64 → ℝ} {sl sh : ℝ → Prop} {ul uh el eh : ℝ}
    (hl : MixedModel ul el dl Ml sl) (hh : MixedModel uh eh dh Mh sh)
    (hc : ∀ p, dh (c p) = dl p) (τ : Tape (TypedMemory.Word V)) (a b : V .fp32) (e : V .fp64)
    (hp : sl (dl a * dl b)) (hs : sh (dh (c (Ml.mul a b)) + dh e)) (L : KernelLimits)
    (hi : 6 ≤ L.indexValues) (hm : 36 ≤ L.payloadBytes) (hw : 27 ≤ L.instructions) :
    ∃ out v, runMulAddMixed price Ml Mh c τ L a b e = .ok out ∧
      out.mem.store.get 3 0 = some ⟨.fp64, v⟩ ∧
      |dh v - (dl a * dl b + dh e)| ≤
        uh * |dl a * dl b + dh e| + (1 + uh) * (ul * |dl a * dl b| + el) + eh := by
  obtain ⟨out, hrun, hout, _⟩ := runMulAddMixed_result price Ml Mh c τ a b e L hi hm hw
  refine ⟨out, _, hrun, hout, abs_mixed_le_of_errors hh.roundoff_nonneg (hl.mul a b hp) ?_⟩
  simpa only [← hc] using hh.add (c (Ml.mul a b)) e hs

end NLAlib.Ops.Examples
