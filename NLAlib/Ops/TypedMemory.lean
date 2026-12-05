/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.ScratchFormat

/-!
# Format-indexed values for checked Ops programs

A model assigns a Lean type to each storage format. Primitive inputs, outputs and queries
are indexed by the operand signatures in its resource model. An operation chooses its
arithmetic independently of its operand formats. Erasure targets the existing block executor.

## Main results

* `NLAlib.Ops.TypedMemory.read_pack` recovers a typed tuple after erasure.
* `NLAlib.Ops.TypedMemory.checked_of_run` recovers the bounded execution and exit formats.
* `NLAlib.Ops.TypedMemory.eval_of_run` recovers the original program's ordinary execution.
-/

@[expose] public section

namespace NLAlib.Ops.TypedMemory

variable {V : StorageFormat → Type} {Op Tst : Type}

/-- A runtime cell carries its storage format even when two formats share a payload type. -/
abbrev Word (V : StorageFormat → Type) := Sigma V

/-- Recover the payload at the requested format, checking the whole format tag. -/
def read (f : StorageFormat) (x : Word V) : Option (V f) :=
  if h : x.1 = f then some (h ▸ x.2) else none

/-- Heterogeneous tuples of contiguous blocks in operand order. -/
def Blocks (V : StorageFormat → Type) : List StorageFormat → Type
  | [] => Unit
  | f :: fs => List (V f) × Blocks V fs

/-- Erase typed output blocks for a write through the ordinary Ops block interface. -/
def pack : {fs : List StorageFormat} → Blocks V fs → List (List (Word V))
  | [], _ => []
  | f :: _, (xs, rest) => xs.map (Sigma.mk f) :: pack rest

/-- Check arity and every input word before giving a primitive its operands. -/
def readBlocks : (fs : List StorageFormat) → List (List (Word V)) → Option (Blocks V fs)
  | [], [] => some ()
  | f :: fs, xs :: ys => do return (← xs.mapM (read f), ← readBlocks fs ys)
  | _, _ => none

/-- Reading a block at its original format recovers each payload. -/
theorem read_map (f : StorageFormat) (xs : List (V f)) :
    (xs.map (Sigma.mk f)).mapM (read (V := V) f) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.mapM_cons, show read f (Sigma.mk f x) = some x from dif_pos rfl, ih]
    rfl

/-- Packing followed by a read at the declared formats returns the original typed blocks. -/
theorem read_pack {fs : List StorageFormat} (xs : Blocks V fs) :
    readBlocks fs (pack xs) = some xs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases xs with ⟨ys, rest⟩
    change ((ys.map (Sigma.mk f)).mapM (read f) >>= fun as =>
      readBlocks fs (@pack V fs rest) >>= fun bs => some (as, bs)) = some (ys, rest)
    rw [read_map, ih rest]
    rfl

/-- Construct a caller buffer at one fixed format, preserving uninitialized cells. -/
def buffer (f : StorageFormat) (xs : Buf (V f)) : Buf (Word V) :=
  xs.map (Option.map (Sigma.mk f))

/-- Every initialized cell in each resident buffer has its declared tag. -/
def buffersFit {b : ℕ} (formats : Fin b → StorageFormat) (m : Mem (Word V)) : Bool :=
  m.store.length == b && (m.store.zip (List.ofFn formats)).all fun (xs, f) =>
    xs.all fun x => x.all fun word => word.1 == f

/-- Every successful lookup in a validated resident store has its buffer's declared format. -/
theorem format_of_get {b : ℕ} {formats : Fin b → StorageFormat} {m : Mem (Word V)}
    (hm : buffersFit formats m = true) (i : Fin b) {j : ℕ} {x : Word V}
    (hx : m.store.get i j = some x) : x.1 = formats i := by
  obtain ⟨_, hs⟩ := Bool.and_eq_true_iff.mp hm
  unfold Store.get at hx
  obtain ⟨buf, hb, hc⟩ := Option.bind_eq_some_iff.mp hx
  have hz : (m.store.zip (List.ofFn formats))[i.val]? = some (buf, formats i) :=
    List.getElem?_zip_eq_some.mpr ⟨hb, by simp⟩
  have ha := List.all_eq_true.mp hs _ (List.mem_of_getElem? hz)
  have hj : buf[j]? = some (some x) := by
    cases h : buf[j]? with
    | none => simp [h] at hc
    | some v => simpa [h] using congrArg some hc
  exact beq_iff_eq.mp (List.all_eq_true.mp ha _ (List.mem_of_getElem? hj))

/-- A partial primitive with typed inputs, tape window and outputs. -/
structure Block (V : StorageFormat → Type) (sig : OperandSignature) where
  /-- Number of dimension arguments. -/
  nd : ℕ := 0
  /-- Tape stream. -/
  stream : ℕ := 0
  /-- Number of samples consumed. -/
  win : List ℕ → ℕ := fun _ => 0
  /-- Format of each consumed sample. -/
  sample : StorageFormat := .cell
  /-- Per-operand input extents. -/
  inLens : List ℕ → List ℕ
  /-- Per-operand output extents. -/
  outLens : List ℕ → List ℕ
  /-- Computation including the model's conversions, rounding and failure conditions. -/
  fn : List ℕ → List (V sample) → Blocks V sig.inputs → Option (Blocks V sig.outputs)

/-- Compile a primitive to the block executor. Output tags come from its signature. -/
def Block.erase {sig : OperandSignature} (B : Block V sig) : BlockFn (Word V) where
  nd := B.nd
  stream := B.stream
  win := B.win
  inLens := B.inLens
  outLens := B.outLens
  fn d samples xs := do
    return pack (← B.fn d (← samples.mapM (read B.sample)) (← readBlocks sig.inputs xs))

/-- On the declared input and sample formats the erased primitive returns exactly the
tagged outputs of the typed computation, including its failure cases. -/
theorem Block.erase_fn {sig : OperandSignature} (B : Block V sig) (d : List ℕ)
    (samples : List (V B.sample)) (xs : Blocks V sig.inputs) :
    B.erase.fn d (samples.map (Sigma.mk B.sample)) (pack xs) =
      (B.fn d samples xs).map pack := by
  simp only [erase, read_map, read_pack]
  change (B.fn d samples xs).bind (fun ys => some (pack ys)) = _
  cases B.fn d samples xs <;> rfl

/-- Forget a constant format on a tuple to call a homogeneous backend. -/
def uniformInputs {α : Type} (f : StorageFormat) : (args : List α) →
    Blocks V (args.map fun _ => f) → List (List (V f))
  | [], _ => []
  | _ :: args, (xs, rest) => xs :: uniformInputs f args rest

/-- Assign the output format of a homogeneous backend after checking its operand count. -/
def uniformOutputs {α : Type} (f : StorageFormat) : (args : List α) →
    List (List (V f)) → Option (Blocks V (args.map fun _ => f))
  | [], [] => some ()
  | _ :: args, xs :: ys => do return (xs, ← uniformOutputs f args ys)
  | _, _ => none

/-- Use an existing single-format arithmetic operation on typed operands and samples. -/
def Block.uniform (f : StorageFormat) (sig : OperandSignature) (op : BlockFn (V f)) :
    Block V ⟨sig.inputs.map (fun _ => f), sig.outputs.map (fun _ => f)⟩ where
  nd := op.nd
  stream := op.stream
  win := op.win
  sample := f
  inLens := op.inLens
  outLens := op.outLens
  fn d samples xs := do
    uniformOutputs f sig.outputs (← op.fn d samples (uniformInputs f sig.inputs xs))

/-- Operations and queries sharing the signatures and prices of a resource model. -/
structure Model (V : StorageFormat → Type) {Op Tst : Type} (R : ResourceModel Op Tst) where
  /-- Typed operation implementations. -/
  operation : (o : Op) → Block V (R.operation o)
  /-- Extents of the blocks read by a predicate. -/
  testLens : Tst → List ℕ → List ℕ
  /-- Branch on the declared operands. -/
  test : (q : Tst) → List ℕ → Blocks V (R.testInputs q) → Option Bool
  /-- Read one cell per declared operand and produce a dimension subject to the index limit. -/
  index : (q : Tst) → Blocks V (R.indexInputs q) → Option ℕ
  /-- Additional admissibility conditions for stored or sampled words of each format. -/
  wordFits : (f : StorageFormat) → V f → Bool := fun _ _ => true
  /-- Index subtraction convention of the program. -/
  subtraction : IndexSubtraction := .checked

variable {R : ResourceModel Op Tst}

/-- Compile all primitive interfaces, retaining the existing checked index and word guards. -/
def Model.machine (F : Model V R) : KernelMachine Op Tst (Word V) where
  operation o := (F.operation o).erase
  testLens := F.testLens
  test q d xs := do F.test q d (← readBlocks (R.testInputs q) xs)
  index q xs := do F.index q (← readBlocks (R.indexInputs q) (xs.map List.singleton))
  wordFits x := F.wordFits x.1 x.2
  subtraction := F.subtraction

/-- Resolve abstract scratch and run on the bounded executor, validating imported and
returned memory against the caller's declaration. The returned log retains all prices. -/
def run {r b : ℕ} (p : Program Op Tst r b) (F : Model V R)
    (formats : Fin b → StorageFormat) (L : KernelLimits) (τ : Tape (Word V)) (d : Fin r → ℕ)
    (m : Mem (Word V)) : Except KernelFault (Tools.CSt (Op ⊕ Bookkeeping) Tst (Word V)) := do
  unless buffersFit formats m do throw .layout
  let resolved : Program Op Tst r b := ⟨p.body.resolveScratch R b⟩
  let out ← resolved.execBounded F.machine R formats L τ d m
  unless buffersFit formats out.mem do throw .layout
  return out

/-- Recover the canonical bounded execution for the resolved tree, and the format checks
on every resident cell at the two program boundaries. -/
theorem checked_of_run {r b : ℕ} {p : Program Op Tst r b} {F : Model V R}
    {formats : Fin b → StorageFormat} {L : KernelLimits} {τ : Tape (Word V)} {d : Fin r → ℕ}
    {m : Mem (Word V)} {out} (h : run p F formats L τ d m = .ok out) :
    buffersFit formats m = true ∧ buffersFit formats out.mem = true ∧
    (Program.mk (r := r) (b := b) (p.body.resolveScratch R b)).execBounded
      F.machine R formats L τ d m = .ok out := by
  unfold run at h
  simp only [bind, Except.bind, pure, Except.pure, throw] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  grind

/-- A successful launch evaluates the original tree with identical memory and tape position. -/
theorem eval_of_run {r b : ℕ} {p : Program Op Tst r b} {F : Model V R}
    {formats : Fin b → StorageFormat} {L : KernelLimits} {τ : Tape (Word V)} {d : Fin r → ℕ}
    {m : Mem (Word V)} {out} (h : run p F formats L τ d m = .ok out) :
    eval F.machine.abstractInterp τ p.body (Program.environment (b := b) d) m = some out.mem := by
  simpa only [Stmt.eval_resolveScratch] using Program.eval_of_execBounded (checked_of_run h).2.2

end NLAlib.Ops.TypedMemory
