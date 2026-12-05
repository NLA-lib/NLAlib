/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.BoundedIndex
public import NLAlib.Ops.CheckedLayout
public import NLAlib.Ops.Reference.Equivalence
public import NLAlib.Ops.Tools.Program

/-!
# Admission of finite-address Ops programs

Admission interprets the index and allocation structure of the source without allocating its
buffers or calling its primitives. Both arms of a query and every legal index result are
checked. For a fuelled loop, only rounds strictly below the cap evaluate the query, and the
continuation can also start at the cap. A successful launch executes the existing program
with its usual mixed-format checking and full instrumented accounting.

## Main results

* `NLAlib.Ops.Stmt.checkAccess` checks every source statement form against finite limits.
* `NLAlib.Ops.Program.execBounded` executes an admitted tree on the canonical evaluator.
-/

@[expose] public section

namespace NLAlib.Ops

/-- Extents in scalar words of the contiguous operand blocks touched by each primitive.
The operation implementation must respect its extents. Index queries use one word per operand. -/
structure OperandExtents (Op Tst : Type) where
  /-- Input and output lengths in operand order. -/
  operation : Op → List ℕ → List ℕ × List ℕ
  /-- Input lengths of Boolean queries. -/
  test : Tst → List ℕ → List ℕ

/-- Build the primitive extents directly from the same block functions used by the interpreter. -/
def OperandExtents.ofFns {Op Tst K : Type} (f : Op → BlockFn K)
    (test : Tst → List ℕ → List ℕ) : OperandExtents Op Tst :=
  ⟨fun o d => ((f o).inLens d, (f o).outLens d), test⟩

/-- Concrete primitives for bounded execution. Primitive functions receive only their declared
blocks and tape window. Queries receive only the words of their input blocks. -/
structure KernelMachine (Op Tst K : Type) where
  /-- Concrete operations including their input/output lengths and tape windows. -/
  operation : Op → BlockFn K
  /-- Input lengths for each Boolean query. -/
  testLens : Tst → List ℕ → List ℕ
  /-- Branch decision on the input words. -/
  test : Tst → List ℕ → List (List K) → Option Bool
  /-- Convert the input cells to an index. -/
  index : Tst → List K → Option ℕ
  /-- Admissible stored words and sampled tape values in this word model. -/
  wordFits : K → Bool
  /-- Checked by default. Select saturating subtraction for source algorithms using the
  natural-number encodings of size tests. -/
  subtraction : IndexSubtraction := .checked

/-- Primitive interpretation before imposing finite word and tape limits. This is the
interpretation to which an existing algorithm certificate applies. -/
def KernelMachine.abstractInterp {Op Tst K : Type} (F : KernelMachine Op Tst K) :
    Interp Op Tst K where
  call o := (F.operation o).apply
  test q d xs m := do F.test q d (← m.readBlocks xs (F.testLens q d))
  index q xs m := do F.index q (← m.readBlocks xs (List.replicate xs.length 1)).flatten

/-- The concrete block interpretation, checking the tape cursor and newly produced word values
at the primitive boundary. The same block function defines admission and execution. -/
def KernelMachine.interp {Op Tst K : Type} (F : KernelMachine Op Tst K) (limit : ℕ) :
    Interp Op Tst K where
  call o d xs ys τ m := do
    let f := F.operation o
    guard (f.win d = 0 ∨ (m.pos + f.win d < limit ∧ f.stream < limit))
    let checked := { f with fn := fun ds sampled inputs => do
      guard (sampled.all F.wordFits)
      let outputs ← f.fn ds sampled inputs
      guard (outputs.all (·.all F.wordFits))
      return outputs }
    checked.apply d xs ys τ m
  test q d xs m := do F.test q d (← m.readBlocks xs (F.testLens q d))
  index q xs m := do
    let v ← F.index q (← m.readBlocks xs (List.replicate xs.length 1)).flatten
    guard (v < limit)
    return v

/-- A deterministic block-function backend when all values of the carrier are legal words.
Examples include exact reals and a subtype of represented finite binary words. Numerical
partiality is expressed by the supplied block functions. -/
def KernelMachine.ofWordFns {Op K : Type} (ops : Op → BlockFn K)
    (subtraction : IndexSubtraction := .checked) : KernelMachine Op Empty K where
  operation := ops
  testLens q := nomatch q
  test q := nomatch q
  index q := nomatch q
  wordFits _ := true
  subtraction := subtraction

/-- A deterministic backend with no samples and a carrier of legal words retains its original
primitive interpretation exactly, including every arithmetic failure. Original total scalar
contracts therefore transfer without an assumption about a bounded run. -/
theorem KernelMachine.interp_ofWordFns {Op K : Type} (ops : Op → BlockFn K)
    (subtraction : IndexSubtraction) (limit : ℕ) (hwin : ∀ o d, (ops o).win d = 0) :
    (ofWordFns ops subtraction).interp limit = (Interp.ofFns ops : Interp Op Empty K) := by
  unfold interp Interp.ofFns
  congr 1
  · funext o d xs ys τ m
    simp [ofWordFns, hwin, BlockFn.apply]
  · funext q; exact nomatch q
  · funext q; exact nomatch q

/-- Erase finite checks from a successful primitive call, with identical destination memory
and tape position. -/
theorem KernelMachine.call_of_interp {Op Tst K : Type} (F : KernelMachine Op Tst K)
    (limit : ℕ) (o : Op) (d : List ℕ) (xs ys : List (ℕ × ℕ)) (τ : Tape K) (m m' : Mem K)
    (h : (F.interp limit).call o d xs ys τ m = some m') :
    F.abstractInterp.call o d xs ys τ m = some m' := by
  simp only [interp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  obtain ⟨hd, hl, bs, cs, hb, hf, hc, hr, hm⟩ := BlockFn.apply_eq_some_iff.mp h
  apply BlockFn.apply_eq_some_iff.mpr
  refine ⟨hd, hl, bs, cs, hb, ?_, hc, hr, hm⟩
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hf
  obtain ⟨_, _, outputs, ho, _, _, rfl⟩ := hf
  exact ho

/-- Forget the additional word, tape and index guards of a successful derivation. Finite
failures can remove derivations but every retained outcome keeps its complete accounting. -/
theorem KernelMachine.execution_of_interp {Op Tst K : Type} (F : KernelMachine Op Tst K)
    {limit : ℕ} {R : ResourceModel Op Tst} {τ : Tape K} {r b : ℕ} {p : Program Op Tst r b}
    {formats : Fin b → StorageFormat} {d : Fin r → ℕ} {m : Mem K} {out : Reference.State Op Tst K}
    (h : Reference.Execution p (F.interp limit) R formats τ d m out) :
    Reference.Execution p F.abstractInterp R formats τ d m out := by
  obtain ⟨ht, hl, raw, run, he⟩ := h
  refine ⟨ht, hl, raw, ?_, he⟩
  have hi : ∀ q xs m v, (F.interp limit).index q xs m = some v →
      F.abstractInterp.index q xs m = some v := by
    intro q xs m v hv
    simp only [interp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hv
    obtain ⟨bs, hb, z, hz, _, _, rfl⟩ := hv
    simp [abstractInterp, hb, hz]
  apply Reference.Derives.rec
    (motive_1 := fun s ρ a b _ => Reference.Derives F.abstractInterp R τ s ρ a b)
    (motive_2 := fun s ρ n a b _ => Reference.Repeats F.abstractInterp R τ s ρ n a b)
    (motive_3 := fun q ds xs s ρ n i a j b _ =>
      Reference.While F.abstractInterp R τ q ds xs s ρ n i a j b) (t := run)
  all_goals intros
  case skip => exact .skip _ _
  case seq => exact .seq (by assumption) (by assumption)
  case call =>
    exact .call (by assumption) (by assumption) (by assumption) (by assumption)
      (F.call_of_interp limit _ _ _ _ _ _ _ (by assumption)) (by assumption)
  case ite => exact .ite (by assumption) (by assumption) (by assumption) (by assumption)
  case loop => exact .loop (by assumption) (by assumption)
  case whileFuel => exact .whileFuel (by assumption) (by assumption) (by assumption)
  case bindIdx =>
    exact .bindIdx (by assumption) (by assumption) (hi _ _ _ _ (by assumption))
      (by assumption) (by assumption)
  case allocAs => exact .allocAs (by assumption) (by assumption)
  case frame => exact .frame (by assumption) (by assumption) (by assumption) (by assumption)
  case note => exact .note (by assumption)
  case zero => exact .zero _ _ _
  case succ => exact .succ (by assumption) (by assumption)
  case cap => exact .cap _ _ _ _ _ _ _
  case stop => exact .stop (by assumption) (by assumption) (by assumption)
  case step =>
    exact .step (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)

namespace Bounded

/-- Validate a word interval against the selected index type and actual buffer capacity.
Zero-length blocks have a representable base and may begin at the end of the buffer. -/
def checkBlocks (limit : ℕ) (shape : List ℕ) :
    List (ℕ × ℕ) → List ℕ → Except KernelFault Unit
  | [], [] => .ok ()
  | (b, off) :: args, n :: ns => do
    let some len := shape[b]? | throw .buffer
    unless off < limit ∧ b < limit ∧ (n = 0 ∨ off + n ≤ limit) do throw .index
    unless off + n ≤ len do throw .buffer
    checkBlocks limit shape args ns
  | _, _ => .error .layout

/-- A primitive block lies in a live buffer. Its base and every visited word fit the index
type. For an empty interval the base may be one past the last stored word. -/
def BlocksFit (limit : ℕ) (sh : List ℕ) (a : List (ℕ × ℕ)) (ns : List ℕ) : Prop :=
  List.Forall₂ (fun p n => ∃ len, sh[p.1]? = some len ∧ p.1 < limit ∧ p.2 < limit ∧
    p.2 + n ≤ len ∧ ∀ k < n, p.2 + k < limit) a ns

/-- Successful block checks certify the live buffer, representable handle and base, and
the capacity and representability of every visited word, for each operand. -/
theorem valid_of_checkBlocks (limit : ℕ) (shape : List ℕ) (a : List (ℕ × ℕ)) (ns : List ℕ)
    (h : checkBlocks limit shape a ns = .ok ()) :
    BlocksFit limit shape a ns := by
  induction a generalizing ns with
  | nil => cases ns <;> cases h; exact .nil
  | cons p a ih =>
    obtain ⟨b, off⟩ := p
    cases ns with
    | nil => contradiction
    | cons n ns =>
      simp only [checkBlocks, bind, Except.bind, throw] at h
      split at h <;> try contradiction
      rename_i len he
      split at h <;> try contradiction
      split at h <;> try contradiction
      exact .cons ⟨len, he, by omega, by omega, by omega, by intro k hk; omega⟩ (ih ns h)

/-- Evaluate one source index or report an index fault. -/
def value (subtraction : IndexSubtraction) (limit : ℕ) (ρ : Env) (e : IExp) :
    Except KernelFault ℕ :=
  (e.evalUnsigned limit ρ.idx subtraction).elim (.error .index) .ok

/-- Resolve operands, requiring representable offsets and live, representable handles. -/
def args (subtraction : IndexSubtraction) (limit : ℕ) (shape : List ℕ) (ρ : Env)
    (xs : List Operand) :
    Except KernelFault (List (ℕ × ℕ)) := xs.mapM fun a => do
  let some b := ρ.buf[a.buf]? | throw .buffer
  unless b < shape.length do throw .buffer
  unless b < limit do throw .index
  return (b, ← value subtraction limit ρ a.off)

/-- Deduct a charge before admitting the operation. -/
def charge (budget cost : ℕ) : Except KernelFault ℕ :=
  if cost ≤ budget then .ok (budget - cost) else .error .work

/-- Validate sequential rounds in increasing index order, threading the remaining budget. -/
def rounds (step : ℕ → ℕ → Except KernelFault ℕ) :
    ℕ → ℕ → ℕ → Except KernelFault ℕ
  | 0, _, gas => .ok gas
  | n + 1, i, gas => do rounds step n (i + 1) (← step i gas)

/-- Minimum remaining budget across possible index-query outcomes. -/
def alternatives (next : ℕ → Except KernelFault ℕ) :
    ℕ → ℕ → ℕ → Except KernelFault ℕ
  | 0, _, gas => .ok gas
  | n + 1, i, gas => do alternatives next n (i + 1) (min gas (← next i))

end Bounded

open Bounded

/-- Check index arithmetic, primitive block extents, scratch capacity and unit-cost instruction
work, returning the remaining budget. Branches share their entry budget. The host performs
the checks before entering the object program. -/
def Stmt.checkAccess {Op Tst : Type} (R : ResourceModel Op Tst) (E : OperandExtents Op Tst)
    (L : KernelLimits) (subtraction : IndexSubtraction) :
    Stmt Op Tst → Env → List ℕ → ℕ → ℕ → Except KernelFault ℕ
  | .skip, _, _, _, gas => charge gas 1
  | .abort, _, _, _, gas => .ok gas
  | .note _ t, ρ, sh, live, gas => t.checkAccess R E L subtraction ρ sh live gas
  | .seq s t, ρ, sh, live, gas => do
    let rem ← s.checkAccess R E L subtraction ρ sh live (← charge gas 1)
    t.checkAccess R E L subtraction ρ sh live rem
  | .call o ds xs ys, ρ, sh, live, gas => do
    let d ← ds.mapM (Bounded.value subtraction L.indexValues ρ)
    let (ins, outs) := E.operation o d
    checkBlocks L.indexValues sh (← Bounded.args subtraction L.indexValues sh ρ xs) ins
    checkBlocks L.indexValues sh (← Bounded.args subtraction L.indexValues sh ρ ys) outs
    unless live + R.workspace o d ≤ L.payloadBytes do throw .memory
    charge gas ((indexBookkeeping ds).length + (operandBookkeeping (xs ++ ys)).length + 1)
  | .ite q ds xs t e, ρ, sh, live, gas => do
    let d ← ds.mapM (Bounded.value subtraction L.indexValues ρ)
    checkBlocks L.indexValues sh (← Bounded.args subtraction L.indexValues sh ρ xs) (E.test q d)
    unless live + R.queryWorkspace q d ≤ L.payloadBytes do throw .memory
    let g ← charge gas ((indexBookkeeping ds).length + (operandBookkeeping xs).length + 2)
    let yes ← t.checkAccess R E L subtraction ρ sh live g
    return min yes (← e.checkAccess R E L subtraction ρ sh live g)
  | .loop bound body, ρ, sh, live, gas => do
    let n ← Bounded.value subtraction L.indexValues ρ bound
    let g ← charge gas (bound.bookkeeping.length + 1)
    Bounded.rounds (fun i fuel => do
      body.checkAccess R E L subtraction (ρ.pushIdx i) sh live (← charge fuel 1)) n 0 g
  | .frame ds xs body, ρ, sh, live, gas => do
    let d ← ds.mapM (Bounded.value subtraction L.indexValues ρ)
    let a ← Bounded.args subtraction L.indexValues sh ρ xs
    let g ← charge gas ((indexBookkeeping ds).length + (operandBookkeeping xs).length + 1)
    body.checkAccess R E L subtraction (Env.frame d a) sh live g
  | .allocAs fmt len body, ρ, sh, live, gas => do
    let n ← Bounded.value subtraction L.indexValues ρ len
    unless sh.length < L.indexValues do throw .index
    let bytes := live + n * fmt.bytes
    unless bytes ≤ L.payloadBytes do throw .memory
    let g ← charge gas (len.bookkeeping.length + 2)
    body.checkAccess R E L subtraction (ρ.pushBuf sh.length) (sh ++ [n]) bytes g
  | .bindIdx q xs bound body, ρ, sh, live, gas => do
    let n ← Bounded.value subtraction L.indexValues ρ bound
    let a ← Bounded.args subtraction L.indexValues sh ρ xs
    checkBlocks L.indexValues sh a (List.replicate xs.length 1)
    unless live + R.queryWorkspace q [] ≤ L.payloadBytes do throw .memory
    let g ← charge gas ((operandBookkeeping xs).length + bound.bookkeeping.length + 2)
    Bounded.alternatives (fun i => body.checkAccess R E L subtraction (ρ.pushIdx i) sh live g)
      (n + 1) 0 g
  | .whileFuel bound q ds xs body next, ρ, sh, live, gas => do
    let n ← Bounded.value subtraction L.indexValues ρ bound
    let addr := (indexBookkeeping ds).length + (operandBookkeeping xs).length
    let g ← charge gas (bound.bookkeeping.length + 1)
    let rem ← Bounded.rounds (fun i fuel => do
      let env := ρ.pushIdx i
      let d ← ds.mapM (Bounded.value subtraction L.indexValues env)
      checkBlocks L.indexValues sh (← Bounded.args subtraction L.indexValues sh env xs) (E.test q d)
      unless live + R.queryWorkspace q d ≤ L.payloadBytes do throw .memory
      body.checkAccess R E L subtraction env sh live (← charge fuel (addr + 2))) n 0 g
    let exitGas ← charge rem (addr + 1)
    Bounded.alternatives (fun j => next.checkAccess R E L subtraction (ρ.pushIdx j) sh live exitGas)
      (n + 1) 0 exitGas

/-- Resident payload, using the format of each buffer in the original program signature. -/
def Program.residentBytes {Op Tst K : Type} {r b : ℕ} (_p : Program Op Tst r b)
    (formats : Fin b → StorageFormat) (m : Mem K) : ℕ :=
  (List.ofFn fun i : Fin b => (formats i).bytes * m.store.len i).sum

/-- Source arithmetic, block extents, memory and instruction admission depend only on the
dimensions and layout. The same check is used by the finite launcher and by width selection. -/
def Program.checkDimensions {Op Tst : Type} {r b : ℕ} (p : Program Op Tst r b)
    (R : ResourceModel Op Tst) (E : OperandExtents Op Tst) (sub : IndexSubtraction)
    (L : KernelLimits) (d : Fin r → ℕ) (shape : List ℕ) (bytes : ℕ) : Except KernelFault Unit := do
  let env := Program.environment (b := b) d
  unless env.idx.all (· < L.indexValues) && env.buf.all (· < L.indexValues) do throw .index
  unless bytes ≤ L.payloadBytes do throw .memory
  discard <| p.body.checkAccess R E L sub env shape
    bytes L.instructions

/-- Check the initial word domain, payload, source indices, operand extents and budget before
executing any effect. -/
def Program.checkBounds {Op Tst K : Type} {r b : ℕ} (p : Program Op Tst r b)
    (F : KernelMachine Op Tst K) (R : ResourceModel Op Tst)
    (formats : Fin b → StorageFormat) (L : KernelLimits) (d : Fin r → ℕ)
    (m : Mem K) : Except KernelFault Unit := do
  unless m.store.length = b ∧ p.wellTyped R formats do throw .layout
  unless m.pos < L.indexValues do throw .index
  unless m.store.all (·.all (fun cell => cell.all F.wordFits)) do throw .execution
  p.checkDimensions R (.ofFns F.operation F.testLens) F.subtraction L d m.store.shape
    (p.residentBytes formats m)

/-- Checked entrypoint shared by programs of every signature. All resident buffers use their
declared formats. Canonical query reservation and the exact unit-weight instruction log are
checked on the returned outcome as well. -/
def Program.execBounded {Op Tst K : Type} {r b : ℕ} (p : Program Op Tst r b)
    (F : KernelMachine Op Tst K) (R : ResourceModel Op Tst)
    (formats : Fin b → StorageFormat) (L : KernelLimits) (τ : Tape K) (d : Fin r → ℕ)
    (m : Mem K) : Except KernelFault (Tools.CSt (Op ⊕ Bookkeeping) Tst K) := do
  p.checkBounds F R formats L d m
  let bytes := p.residentBytes formats m
  let some st := Tools.execProgramC p (F.interp L.indexValues) R formats τ d m | throw .execution
  unless bytes + st.peak ≤ L.payloadBytes do throw .memory
  unless st.log.length ≤ L.instructions do throw .work
  return st

/-- An accepted run has the canonical memory, log and peak and satisfies both finite budgets. -/
theorem Program.execution_of_execBounded {Op Tst K : Type} {r b : ℕ} {p : Program Op Tst r b}
    {F : KernelMachine Op Tst K} {R : ResourceModel Op Tst}
    {formats : Fin b → StorageFormat} {L : KernelLimits} {τ : Tape K} {d : Fin r → ℕ} {m : Mem K}
    {out : Tools.CSt (Op ⊕ Bookkeeping) Tst K}
    (hrun : p.execBounded F R formats L τ d m = .ok out) :
    Reference.Execution p (F.interp L.indexValues) R formats τ d m out.toSt ∧
      p.residentBytes formats m + out.peak ≤ L.payloadBytes ∧ out.log.length ≤ L.instructions := by
  unfold execBounded at hrun
  simp only [bind, Except.bind, pure, Except.pure, throw] at hrun
  split at hrun <;> try contradiction
  split at hrun <;> try contradiction
  split at hrun <;> try contradiction
  split at hrun <;> try contradiction
  cases hrun
  refine ⟨(Reference.execution_iff_exec ..).mpr ?_, by omega, by omega⟩
  rw [← Tools.map_toSt_execProgramC]
  exact Option.map_eq_some_iff.mpr ⟨_, by assumption, rfl⟩

/-- The ordinary word-memory result of a successful checked program. This also transfers
routine postconditions proved directly with the program logic. -/
theorem Program.eval_of_execBounded {Op Tst K : Type} {r b : ℕ} {p : Program Op Tst r b}
    {F : KernelMachine Op Tst K} {R : ResourceModel Op Tst}
    {formats : Fin b → StorageFormat} {L : KernelLimits} {τ : Tape K} {d : Fin r → ℕ} {m : Mem K}
    {out : Tools.CSt (Op ⊕ Bookkeeping) Tst K}
    (h : p.execBounded F R formats L τ d m = .ok out) :
    eval F.abstractInterp τ p.body (Program.environment (b := b) d) m = some out.mem := by
  have he := F.execution_of_interp (Program.execution_of_execBounded h).1
  have hrun := (Reference.execution_iff_exec ..).mp he
  have hm := exec_mem p F.abstractInterp R formats τ d m
  rw [hrun] at hm
  simpa [Ops.run, he.1, he.2.1, Tools.CSt.toSt] using hm.symm

/-- A total certificate yields a successful finite launch for every admitted input when its
original memory and full instruction bounds fit the limits and its primitive contracts hold on
the selected word model. Successful checked execution is a conclusion. -/
theorem Runs.exists_execBounded {Op Tst K : Type} {r b : ℕ} {P : Problem K r b}
    {p : Program Op Tst r b} {M : AccessModel Op Tst P} {S : Specification Op Tst P}
    (cert : Runs p M S) {L : KernelLimits} (F : KernelMachine Op Tst K)
    (d : Fin r → ℕ) (hd : P.valid d) (x : P.Input d) (τ : Tape K)
    (hI : M.contracts d x (F.interp L.indexValues))
    (ha : p.checkBounds F M.resources P.formats L d (P.initial d x) = .ok ())
    (hm : S.memory d ≤ L.payloadBytes)
    (hw : Count.lift (A := ℕ) (fun _ _ => 1) (S.budget d) ≤ L.instructions) :
    ∃ out, p.execBounded F M.resources P.formats L τ d (P.initial d x) = .ok out ∧
      S.good d x τ out.toSt.cost out.mem := by
  obtain ⟨st, he, _, hc, _, _, hmem, hgood⟩ := cert d hd x _ hI τ
  have hr := (Reference.execution_iff_exec ..).mp he
  rw [← Tools.map_toSt_execProgramC] at hr
  obtain ⟨out, hex, rfl⟩ := Option.map_eq_some_iff.mp hr
  have hb : p.residentBytes P.formats (P.initial d x) = P.initialBytes d x := by
    simp [Program.residentBytes, Problem.initialBytes, Problem.initial, Store.len]
  have hlen : out.log.length = Count.lift (A := ℕ) (fun _ _ => 1) out.toSt.cost := by
    have h := Tools.logWeight_eq (fun _ _ => 1) out.log
    simpa [Tools.logWeight, Tools.CSt.toSt] using h
  have hc' := ((Count.lift_mono (A := ℕ) (fun _ _ => 1)) hc).trans hw
  have hh : out.log.length ≤ L.instructions := hlen ▸ hc'
  have hm' : p.residentBytes P.formats (P.initial d x) + out.peak ≤ L.payloadBytes :=
    hb ▸ hmem.trans hm
  refine ⟨out, ?_, hgood⟩
  simp [Program.execBounded, ha, hex, hm', hh, bind, Except.bind, pure, Except.pure]

/-- A total certificate applies to the same successful bounded run when the concrete machine
satisfies the original access model's contracts. This transfers its postcondition and all five
resource claims for arbitrary program and operation signatures. -/
theorem Runs.bounds_of_execBounded {Op Tst K : Type} {r b : ℕ} {P : Problem K r b}
    {p : Program Op Tst r b} {M : AccessModel Op Tst P} {S : Specification Op Tst P}
    (cert : Runs p M S) {L : KernelLimits} {F : KernelMachine Op Tst K}
    {d : Fin r → ℕ} (hd : P.valid d) (x : P.Input d) (τ : Tape K)
    (hI : M.contracts d x F.abstractInterp)
    {out : Tools.CSt (Op ⊕ Bookkeeping) Tst K}
    (h : p.execBounded F M.resources P.formats L τ d (P.initial d x) = .ok out) :
    out.peak ≤ S.scratch d ∧ out.toSt.cost ≤ S.budget d ∧
      M.resources.work out.toSt.cost ≤ S.work d ∧ M.resources.span out.toSt.cost ≤ S.span d ∧
      P.initialBytes d x + out.peak ≤ S.memory d ∧ S.good d x τ out.toSt.cost out.mem := by
  obtain ⟨st, hex, hs⟩ := cert d hd x _ hI τ
  have he := F.execution_of_interp (Program.execution_of_execBounded h).1
  have eq := Reference.Execution.unique (I := F.abstractInterp) (R := M.resources)
    (τ := τ) hex he
  subst st
  exact hs

end NLAlib.Ops
