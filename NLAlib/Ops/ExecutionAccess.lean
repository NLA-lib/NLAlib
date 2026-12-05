/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.BoundedAccess

/-!
# Address safety along a reference execution

A source visit carries the memory and local environment at a statement or Boolean test.
Execution prefixes select the actual branch, iteration, lookup result and allocation handle.
For an accepted launch every reachable visit has safe index expressions and word intervals
in its own store, including sampled tape windows and the last false test of an early-exit loop.

## Main results

* `NLAlib.Ops.Program.accessSafe_of_execBounded` certifies each visit from the initial memory.
-/

@[expose] public section

namespace NLAlib.Ops.Reference

variable {Op Tst K : Type} {I : Interp Op Tst K} {R : ResourceModel Op Tst} {τ : Tape K}

private theorem shape_prefixes (I : Interp Op Tst K) (R : ResourceModel Op Tst) (τ : Tape K) :
    (∀ {s ρ a b}, Derives I R τ s ρ a b → b.mem.store.shape = a.mem.store.shape) ∧
    (∀ {s ρ n a b}, Repeats I R τ s ρ n a b → b.mem.store.shape = a.mem.store.shape) ∧
    ∀ {q ds xs t ρ n i a j b}, While I R τ q ds xs t ρ n i a j b →
      b.mem.store.shape = a.mem.store.shape ∧ i ≤ j ∧ j ≤ i + n := by
  let D := fun s ρ a b (_ : Derives I R τ s ρ a b) => b.mem.store.shape = a.mem.store.shape
  let P := fun s ρ n a b (_ : Repeats I R τ s ρ n a b) => b.mem.store.shape = a.mem.store.shape
  let W := fun q ds xs t ρ n i a j b (_ : While I R τ q ds xs t ρ n i a j b) =>
    b.mem.store.shape = a.mem.store.shape ∧ i ≤ j ∧ j ≤ i + n
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intros
    rename_i run
    first
    | apply Derives.rec (motive_1 := D) (motive_2 := P) (motive_3 := W) (t := run)
    | apply Repeats.rec (motive_1 := D) (motive_2 := P) (motive_3 := W) (t := run)
    | apply While.rec (motive_1 := D) (motive_2 := P) (motive_3 := W) (t := run)
  all_goals
    intros
    simp only [D, P, W, charge, called, allocated, released, Store.shape_pop, Store.shape_push]
      at *
  all_goals first | rfl | assumption | grind

/-- A completed source statement preserves the shape of the caller's store. -/
theorem Derives.shape_eq {s ρ a b} (h : Derives I R τ s ρ a b) :
    b.mem.store.shape = a.mem.store.shape := (shape_prefixes I R τ).1 h

/-- Completed iterations preserve the shape at entry to the loop. -/
theorem Repeats.shape_eq {s ρ n a b} (h : Repeats I R τ s ρ n a b) :
    b.mem.store.shape = a.mem.store.shape := (shape_prefixes I R τ).2.1 h

/-- An early-exit prefix preserves its shape and returns an index within its fuel interval. -/
theorem While.shape_and_bounds {q ds xs t ρ n i a j b} (h : While I R τ q ds xs t ρ n i a j b) :
    b.mem.store.shape = a.mem.store.shape ∧ i ≤ j ∧ j ≤ i + n := (shape_prefixes I R τ).2.2 h

/-- A point at which source expressions or words are evaluated, with its actual local state. -/
inductive AccessPoint (Op Tst K : Type) where
  /-- Enter a source statement. -/
  | stmt (s : Stmt Op Tst) (ρ : Env) (m : Mem K)
  /-- Evaluate a Boolean query, including a loop's final false query. -/
  | test (q : Tst) (ds : List IExp) (xs : List Operand) (ρ : Env) (m : Mem K)
  /-- A word read from a primitive's sampled tape window. -/
  | sample (stream pos : ℕ)

/-- The address obligations at a statement or a test, interpreted in its current store. -/
def AccessPoint.Safe (E : OperandExtents Op Tst) (lim : ℕ) (sub : IndexSubtraction) :
    AccessPoint Op Tst K → Prop
  | .stmt s ρ m => s.AccessSafe E lim sub ρ m.store.shape
  | .test q ds xs ρ m => Bounded.QueryFits E lim sub q ds xs ρ m.store.shape
  | .sample stream pos => stream < lim ∧ pos < lim

/-- One descent into a source execution. Completed prefixes use the ordinary reference rules.
A prefix of `i` fuelled rounds returning `i` ran all those rounds without an early exit. -/
inductive Enters (ops : Op → BlockFn K) (I : Interp Op Tst K) (R : ResourceModel Op Tst)
    (τ : Tape K) :
    AccessPoint Op Tst K → AccessPoint Op Tst K → Prop where
  /-- Enter the first statement of a sequence. -/
  | seqLeft {s t ρ m} : Enters ops I R τ (.stmt (.seq s t) ρ m) (.stmt s ρ m)
  /-- Enter the second statement in the memory left by the first. -/
  | seqRight {s t ρ a b} (hs : Derives I R τ s ρ a b) :
      Enters ops I R τ (.stmt (.seq s t) ρ a.mem) (.stmt t ρ b.mem)
  /-- A successful primitive samples every word of its declared tape window. -/
  | sample {o ds xs ys ρ m d a b out k} (hd : IExp.evalList ρ.idx ds = some d)
      (hx : Operand.evalList ρ xs = some a) (hy : Operand.evalList ρ ys = some b)
      (hc : I.call o d a b τ m = some out) (hk : k < (ops o).win d) :
      Enters ops I R τ (.stmt (.call o ds xs ys) ρ m) (.sample (ops o).stream (m.pos + k))
  /-- Reach a conditional's query. -/
  | branchTest {q ds xs s t ρ m} :
      Enters ops I R τ (.stmt (.ite q ds xs s t) ρ m) (.test q ds xs ρ m)
  /-- Enter the branch chosen by the actual query. -/
  | branch {q ds xs s t ρ m d args v} (hd : IExp.evalList ρ.idx ds = some d)
      (hx : Operand.evalList ρ xs = some args) (hv : I.test q d args m = some v) :
      Enters ops I R τ (.stmt (.ite q ds xs s t) ρ m) (.stmt (if v then s else t) ρ m)
  /-- Enter a counted round after the previous rounds have run. -/
  | round {bound t ρ n i a b} (hn : bound.eval ρ.idx = some n) (hi : i < n)
      (hp : Repeats I R τ t ρ i a b) :
      Enters ops I R τ (.stmt (.loop bound t) ρ a.mem) (.stmt t (ρ.pushIdx i) b.mem)
  /-- Reach the next test before the fuel cap. -/
  | whileTest {bound q ds xs t k ρ n i a b} (hn : bound.eval ρ.idx = some n) (hi : i < n)
      (hp : While I R τ q ds xs t ρ i 0 a i b) :
      Enters ops I R τ (.stmt (.whileFuel bound q ds xs t k) ρ a.mem)
        (.test q ds xs (ρ.pushIdx i) b.mem)
  /-- A true test enters the round body in the same memory. -/
  | whileBody {bound q ds xs t k ρ n i a b d args} (hn : bound.eval ρ.idx = some n) (hi : i < n)
      (hp : While I R τ q ds xs t ρ i 0 a i b)
      (hd : IExp.evalList (ρ.pushIdx i).idx ds = some d)
      (hx : Operand.evalList (ρ.pushIdx i) xs = some args)
      (hv : I.test q d args b.mem = some true) :
      Enters ops I R τ (.stmt (.whileFuel bound q ds xs t k) ρ a.mem) (.stmt t (ρ.pushIdx i) b.mem)
  /-- Enter the continuation at the returned exit index. -/
  | whileNext {bound q ds xs t k ρ n j a b} (hn : bound.eval ρ.idx = some n)
      (hp : While I R τ q ds xs t ρ n 0 a j b) :
      Enters ops I R τ (.stmt (.whileFuel bound q ds xs t k) ρ a.mem) (.stmt k (ρ.pushIdx j) b.mem)
  /-- Enter an index-query body with the number read from the live operands. -/
  | bindIdx {q xs bound t ρ m n args i} (hn : bound.eval ρ.idx = some n)
      (hx : Operand.evalList ρ xs = some args) (hv : I.index q args m = some i) (hi : i ≤ n) :
      Enters ops I R τ (.stmt (.bindIdx q xs bound t) ρ m) (.stmt t (ρ.pushIdx i) m)
  /-- Enter a fresh allocation in the enlarged store. -/
  | alloc {fmt len t ρ m n} (hn : len.eval ρ.idx = some n) :
      Enters ops I R τ (.stmt (.allocAs fmt len t) ρ m)
        (.stmt t (ρ.pushBuf m.store.length) ⟨m.store.push n, m.pos⟩)
  /-- A frame uses the ordinary evaluated dimensions and live resolved operands. -/
  | frame {ds xs t ρ m d args} (hd : IExp.evalList ρ.idx ds = some d)
      (hx : Operand.evalList ρ xs = some args) (hl : m.Live args) :
      Enters ops I R τ (.stmt (.frame ds xs t) ρ m) (.stmt t (Env.frame d args) m)
  /-- An annotation enters its body directly. -/
  | note {n t ρ m} : Enters ops I R τ (.stmt (.note n t) ρ m) (.stmt t ρ m)

/-- Access safety is preserved at the actual memory and environment of every descent. -/
theorem Enters.safe {E : OperandExtents Op Tst} {lim : ℕ} {sub : IndexSubtraction}
    {F : KernelMachine Op Tst K} {a b : AccessPoint Op Tst K}
    (h : Enters F.operation (F.interp lim) R τ a b) (ha : a.Safe E lim sub) :
    b.Safe E lim sub := by
  cases h with
  | seqLeft => exact ha.1
  | seqRight hp =>
    simpa only [AccessPoint.Safe, (shape_prefixes (F.interp lim) R τ).1 hp] using ha.2
  | sample _ _ _ hc hk =>
    simp only [KernelMachine.interp, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨_, hg, _⟩ := hc
    unfold guard at hg
    split at hg <;> try contradiction
    rename_i window
    rcases window with hz | ⟨hend, hstream⟩
    · omega
    · exact ⟨hstream, by omega⟩
  | branchTest => exact ha.1
  | branch _ _ _ => split <;> first | exact ha.2.1 | exact ha.2.2
  | round hn hi hp =>
    obtain ⟨_, hv, _, hs⟩ := ha
    cases hv.symm.trans hn
    simpa only [AccessPoint.Safe, (shape_prefixes (F.interp lim) R τ).2.1 hp] using hs _ hi
  | whileTest hn hi hp =>
    obtain ⟨_, hv, _, hs, _⟩ := ha
    cases hv.symm.trans hn
    simpa only [AccessPoint.Safe, ((shape_prefixes (F.interp lim) R τ).2.2 hp).1] using (hs _ hi).1
  | whileBody hn hi hp _ _ _ =>
    obtain ⟨_, hv, _, hs, _⟩ := ha
    cases hv.symm.trans hn
    simpa only [AccessPoint.Safe, ((shape_prefixes (F.interp lim) R τ).2.2 hp).1] using (hs _ hi).2
  | whileNext hn hp =>
    obtain ⟨_, hv, _, _, hs⟩ := ha
    cases hv.symm.trans hn
    obtain ⟨he, _, hj⟩ := (shape_prefixes (F.interp lim) R τ).2.2 hp
    simpa only [AccessPoint.Safe, he] using hs _ (by simpa using hj)
  | bindIdx hn _ _ hi =>
    obtain ⟨_, _, hv, _, _, _, hs⟩ := ha
    cases hv.symm.trans hn
    exact hs _ hi
  | alloc hn =>
    obtain ⟨_, hv, _, _, hs⟩ := ha
    cases hv.symm.trans hn
    simp only [AccessPoint.Safe, Store.shape_push]
    simpa only [Store.shape, List.length_map] using hs
  | frame hd hx _ =>
    obtain ⟨_, _, ⟨hv, _⟩, ⟨hw, _⟩, hs⟩ := ha
    cases hv.symm.trans hd
    cases hw.symm.trans hx
    exact hs
  | note => exact ha

end NLAlib.Ops.Reference

namespace NLAlib.Ops

/-- Every statement and test reached by an accepted program has safe index intermediates,
live handles, and representable in-bounds read and write intervals in its current memory.
Sampled stream numbers and tape positions also fit. The ordinary execution has the same outcome. -/
theorem Program.accessSafe_of_execBounded {Op Tst K : Type} {r b : ℕ} {p : Program Op Tst r b}
    {F : KernelMachine Op Tst K} {R : ResourceModel Op Tst} {formats : Fin b → StorageFormat}
    {L : KernelLimits} {τ : Tape K} {d : Fin r → ℕ} {m : Mem K}
    {out : Tools.CSt (Op ⊕ Bookkeeping) Tst K}
    (hrun : p.execBounded F R formats L τ d m = .ok out) :
    Reference.Execution p F.abstractInterp R formats τ d m out.toSt ∧
      ∀ point, Relation.ReflTransGen (Reference.Enters F.operation (F.interp L.indexValues) R τ)
        (.stmt p.body (Program.environment (b := b) d) m) point →
        point.Safe (.ofFns F.operation F.testLens) L.indexValues F.subtraction := by
  refine ⟨F.execution_of_interp (execution_of_execBounded hrun).1, fun point h => ?_⟩
  induction h with
  | refl =>
    cases hc : p.checkBounds F R formats L d m with
    | error e => simp [execBounded, hc, bind, Except.bind] at hrun
    | ok u => cases u; exact accessSafe_of_checkBounds hc
  | tail _ h ih => exact h.safe ih

end NLAlib.Ops
