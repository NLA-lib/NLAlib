/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Exec

/-!
# Higher-level loops and recursive procedures

Core fragments keep their ordinary Ops semantics. A Boolean loop tests in the caller's
environment. Named calls frame evaluated dimensions and buffer views, sharing memory with the
caller. A finite unfolding height bounds control nesting, including successive loop unfoldings.
It is a bound on the translation, separate from the work and payload of the resulting Ops tree.

## Main results

* `NLAlib.Ops.Control.eval_lower` identifies core and high-level results at a fixed height.
* `NLAlib.Ops.Control.Executes` describes finite returns and faults without a program-supplied cap.
-/

@[expose] public section

namespace NLAlib.Ops

/-- Use a single comparison of two unsigned dimensions as the query language. Scalar calls
retain the supplied interpreter; the comparison has no memory operands. -/
def Interp.withDimensionLT {Op Tst K : Type} (I : Interp Op Tst K) : Interp Op Unit K where
  call := I.call
  test _ ds xs _ := match ds, xs with
    | [a, b], [] => some (a < b)
    | _, _ => none
  index _ _ _ := none

/-- Control above the existing primitive and query signatures. -/
inductive Control (Proc Op Tst : Type) where
  /-- Execute an ordinary Ops statement. -/
  | core (body : Stmt Op Tst)
  /-- Run the left statement before the right one. -/
  | seq (first next : Control Proc Op Tst)
  /-- Branch on an ordinary Ops test. -/
  | branch (q : Tst) (dims : List IExp) (args : List Operand) (yes no : Control Proc Op Tst)
  /-- Repeat while the test returns true, reevaluating it in the updated memory. -/
  | whileDo (q : Tst) (dims : List IExp) (args : List Operand) (body : Control Proc Op Tst)
  /-- Call the named procedure at the given dimensions and operand views. -/
  | invoke (name : Proc) (dims : List IExp) (args : List Operand)
  /-- Allocate a scoped buffer for a high-level body. -/
  | allocAs (format : StorageFormat) (length : IExp) (body : Control Proc Op Tst)

/-- A procedure's frame signature and body. Names may refer to the same or another procedure. -/
structure Procedure (Proc Op Tst : Type) where
  /-- Number of explicit index dimensions. -/
  dimensions : ℕ
  /-- Number of buffer operands. -/
  operands : ℕ
  /-- Body in the callee frame. -/
  body : Control Proc Op Tst

namespace Control

variable {Proc Op Tst K : Type}

/-- A real return, a source fault or an inconclusive finite unfolding. -/
inductive Result (K : Type) where
  /-- Successful return with the resulting memory. -/
  | returned (m : Mem K)
  /-- A primitive, lookup, arithmetic or frame condition failed. -/
  | fault
  /-- The bound was reached before the next control node could be inspected. -/
  | exhausted

/-- Forget the diagnostic when comparing against the core's partial evaluator. -/
def Result.memory : Result K → Option (Mem K)
  | .returned m => some m
  | .fault | .exhausted => none

/-- Interpret failure from an atomic core action. -/
def fromOption : Option (Mem K) → Result K
  | some m => .returned m
  | none => .fault

/-- Continue only after a successful return. -/
def andThen (r : Result K) (f : Mem K → Result K) : Result K :=
  match r with
  | .returned m => f m
  | .fault => .fault
  | .exhausted => .exhausted

/-- Resolve a callee frame with the ordinary Ops liveness check. -/
def inFrame (ρ : Env) (m : Mem K) (ds : List IExp) (xs : List Operand) : Option Env := do
  let d ← IExp.evalList ρ.idx ds
  let a ← Operand.evalList ρ xs
  if m.Live a then some (Env.frame d a) else none

/-- Look up a procedure and check its static frame arity before evaluating a call. -/
def resolve (defs : Proc → Option (Procedure Proc Op Tst)) (p : Proc)
    (ds : List IExp) (xs : List Operand) : Option (Control Proc Op Tst) := do
  let f ← defs p
  if ds.length = f.dimensions ∧ xs.length = f.operands then some f.body else none

/-- Interpret a finite unfolding. Exhaustion propagates through sequences, calls and loops. -/
def run (defs : Proc → Option (Procedure Proc Op Tst)) (I : Interp Op Tst K) (τ : Tape K) :
    ℕ → Control Proc Op Tst → Env → Mem K → Result K
  | 0, _, _, _ => .exhausted
  | n + 1, s, ρ, m =>
    let recRun := run defs I τ n
    match s with
    | .core t => fromOption (eval I τ t ρ m)
    | .seq t k => andThen (recRun t ρ m) (recRun k ρ)
    | .branch q ds xs t e =>
      match I.testAt q ds xs ρ m with
      | none => .fault
      | some b => recRun (if b then t else e) ρ m
    | .whileDo q ds xs t =>
      match I.testAt q ds xs ρ m with
      | none => .fault
      | some false => .returned m
      | some true => andThen (recRun t ρ m) (recRun (.whileDo q ds xs t) ρ)
    | .invoke p ds xs =>
      match resolve defs p ds xs, inFrame ρ m ds xs with
      | some t, some env => recRun t env m
      | _, _ => .fault
    | .allocAs _ len t =>
      match len.eval ρ.idx with
      | none => .fault
      | some k => andThen (recRun t (ρ.pushBuf m.store.length) ⟨m.store.push k, m.pos⟩)
          (fun r => .returned ⟨r.store.pop, r.pos⟩)

/-- Translate a finite unfolding to ordinary Ops. At the frontier the tree explicitly aborts.
An empty procedure table entry or an arity mismatch also aborts. -/
def lower (defs : Proc → Option (Procedure Proc Op Tst)) : ℕ → Control Proc Op Tst → Stmt Op Tst
  | 0, _ => .abort
  | n + 1, s =>
    let emit := lower defs n
    match s with
    | .core t => t
    | .seq t k => .seq (emit t) (emit k)
    | .branch q ds xs t e => .ite q ds xs (emit t) (emit e)
    | .whileDo q ds xs t => .ite q ds xs (.seq (emit t) (emit (.whileDo q ds xs t))) .skip
    | .invoke p ds xs =>
      match resolve defs p ds xs with
      | some t => .frame ds xs (emit t)
      | none => .abort
    | .allocAs fmt len t => .allocAs fmt len (emit t)

private theorem memory_andThen (r : Result K) (f : Mem K → Result K) :
    (andThen r f).memory = r.memory.bind (fun m => (f m).memory) := by cases r <;> rfl

private theorem eval_ite (I : Interp Op Tst K) (τ : Tape K) (q : Tst)
    (ds : List IExp) (xs : List Operand) (t e : Stmt Op Tst) (ρ : Env) (m : Mem K) :
    eval I τ (.ite q ds xs t e) ρ m =
      (I.testAt q ds xs ρ m).bind (fun b => eval I τ (if b then t else e) ρ m) := by
  simp only [eval, Interp.testAt]
  cases IExp.evalList ρ.idx ds <;> cases Operand.evalList ρ xs <;> try rfl
  simp only [Option.bind_some]
  congr 1
  funext b
  cases b <;> rfl

/-- Translation preserves the complete returned memory, including caller data and tape cursor. -/
theorem eval_lower (defs : Proc → Option (Procedure Proc Op Tst)) (I : Interp Op Tst K)
    (τ : Tape K) (n : ℕ) (s : Control Proc Op Tst) (ρ : Env) (m : Mem K) :
    eval I τ (lower defs n s) ρ m = (run defs I τ n s ρ m).memory := by
  induction n generalizing s ρ m with
  | zero => rfl
  | succ n ih =>
    cases s with
    | core t => simp only [lower, run]; cases eval I τ t ρ m <;> rfl
    | seq t k => simp only [lower, run, eval, ih, memory_andThen]
    | branch q ds xs t e =>
      simp only [lower, run, eval_ite]
      cases I.testAt q ds xs ρ m with
      | none => rfl
      | some b => cases b <;> apply ih
    | whileDo q ds xs t =>
      simp only [lower, run, eval_ite]
      cases I.testAt q ds xs ρ m with
      | none => rfl
      | some b =>
        cases b with
        | false => rfl
        | true =>
          change (eval I τ (lower defs n t) ρ m).bind _ = _
          rw [memory_andThen, ih]
          congr 1
          funext μ
          exact ih _ _ μ
    | invoke p ds xs =>
      simp only [lower, run]
      cases resolve defs p ds xs with
      | none => rfl
      | some t =>
        cases hd : IExp.evalList ρ.idx ds <;> cases ha : Operand.evalList ρ xs <;>
          simp [eval, inFrame, hd, ha, Result.memory]
        split <;> simp [*, Result.memory]
    | allocAs fmt len t =>
      cases hv : len.eval ρ.idx with
      | none => simp [lower, run, eval, hv, Result.memory]
      | some k =>
        simp only [lower, run, eval, hv, Option.bind_some, ih, memory_andThen]
        cases run defs I τ n t (ρ.pushBuf m.store.length) ⟨m.store.push k, m.pos⟩ <;> rfl

/-- A conclusive result is preserved by a more generous unfolding. -/
def Stable (a b : Result K) : Prop := a ≠ .exhausted → b = a

private theorem stable_bind {a b : Result K} {f g : Mem K → Result K}
    (h : Stable a b) (hf : ∀ m, Stable (f m) (g m)) : Stable (andThen a f) (andThen b g) := by
  cases a with
  | exhausted => intro hn; exact False.elim (hn rfl)
  | fault => rw [h (by intro hx; cases hx)]; exact fun _ => rfl
  | returned m => rw [h (by intro hx; cases hx)]; exact hf m

private theorem stable_succ (defs : Proc → Option (Procedure Proc Op Tst)) (I : Interp Op Tst K)
    (τ : Tape K) (n : ℕ) (s : Control Proc Op Tst) (ρ : Env) (m : Mem K) :
    Stable (run defs I τ n s ρ m) (run defs I τ (n + 1) s ρ m) := by
  induction n generalizing s ρ m with
  | zero => intro hn; exact False.elim (hn rfl)
  | succ n ih =>
    cases s with
    | core => exact fun _ => rfl
    | seq t k => exact stable_bind (ih t ρ m) (ih k ρ)
    | branch q ds xs t e =>
      simp only [run]
      cases I.testAt q ds xs ρ m with
      | none => exact fun _ => rfl
      | some b => exact ih _ _ _
    | whileDo q ds xs t =>
      simp only [run]
      cases I.testAt q ds xs ρ m with
      | none => exact fun _ => rfl
      | some b => cases b with
        | false => exact fun _ => rfl
        | true => exact stable_bind (ih _ _ _) (ih _ _)
    | invoke p ds xs =>
      simp only [run]
      cases resolve defs p ds xs <;> cases inFrame ρ m ds xs <;>
        first | exact ih _ _ _ | exact fun _ => rfl
    | allocAs fmt len t =>
      simp only [run]
      cases len.eval ρ.idx with
      | none => exact fun _ => rfl
      | some k => exact stable_bind (ih _ _ _) (fun _ _ => rfl)

/-- Increasing the unfolding height preserves a return or a source fault. -/
theorem stable_of_le (defs : Proc → Option (Procedure Proc Op Tst)) (I : Interp Op Tst K)
    (τ : Tape K) {n k : ℕ} (hn : n ≤ k) (s : Control Proc Op Tst) (ρ : Env) (m : Mem K) :
    Stable (run defs I τ n s ρ m) (run defs I τ k s ρ m) := by
  induction k, hn using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ k _ ih =>
    intro h
    have he := ih h
    exact (stable_succ defs I τ k s ρ m (he ▸ h)).trans he

/-- Unbounded finite execution. A return or a fault has a finite derivation height;
an infinite computation has neither outcome. -/
def Executes (defs : Proc → Option (Procedure Proc Op Tst)) (I : Interp Op Tst K)
    (τ : Tape K) (s : Control Proc Op Tst) (ρ : Env) (m : Mem K) (result : Option (Mem K)) : Prop :=
  ∃ n, run defs I τ n s ρ m = fromOption result

/-- Successful high-level execution is equivalent to a successful core translation at some
finite height. A particular witness also works for every larger height. -/
theorem executes_iff_exists_lower (defs : Proc → Option (Procedure Proc Op Tst))
    (I : Interp Op Tst K)
    (τ : Tape K) (s : Control Proc Op Tst) (ρ : Env) (m out : Mem K) :
    Executes defs I τ s ρ m (some out) ↔ ∃ n, eval I τ (lower defs n s) ρ m = some out := by
  unfold Executes
  refine exists_congr fun n => ?_
  rw [eval_lower]
  cases run defs I τ n s ρ m <;> simp [Result.memory, fromOption]

variable {defs : Proc → Option (Procedure Proc Op Tst)} {I : Interp Op Tst K}
  {τ : Tape K} {ρ : Env} {m mid out : Mem K}

private theorem lift_return {n k : ℕ} {s : Control Proc Op Tst}
    (h : run defs I τ n s ρ m = .returned out) (le : n ≤ k) :
    run defs I τ k s ρ m = .returned out := by
  have conclusive : run defs I τ n s ρ m ≠ .exhausted := by simp [h]
  exact (stable_of_le defs I τ le s ρ m conclusive).trans h

/-- Compose finite derivations, including those with different unfolding heights. -/
theorem Executes.seq {s t : Control Proc Op Tst}
    (hs : Executes defs I τ s ρ m (some mid)) (ht : Executes defs I τ t ρ mid (some out)) :
    Executes defs I τ (.seq s t) ρ m (some out) := by
  obtain ⟨n, hn⟩ := hs
  obtain ⟨k, hk⟩ := ht
  refine ⟨max n k + 1, ?_⟩
  simp only [run, lift_return hn (le_max_left n k), andThen]
  exact lift_return hk (le_max_right n k)

/-- A resolved call inherits the finite outcome of its body in the checked callee frame.
This rule also applies to recursive and mutually recursive calls. -/
theorem Executes.invoke {p : Proc} {ds : List IExp} {xs : List Operand} {body env result}
    (lookup : resolve defs p ds xs = some body) (frame : inFrame ρ m ds xs = some env)
    (h : Executes defs I τ body env m result) :
    Executes defs I τ (.invoke p ds xs) ρ m result := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by simpa only [run, lookup, frame] using hn⟩

/-- Total correctness for an uncapped while loop. Each successful iteration preserves the
invariant and decreases a natural measure. A false test returns the current memory. -/
theorem executes_while_of_decreasing {q : Tst} {ds : List IExp} {xs : List Operand}
    {body : Control Proc Op Tst} (P : Mem K → Prop) (rank : Mem K → ℕ)
    (test : ∀ μ, P μ → ∃ b, I.testAt q ds xs ρ μ = some b)
    (bodyStep : ∀ μ, P μ → I.testAt q ds xs ρ μ = some true →
      ∃ ν, Executes defs I τ body ρ μ (some ν) ∧ P ν ∧ rank ν < rank μ) (init : P m) :
    ∃ ν, Executes defs I τ (.whileDo q ds xs body) ρ m (some ν) ∧ P ν ∧
      I.testAt q ds xs ρ ν = some false := by
  induction m using (measure rank).wf.induction with
  | h m ih =>
    obtain ⟨b, guard⟩ := test m init
    cases b with
    | false => exact ⟨m, ⟨1, by simp only [run, guard, fromOption]⟩, init, guard⟩
    | true =>
      obtain ⟨mid, ⟨n, hn⟩, inv, lt⟩ := bodyStep m init guard
      obtain ⟨ν, ⟨k, hk⟩, final, stop⟩ := ih mid lt inv
      refine ⟨ν, ⟨max n k + 1, ?_⟩, final, stop⟩
      simp only [run, guard, lift_return hn (le_max_left n k), andThen]
      exact lift_return hk (le_max_right n k)

end Control
end NLAlib.Ops
