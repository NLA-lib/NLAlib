/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.BoundedProgram

/-!
# Resolving abstract scratch formats in an Ops routine

A primitive signature determines the storage format it needs at each operand. A frame can
pass the same allocation to several formal arguments. The first use selects a format and the
usual static checker validates all uses, including branches that the run does not take.

## Main results

* `NLAlib.Ops.Stmt.eval_resolveScratch` preserves the ordinary execution.
-/

@[expose] public section

namespace NLAlib.Ops.Stmt

variable {Op Tst K : Type}

/-- Format required by the first operand referring to a selected buffer. -/
def operandUse (selected : ℕ → Bool) : List Operand → List StorageFormat → Option StorageFormat
  | a :: args, f :: fs => if selected a.buf then some f else operandUse selected args fs
  | _, _ => none

/-- Find the first primitive or query accessing a selected lexical buffer, including aliases
bound by nested frames. Buffer variables are appended by scoped allocation. -/
def firstUse (R : ResourceModel Op Tst) (selected : ℕ → Bool) :
    Stmt Op Tst → Option StorageFormat
  | .skip | .abort => none
  | .call o _ xs ys =>
    operandUse selected xs (R.operation o).inputs <|> operandUse selected ys (R.operation o).outputs
  | .seq s t => s.firstUse R selected <|> t.firstUse R selected
  | .ite q _ xs s t | .whileFuel _ q _ xs s t =>
    operandUse selected xs (R.testInputs q) <|> s.firstUse R selected <|> t.firstUse R selected
  | .bindIdx q xs _ s => operandUse selected xs (R.indexInputs q) <|> s.firstUse R selected
  | .loop _ s | .allocAs _ _ s | .note _ s => s.firstUse R selected
  | .frame _ args s => s.firstUse R fun i => args[i]?.any fun a => selected a.buf

/-- Resolve abstract-cell allocations in a source tree at its entry buffer arity. Explicit
formats are preserved. Unused abstract scratch retains its original format. -/
def resolveScratch (R : ResourceModel Op Tst) (arity : ℕ) : Stmt Op Tst → Stmt Op Tst
  | .allocAs f len s =>
    let fmt := if f = .cell then (s.firstUse R (· == arity)).getD f else f
    .allocAs fmt len (s.resolveScratch R (arity + 1))
  | .frame d args s => .frame d args (s.resolveScratch R args.length)
  | .seq s t => .seq (s.resolveScratch R arity) (t.resolveScratch R arity)
  | .ite q d xs s t => .ite q d xs (s.resolveScratch R arity) (t.resolveScratch R arity)
  | .whileFuel n q d xs s t =>
    .whileFuel n q d xs (s.resolveScratch R arity) (t.resolveScratch R arity)
  | .loop n s => .loop n (s.resolveScratch R arity)
  | .bindIdx q xs n s => .bindIdx q xs n (s.resolveScratch R arity)
  | .note n s => .note n (s.resolveScratch R arity)
  | .skip => .skip
  | .abort => .abort
  | .call o d xs ys => .call o d xs ys

/-- Resolving scratch formats preserves return values, faults and tape consumption. Resource
accounting uses the resolved formats when the program is launched. -/
theorem eval_resolveScratch (R : ResourceModel Op Tst) (I : Interp Op Tst K) (τ : Tape K)
    (s : Stmt Op Tst) (arity : ℕ) :
    eval I τ (s.resolveScratch R arity) = eval I τ s := by
  induction s generalizing arity <;> funext ρ m <;> simp [resolveScratch, eval, *]

end NLAlib.Ops.Stmt
