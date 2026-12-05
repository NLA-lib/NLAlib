/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuBody

/-!
# Control flow of generated Fortran counted loops

A counted loop evaluates its upper bound on entry, writes its one-based index each
round, and writes the post-loop index when all rounds complete.

## Main results

* `run_count` composes individual rounds of a lowered counted loop.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Control

open Ops

variable {I : Interp Op Test Value} {τ : Tape Value} {ρ : Env} {d : Nat}

/-- Conjoin exact runs at a native instruction sequence. -/
theorem seq_run {s t : Tree} {μ ν ω : Mem Value}
    (h : eval I τ s ρ μ = some ν) (h' : eval I τ t ρ ν = some ω) :
    eval I τ (.seq s t) ρ μ = some ω := by simp only [eval, h, Option.bind_some, h']

/-- Resolve a native guard on physical memory. -/
theorem guard_run {q : Test} {ins : List Operand} {μ : Mem Value} (s t : Tree)
    (b : Bool) (h : I.testAt q [] ins ρ μ = some b) :
    eval I τ (.ite q [] ins s t) ρ μ = eval I τ (if b then s else t) ρ μ := by
  calc
    _ = (I.testAt q [] ins ρ μ).bind (fun v => if v then eval I τ s ρ μ else
      eval I τ t ρ μ) := by simp only [eval, Interp.testAt, Option.bind_assoc]
    _ = _ := by rw [h]; cases b <;> rfl

/-- Compose two normal statements inside the generated procedure. -/
theorem seq_code {s t : Code} {μ ν ω : Mem Value}
    (h : eval I τ (s.lower dgetf2.toInterface d) ρ μ = some ν)
    (hf : I.testAt .running [] [dgetf2.flag] ρ ν = some true)
    (h' : eval I τ (t.lower dgetf2.toInterface d) ρ ν = some ω) :
    eval I τ ((s.seq t).lower dgetf2.toInterface d) ρ μ = some ω := by
  apply seq_run h
  rw [guard_run _ _ true hf]
  exact h'

/-- Compose the selected branch with the source-level condition. -/
theorem branch_code {e : Expr} {s t : Code} {μ ν : Mem Value} (b : Bool)
    (h : I.testAt (.condition e) [] (dgetf2.inputs [e]) ρ μ = some b)
    (ht : eval I τ ((if b then s else t).lower dgetf2.toInterface d) ρ μ = some ν) :
    eval I τ ((Code.branch e s t).lower dgetf2.toInterface d) ρ μ = some ν := by
  rw [Code.lower, guard_run _ _ b h]
  cases b <;> exact ht

/-- State sequence of a bounded loop when every running-flag test succeeds. -/
theorem while_all {σ : Type} (test : Nat → σ → Option (Bool × σ)) (body : Nat → σ → Option σ)
    (state : Nat → σ) (n : Nat)
    (live : ∀ j < n, test j (state j) = some (true, state j))
    (step : ∀ j < n, body j (state j) = some (state (j + 1)))
    (fuel i : Nat) (h : i + fuel = n) :
    whileIter test body fuel i (state i) = some (n, state n) := by
  induction fuel generalizing i with
  | zero =>
    obtain rfl : i = n := by omega
    rfl
  | succ fuel ih =>
    have hi : i < n := by omega
    simpa [whileIter, live i hi, step i hi] using ih (i + 1) (by omega)

/-- Frame inside the source DO at its zero-based round number, including the exit round. -/
def loopEnv (ρ : Env) (n j : Nat) : Env := (ρ.pushIdx n).pushIdx j

/-- Enter a native counted loop, run its body at each zero-based round, and write the
one-based post-loop index. The hypotheses concern the count, flag, round body, and final
index setter in their actual operand environments. -/
theorem run_count {μ : Mem Value} (name : String) (bound : Expr) (code : Code)
    (n : Nat) (state : Nat → Mem Value) (hd : ρ.idx.length = d) (hn : n ≤ maxInteger)
    (count : ∃ args, Operand.evalList ρ (dgetf2.inputs [bound]) = some args ∧
      I.index (.count bound) args (state 0) = some n)
    (live : ∀ j ≤ n, I.testAt .running [] [dgetf2.flag] (loopEnv ρ n j) (state j) = some true)
    (step : ∀ j < n, eval I τ (.seq (setIndex name d)
      (code.lower dgetf2.toInterface (d + 2))) (loopEnv ρ n j) (state j) =
        some (state (j + 1)))
    (finish : eval I τ (setIndex name d) (loopEnv ρ n n) (state n) = some μ) :
    eval I τ ((Code.count name bound code).lower dgetf2.toInterface d) ρ (state 0) =
      some μ := by
  obtain ⟨args, ha, hc⟩ := count
  change (Operand.evalList ρ (dgetf2.inputs [bound])).bind _ = _
  rw [ha]
  simp only [Option.bind_some, IExp.eval_const, hc, if_pos hn]
  change ((IExp.var d).eval (ρ.pushIdx n).idx).bind _ = _
  have hv : (IExp.var d).eval (ρ.pushIdx n).idx = some n := by simp [← hd]
  rw [hv, Option.bind_some]
  let test := fun j mem => (I.testAt .running [] [dgetf2.flag] (loopEnv ρ n j) mem).map (·, mem)
  let body := fun j => eval I τ (.seq (setIndex name d)
      (code.lower dgetf2.toInterface (d + 2))) (loopEnv ρ n j)
  have hw := while_all test body state n
    (fun j hj => by simp [test, live j hj.le]) step n 0 (by omega)
  change (whileIter test body n 0 (state 0)).bind _ = _
  rw [hw, Option.bind_some]
  change eval I τ (.ite .running [] [dgetf2.flag] (setIndex name d) .skip)
    (loopEnv ρ n n) (state n) = _
  rw [guard_run _ _ true (live n le_rfl)]
  exact finish

end NLAlib.Fortran.Lu.Control
