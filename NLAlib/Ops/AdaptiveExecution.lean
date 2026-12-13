/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.AdaptiveLoop

/-!
# Executable simulation of indexed loops

The memory interpreter evaluates the tree directly, using the ordinary interpreter for
bounded blocks. It reports a source fault separately from a simulation that needs more
iterations. Its memory includes the random tape position.

## Main results

* `NLAlib.Ops.AdaptiveProgram.simulate_eq_runFor` gives the memory and diagnostic of the
  counted semantics at every simulation depth.
-/

@[expose] public section

namespace NLAlib.Ops

open Reference

variable {Op Tst K : Type}

namespace AdaptiveStmt

/-- Execute the guard and step on memory, returning the exact index at the false test. -/
def simulateRounds (I : Interp Op Tst K) (q : Tst) (ds : List IExp) (ins : List Operand)
    (ρ : Env) (step : ℕ → Mem K → Option (Option (Mem K))) :
    ℕ → ℕ → Mem K → Option (Option (ℕ × Mem K))
  | 0, _, _ => none
  | n + 1, i, m =>
    match I.testAt q ds ins (ρ.pushIdx i) m with
    | none => some none
    | some false => some (some (i, m))
    | some true => continueWith (step i m) (simulateRounds I q ds ins ρ step n (i + 1))

/-- Evaluate an adaptive tree in the supplied environment using only the stored values.
The outer option tracks the simulation depth and the inner option tracks source faults. -/
def simulate : AdaptiveStmt Op Tst → Interp Op Tst K → Tape K → Env → Mem K →
    ℕ → Option (Option (Mem K))
  | .block s, I, τ, ρ, m, _ => some (eval I τ s ρ m)
  | .seq s t, I, τ, ρ, m, n =>
    continueWith (s.simulate I τ ρ m n) fun mid => t.simulate I τ ρ mid n
  | .branch q ds ins yes no, I, τ, ρ, m, n =>
    match I.testAt q ds ins ρ m with
    | none => some none
    | some v => if v then yes.simulate I τ ρ m n else no.simulate I τ ρ m n
  | .allocAs _ len body, I, τ, ρ, m, n =>
    match len.eval ρ.idx with
    | none => some none
    | some k =>
      (body.simulate I τ (ρ.pushBuf m.store.length) ⟨m.store.push k, m.pos⟩ n).map
        (Option.map (fun s => ⟨s.store.pop, s.pos⟩))
  | .whileLoop q ds ins body next, I, τ, ρ, m, n =>
    let step := fun i mid => body.simulate I τ (ρ.pushIdx i) mid n
    continueWith (simulateRounds I q ds ins ρ step n 0 m)
      fun result => next.simulate I τ (ρ.pushIdx result.1) result.2 n
  | .search _ len init q ds ins body next, I, τ, ρ, m, n =>
    match len.eval ρ.idx with
    | none => some none
    | some k =>
      let env := ρ.pushBuf m.store.length
      match eval I τ init env ⟨m.store.push k, m.pos⟩ with
      | none => some none
      | some ready =>
        let step := fun i mid => some (eval I τ body (env.pushIdx i) mid)
        continueWith (simulateRounds I q ds ins env step n 0 ready) fun result =>
          next.simulate I τ (ρ.pushIdx result.1) ⟨result.2.store.pop, result.2.pos⟩ n

private theorem map_continueWith {α β γ δ : Type} (f : α → β) (g : γ → δ)
    {x : Option (Option α)} {y : Option (Option β)}
    {s : α → Option (Option γ)} {t : β → Option (Option δ)}
    (h : x.map (Option.map f) = y) (hs : ∀ a, (s a).map (Option.map g) = t (f a)) :
    (continueWith x s).map (Option.map g) = continueWith y t := by
  subst y
  rcases x with _ | (_ | a)
  · rfl
  · rfl
  · exact hs a

private theorem map_rounds (I : Interp Op Tst K) (q : Tst) (ds : List IExp)
    (ins : List Operand) (ρ : Env)
    {step : ℕ → State Op Tst K → Option (Option (State Op Tst K))}
    {simulateStep : ℕ → Mem K → Option (Option (Mem K))}
    (hstep : ∀ i s, (step i s).map (Option.map St.mem) = simulateStep i s.mem)
    (n i : ℕ) (a : State Op Tst K) :
    (rounds I q ds ins ρ step n i a).map (Option.map (fun p => (p.1, p.2.mem))) =
      simulateRounds I q ds ins ρ simulateStep n i a.mem := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    rw [rounds, simulateRounds, ← map_guardAt]
    cases hg : guardAt I q ds ins (ρ.pushIdx i) a with
    | none => rfl
    | some p =>
      rcases p with ⟨v, mid⟩
      have hm := mem_of_guardAt hg
      cases v with
      | false => simp only [Option.map_some, hm]
      | true =>
        simp only [Option.map_some]
        rw [← hm]
        apply map_continueWith St.mem (fun p : ℕ × State Op Tst K => (p.1, p.2.mem))
        · exact hstep i _
        · exact ih _

private theorem map_instrumented (I : Interp Op Tst K) (R : ResourceModel Op Tst)
    (τ : Tape K) (s : Stmt Op Tst) (ρ : Env) (a : State Op Tst K) :
    (instrumented I R τ s ρ a).map St.mem = eval I τ s ρ a.mem := by
  rw [instrumented, map_mem_exec, run_instrument]

/-- Projecting the counted evaluator to memory preserves faults and exhaustion. -/
theorem map_evalFor (s : AdaptiveStmt Op Tst) (I : Interp Op Tst K)
    (R : ResourceModel Op Tst) (τ : Tape K) (ρ : Env) (a : State Op Tst K) (n : ℕ) :
    (s.evalFor I R τ ρ a n).map (Option.map St.mem) = s.simulate I τ ρ a.mem n := by
  induction s generalizing ρ a with
  | block s =>
    simp only [evalFor, simulate, Option.map_some, map_instrumented]
  | seq s t hs ht =>
    simp only [evalFor, simulate]
    exact map_continueWith St.mem St.mem (hs _ (charge (core .sequence) a)) (ht _)
  | branch q ds ins yes no hy hn =>
    rw [evalFor, simulate, ← map_guardAt]
    cases hg : guardAt I q ds ins ρ a with
    | none => rfl
    | some p =>
      rcases p with ⟨v, mid⟩
      have hm := mem_of_guardAt hg
      cases v <;> simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte, hy, hn,
        show (charge (dimensions ds + operands ins + core .branch) mid).mem = a.mem from hm]
  | allocAs fmt len body ih =>
    rw [evalFor, simulate]
    cases h : len.eval ρ.idx with
    | none => rfl
    | some k =>
      have hb := ih (ρ.pushBuf a.mem.store.length) (allocated fmt k (charge (index len) a))
      simp only [allocated, charge] at hb ⊢
      rw [← hb]
      simp only [Option.map_map, Function.comp_def, released]
  | whileLoop q ds ins body next hb hk =>
    simp only [evalFor, simulate]
    apply map_continueWith (fun p : ℕ × State Op Tst K => (p.1, p.2.mem)) St.mem
    · exact map_rounds I q ds ins ρ (fun i => hb (ρ.pushIdx i)) n 0 (charge (core .loop) a)
    · intro p
      exact hk _ (charge (dimensions ds + operands ins + core .exit) p.2)
  | search fmt len init q ds ins body next ih =>
    rw [evalFor, simulate]
    cases h : len.eval ρ.idx with
    | none => rfl
    | some k =>
      let env := ρ.pushBuf a.mem.store.length
      let start := charge (core .sequence) (allocated fmt k (charge (index len) a))
      have hi := map_instrumented I R τ init env start
      change (instrumented _ _ _ _ _ _).map St.mem =
        eval I τ init (ρ.pushBuf a.mem.store.length) ⟨a.mem.store.push k, a.mem.pos⟩ at hi
      dsimp only
      rw [← hi]
      cases ho : instrumented I R τ init env start with
      | none => rfl
      | some ready =>
        dsimp only
        apply map_continueWith (fun p : ℕ × State Op Tst K => (p.1, p.2.mem)) St.mem
        · apply map_rounds I q ds ins env _ n 0 (charge (core .loop) ready)
          intro i s
          rw [Option.map_some, map_instrumented]
        · intro p
          exact ih _ (released fmt k a.cur (charge (dimensions ds + operands ins + core .exit) p.2))

end AdaptiveStmt

namespace AdaptiveProgram

variable {r b : ℕ}

/-- Computable simulation on a concrete interpreter, with format and arity checks.
A request for more unfolding depth is distinct from a failed operation. -/
def simulate (p : AdaptiveProgram Op Tst r b) (I : Interp Op Tst K)
    (R : ResourceModel Op Tst) (formats : Fin b → StorageFormat) (τ : Tape K)
    (d : Fin r → ℕ) (m : Mem K) (n : ℕ) : Control.Result K :=
  if p.wellTyped R formats = true ∧ m.store.length = b then
    match p.body.simulate I τ (Program.environment (b := b) d) m n with
    | none => .exhausted
    | some out => Control.fromOption out
  else .fault

/-- The executable simulator agrees with the memory projection of counted execution,
including on failures and unfinished searches. -/
theorem simulate_eq_runFor (p : AdaptiveProgram Op Tst r b) (I : Interp Op Tst K)
    (R : ResourceModel Op Tst) (formats : Fin b → StorageFormat) (τ : Tape K)
    (d : Fin r → ℕ) (m : Mem K) (n : ℕ) :
    p.simulate I R formats τ d m n = p.runFor I R formats τ d m n := by
  unfold simulate runFor execFor
  split
  · let ρ := Program.environment (b := b) d
    have h := AdaptiveStmt.map_evalFor p.body I R τ ρ (St.init m) n
    change _ = p.body.simulate I τ (Program.environment (b := b) d) m n at h
    rw [← h]
    cases p.body.evalFor I R τ ρ (St.init m) n with
    | none => rfl
    | some out => cases out <;> rfl
  · rfl

end AdaptiveProgram

end NLAlib.Ops
