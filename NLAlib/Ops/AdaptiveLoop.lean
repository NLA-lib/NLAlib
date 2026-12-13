/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Adaptive

/-!
# Total correctness of indexed while loops

A variant may depend on the stored values and the integer index. Its decrease is a proof
obligation. It does not enter the program or the resource charges.

## Main results

* `NLAlib.Ops.AdaptiveStmt.executes_whileLoop_of_decreasing` proves a total counted run.
* `NLAlib.Ops.WhileLoop.executes_iff_rounds` relates shared guards and steps to control.
-/

@[expose] public section

namespace NLAlib.Ops

open Reference

variable {Op Tst K : Type} {I : Interp Op Tst K} {R : ResourceModel Op Tst} {τ : Tape K}
  {ρ : Env} {a : State Op Tst K} {q : Tst} {ds : List IExp} {ins : List Operand}
  {body next : AdaptiveStmt Op Tst}

namespace AdaptiveStmt

/-- Resolve a guard at its operands and charge the resulting query. -/
theorem guardAt_eq {d : List ℕ} {xs : List (ℕ × ℕ)}
    (hd : IExp.evalList ρ.idx ds = some d) (hx : Operand.evalList ρ ins = some xs) :
    guardAt I q ds ins ρ a = (I.test q d xs a.mem).map (fun v => (v, a.tick q d)) :=
  Interp.testSt_eq (I := I.instrument) hd hx

/-- The truth value of a counted guard is the original Boolean test. -/
theorem map_guardAt (I : Interp Op Tst K) (q : Tst) (ds : List IExp)
    (ins : List Operand) (ρ : Env) (s : State Op Tst K) :
    (guardAt I q ds ins ρ s).map Prod.fst = I.testAt q ds ins ρ s.mem := by
  simp only [guardAt, Interp.testSt, Interp.testAt, Interp.instrument]
  cases IExp.evalList ρ.idx ds <;> cases Operand.evalList ρ ins <;>
    simp [Function.comp_def]

/-- Evaluating a guard changes only the count of the query. -/
theorem mem_of_guardAt {I : Interp Op Tst K} {q : Tst} {ds : List IExp}
    {ins : List Operand} {ρ : Env} {s mid : State Op Tst K} {v : Bool}
    (h : guardAt I q ds ins ρ s = some (v, mid)) : mid.mem = s.mem := by
  obtain ⟨_, _, _, he⟩ := Interp.testSt_eq_some h
  have hm := congrArg St.mem he
  exact hm

private theorem rounds_of_decreasing
    (P : ℕ → State Op Tst K → Prop) (rank : ℕ → State Op Tst K → ℕ)
    (test : ∀ i s, P i s → ∃ v mid, guardAt I q ds ins (ρ.pushIdx i) s = some (v, mid))
    (step : ∀ i s mid, P i s → guardAt I q ds ins (ρ.pushIdx i) s = some (true, mid) →
      ∃ b, body.Executes I R τ (ρ.pushIdx i)
        (charge (dimensions ds + operands ins + core .round) mid) (some b) ∧
        P (i + 1) b ∧ rank (i + 1) b < rank i s)
    {i : ℕ} (init : P i a) :
    ∃ j s stop k, P j s ∧ guardAt I q ds ins (ρ.pushIdx j) s = some (false, stop) ∧
      ∀ n ≥ k, ∀ f ≥ k, rounds I q ds ins ρ
        (fun l x => body.evalFor I R τ (ρ.pushIdx l) x n) f i a = some (some (j, stop)) := by
  induction h : rank i a using Nat.strong_induction_on generalizing i a with
  | h r ih =>
    obtain ⟨v, mid, hg⟩ := test _ _ init
    cases v with
    | false =>
      refine ⟨i, a, mid, 1, init, hg, ?_⟩
      intro n _ f hf
      cases f with
      | zero => omega
      | succ f => rw [rounds, hg]
    | true =>
      obtain ⟨b, ⟨l, hl⟩, hb, ht⟩ := step i a mid init hg
      obtain ⟨j, s, stop, k, hs, he, hr⟩ := ih _ (ht.trans_eq h) hb rfl
      refine ⟨j, s, stop, max l k + 1, hs, he, ?_⟩
      intro n hn f hf
      cases f with
      | zero => omega
      | succ f =>
        rw [rounds, hg]
        have hbody := evalFor_stable (show l ≤ n by omega) hl
        simp only [hbody, continueWith]
        exact hr n (by omega) f (by omega)

/-- Prove success with postcondition `Q` by a loop invariant and a decreasing natural rank.
Each enabled guard leads to a successful body. On a false guard the continuation receives
the exact number of rounds, with the guard, addressing and exit charges already recorded. -/
theorem executes_whileLoop_of_decreasing
    (P : ℕ → State Op Tst K → Prop) (rank : ℕ → State Op Tst K → ℕ)
    (Q : State Op Tst K → Prop)
    (test : ∀ i s, P i s → ∃ v mid, guardAt I q ds ins (ρ.pushIdx i) s = some (v, mid))
    (step : ∀ i s mid, P i s → guardAt I q ds ins (ρ.pushIdx i) s = some (true, mid) →
      ∃ b, body.Executes I R τ (ρ.pushIdx i)
        (charge (dimensions ds + operands ins + core .round) mid) (some b) ∧
        P (i + 1) b ∧ rank (i + 1) b < rank i s)
    (exit : ∀ i s mid, P i s → guardAt I q ds ins (ρ.pushIdx i) s = some (false, mid) →
      ∃ b, next.Executes I R τ (ρ.pushIdx i)
        (charge (dimensions ds + operands ins + core .exit) mid) (some b) ∧ Q b)
    (init : P 0 (charge (core .loop) a)) :
    ∃ b, Executes (.whileLoop q ds ins body next) I R τ ρ a (some b) ∧ Q b := by
  obtain ⟨j, s, stop, k, hs, he, hr⟩ := rounds_of_decreasing P rank test step init
  obtain ⟨b, ⟨l, hl⟩, hb⟩ := exit _ _ _ hs he
  refine ⟨b, ⟨max k l, ?_⟩, hb⟩
  have hround := hr (max k l) (le_max_left _ _) (max k l) (le_max_left _ _)
  simp only [evalFor, hround, continueWith]
  exact evalFor_stable (le_max_right k l) hl

/-- A failed first guard gives a source fault at any positive depth. -/
theorem executes_whileLoop_of_fault
    (h : guardAt I q ds ins (ρ.pushIdx 0) (charge (core .loop) a) = none) :
    Executes (.whileLoop q ds ins body next) I R τ ρ a none := by
  exact ⟨1, by simp only [evalFor, rounds, h, continueWith]⟩

private theorem rounds_of_always_true
    (test : ∀ i s, ∃ mid, guardAt I q ds ins (ρ.pushIdx i) s = some (true, mid))
    (total : ∀ i s, ∃ b, body.Executes I R τ (ρ.pushIdx i) s (some b))
    (n f i : ℕ) (a : State Op Tst K) :
    rounds I q ds ins ρ (fun l x => body.evalFor I R τ (ρ.pushIdx l) x n) f i a = none := by
  induction f generalizing i a with
  | zero => rfl
  | succ f ih =>
    obtain ⟨mid, hm⟩ := test i a
    rw [rounds, hm]
    let s := charge (dimensions ds + operands ins + core .round) mid
    obtain ⟨b, k, hk⟩ := total i s
    change continueWith (body.evalFor I R τ (ρ.pushIdx i) s n) _ = none
    cases h : body.evalFor I R τ (ρ.pushIdx i) s n with
    | none => rfl
    | some result =>
      have he := (evalFor_stable (le_max_left n k) h).symm.trans
        (evalFor_stable (le_max_right n k) hk)
      obtain rfl := Option.some.inj he
      exact ih _ _

/-- An always-enabled loop with a total body has neither a return nor a fault.
Every finite simulation exhausts its budget before reaching the continuation. -/
theorem not_executes_whileLoop_of_always_true
    (test : ∀ i s, ∃ mid, guardAt I q ds ins (ρ.pushIdx i) s = some (true, mid))
    (total : ∀ i s, ∃ b, body.Executes I R τ (ρ.pushIdx i) s (some b))
    (result : Option (State Op Tst K)) :
    ¬ Executes (.whileLoop q ds ins body next) I R τ ρ a result := by
  rintro ⟨n, hn⟩
  simp only [evalFor, rounds_of_always_true test total, continueWith] at hn
  cases hn

end AdaptiveStmt

namespace WhileLoop

open AdaptiveStmt

variable (L : WhileLoop Op Tst)

private theorem control_of_rounds
    (test : ∀ i m, I.testAt L.query L.dims L.args (ρ.pushIdx i) m =
      I.testAt L.query L.dims L.args ρ m)
    (step : ∀ i m, eval I τ L.body (ρ.pushIdx i) m = eval I τ L.body ρ m)
    {n i j : ℕ} {out : State Op Tst K}
    (h : rounds I L.query L.dims L.args ρ
      (fun l x => some (instrumented I R τ L.body (ρ.pushIdx l) x)) n i a =
      some (some (j, out))) :
    Control.run Empty.elim I τ (n + 1) L.control ρ a.mem = .returned out.mem := by
  induction n generalizing i a with
  | zero => cases h
  | succ n ih =>
    rw [rounds] at h
    have ht := (map_guardAt I L.query L.dims L.args (ρ.pushIdx i) a).trans (test i a.mem)
    rw [control, Control.run, ← ht]
    cases hg : guardAt I L.query L.dims L.args (ρ.pushIdx i) a with
    | none => rw [hg] at h; cases h
    | some p =>
      rcases p with ⟨v, mid⟩
      have hm := mem_of_guardAt hg
      rw [hg] at h
      cases v with
      | false =>
        have he : mid = out := (Prod.mk.inj (Option.some.inj (Option.some.inj h))).2
        rw [← he, hm]
        rfl
      | true =>
        let s := charge (dimensions L.dims + operands L.args + core .round) mid
        change continueWith (some (instrumented I R τ L.body (ρ.pushIdx i) s)) _ = _ at h
        cases hb : instrumented I R τ L.body (ρ.pushIdx i) s with
        | none => rw [hb] at h; cases h
        | some b =>
          rw [hb] at h
          have he := run_of_exec hb
          rw [run_instrument, step] at he
          change Control.andThen (Control.fromOption (eval I τ L.body ρ a.mem)) _ = _
          rw [← hm, show mid.mem = s.mem from rfl, he]
          exact ih (i := i + 1) (a := b) h

private theorem rounds_of_control (R : ResourceModel Op Tst)
    (test : ∀ i m, I.testAt L.query L.dims L.args (ρ.pushIdx i) m =
      I.testAt L.query L.dims L.args ρ m)
    (step : ∀ i m, eval I τ L.body (ρ.pushIdx i) m = eval I τ L.body ρ m)
    {n : ℕ} (i : ℕ) {out : Mem K}
    (h : Control.run Empty.elim I τ n L.control ρ a.mem = .returned out) :
    ∃ j b, rounds I L.query L.dims L.args ρ
      (fun l x => some (instrumented I R τ L.body (ρ.pushIdx l) x)) n i a =
        some (some (j, b)) ∧ b.mem = out := by
  induction n generalizing i a with
  | zero => cases h
  | succ n ih =>
    have ht := (map_guardAt I L.query L.dims L.args (ρ.pushIdx i) a).trans (test i a.mem)
    rw [control, Control.run, ← ht] at h
    simp only [rounds]
    cases hg : guardAt I L.query L.dims L.args (ρ.pushIdx i) a with
    | none => rw [hg] at h; cases h
    | some p =>
      rcases p with ⟨v, mid⟩
      have hm := mem_of_guardAt hg
      rw [hg] at h
      cases v with
      | false =>
        change Control.Result.returned a.mem = .returned out at h
        exact ⟨i, mid, rfl, hm.trans (Control.Result.returned.inj h)⟩
      | true =>
        cases n with
        | zero => cases h
        | succ n =>
          let s := charge (dimensions L.dims + operands L.args + core .round) mid
          have he : (instrumented I R τ L.body (ρ.pushIdx i) s).map St.mem =
              eval I τ L.body ρ a.mem := by
            rw [instrumented, map_mem_exec, run_instrument, step, ← hm]
            rfl
          change Control.andThen (Control.fromOption (eval I τ L.body ρ a.mem)) _ = _ at h
          rw [← he] at h
          cases hb : instrumented I R τ L.body (ρ.pushIdx i) s with
          | none => rw [hb] at h; cases h
          | some b =>
            rw [hb] at h
            obtain ⟨j, c, hc, hd⟩ := ih (a := b) (i + 1) h
            refine ⟨j, c, ?_, hd⟩
            change continueWith (some (instrumented I R τ L.body (ρ.pushIdx i) s)) _ = _
            rw [hb]
            exact hc

/-- For an index-independent guard and body, ordinary high-level control and the counted
indexed rounds return exactly the same memories, including the tape cursor.
The initial counted state and workspace prices can be chosen arbitrarily. -/
theorem executes_iff_rounds (R : ResourceModel Op Tst)
    (test : ∀ i m, I.testAt L.query L.dims L.args (ρ.pushIdx i) m =
      I.testAt L.query L.dims L.args ρ m)
    (step : ∀ i m, eval I τ L.body (ρ.pushIdx i) m = eval I τ L.body ρ m)
    (out : Mem K) :
    Control.Executes Empty.elim I τ L.control ρ a.mem (some out) ↔
      ∃ n j b, rounds I L.query L.dims L.args ρ
        (fun l x => some (instrumented I R τ L.body (ρ.pushIdx l) x)) n 0 a =
          some (some (j, b)) ∧ b.mem = out := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, L.rounds_of_control R test step 0 hn⟩
  · rintro ⟨n, j, b, hb, rfl⟩
    exact ⟨n + 1, L.control_of_rounds test step hb⟩

end WhileLoop

end NLAlib.Ops
