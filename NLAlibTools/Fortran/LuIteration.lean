/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuPrimitives

/-!
# Exact execution of DGETF2's first native iteration

Given exact contracts for the individual backend operations, the source-selected
pivot is recorded and the caller's column-major matrix receives the packed
first Schur update. A zero pivot records INFO=1 and leaves the rectangle
unchanged. The branch for tiny pivots executes all the generated scalar divisions.

## Main results

* `first_iteration` computes the result of the actual native loop body.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

open Ops

variable {m n : Nat} {I : Interp Op Test Value} {τ : Tape Value} {x : Input m n}

private theorem branchAt {q : Test} {ins : List Operand} {b : Bool} {ρ : Env}
    {mem : Mem Value} (y z : Tree) (h : I.testAt q [] ins ρ mem = some b) :
    eval I τ (.ite q [] ins y z) ρ mem =
      if b then eval I τ y ρ mem else eval I τ z ρ mem := by
  calc
    _ = (I.testAt q [] ins ρ mem).bind (fun v => if v then eval I τ y ρ mem
        else eval I τ z ρ mem) := by simp only [eval, Interp.testAt, Option.bind_assoc]
    _ = _ := by rw [h]; rfl

private theorem seq_of (h : ExactPrimitives I τ x) {a b : Code} {s t u : State m n}
    (ha : Runs I τ x a s t) (hb : Runs I τ x b t u) : Runs I τ x (.seq a b) s u := by
  change (eval I τ (a.lower _ _) _ _).bind _ = _
  rw [ha, Option.bind_some, branchAt _ _ (h.live t)]
  exact hb

private theorem if_true_of {a b : Code} {q : Expr} {s t : State m n}
    (hq : Reads I x q s true) (ha : Runs I τ x a s t) : Runs I τ x (.branch q a b) s t := by
  unfold Runs
  rw [Code.lower, branchAt _ _ hq]
  exact ha

private theorem if_false_of {a b : Code} {q : Expr} {s t : State m n}
    (hq : Reads I x q s false) (hb : Runs I τ x b s t) : Runs I τ x (.branch q a b) s t := by
  unfold Runs
  rw [Code.lower, branchAt _ _ hq]
  exact hb

private theorem runs_skip (s : State m n) : Runs I τ x .skip s s := rfl

private theorem all_rounds {σ : Type} (test : Nat → σ → Option (Bool × σ))
    (body : Nat → σ → Option σ) (state : Nat → σ) (m : Nat)
    (live : ∀ t < m, test t (state t) = some (true, state t))
    (step : ∀ t < m, body t (state t) = some (state (t + 1))) (fuel i : Nat)
    (h : i + fuel = m) : whileIter test body fuel i (state i) = some (m, state m) := by
  induction fuel generalizing i with
  | zero =>
    have : i = m := by omega
    subst i
    rfl
  | succ k ih =>
    have hi : i < m := by omega
    simpa [whileIter, live i hi, step i hi] using ih (i + 1) (by omega)

/-- Successive states of the direct-division branch. The initial value of I is arbitrary. -/
private def directState (s : State m n) (t : Nat) : State m n :=
  {s with a := columnPrefix s.a t, i := if t = 0 then s.i else some t}

private theorem direct_loop (h : ExactPrimitives I τ x) (s : State m n)
    (hn : s.a 0 0 ≠ 0) : Runs I τ x (.count "I" Source.divisions Source.divide) s
      {s with a := columnPrefix s.a m, i := some (m + 1)} := by
  let env := fun t => (x.env.pushIdx m).pushIdx t
  let state := fun t => x.active (directState s t)
  let test := fun t mem => (I.testAt .running [] [dgetf2.flag] (env t) mem).map (·, mem)
  let body := fun t => eval I τ (.seq (setIndex "I" bodyDepth)
    (Source.divide.lower dgetf2.toInterface (bodyDepth + 2))) (env t)
  have hstep (t : Nat) (ht : t < m) : body t (state t) = some (state (t + 1)) := by
    change (eval I τ (setIndex "I" bodyDepth) _ _).bind _ = _
    rw [h.index (directState s t) t (by omega), Option.bind_some]
    let w := {directState s t with i := some (t + 1)}
    have hw : w.a 0 0 ≠ 0 := by simpa [w, directState, columnPrefix] using hn
    have hd := h.divide w t ht rfl hw
    simpa [w, state, directState, divideRow_prefix] using hd
  have hlive (t : Nat) (ht : t < m) : test t (state t) = some (true, state t) := by
    simp [test, env, state, h.innerLive _ _ (le_of_lt ht)]
  have hw := all_rounds test body state m hlive hstep m 0 (by omega)
  have hstart : state 0 = x.active s := by simp [state, directState]
  rw [hstart] at hw
  obtain ⟨args, hargs, hc⟩ := h.count
  have hm : m ≤ maxInteger := by
    have := x.stride_ok
    have := le_trans (Nat.le_max_left _ _) x.sizes_fit
    omega
  change (Operand.evalList x.env (dgetf2.inputs [Source.divisions])).bind _ = _
  rw [hargs]
  simp only [Option.bind_some, IExp.eval_const, hc, if_pos hm]
  change ((IExp.var bodyDepth).eval (x.env.pushIdx m).idx).bind _ = _
  have hd : x.env.idx.length = bodyDepth := rfl
  have hf : (IExp.var bodyDepth).eval (x.env.pushIdx m).idx = some m := by simp [← hd]
  rw [hf, Option.bind_some]
  change (whileIter test body m 0 (x.active s)).bind _ = _
  rw [hw, Option.bind_some]
  rw [branchAt _ _ (h.innerLive (directState s m) m le_rfl)]
  exact h.index (directState s m) m le_rfl

private theorem exchange_step (h : ExactPrimitives I τ x) (s : State m n)
    (p : Fin (m + 1)) (hp : s.jp = some p) :
    Runs I τ x (.branch Source.moved Source.exchange .skip) s {s with a := swap s.a p} := by
  by_cases he : p = 0
  · subst p
    apply if_false_of (by simpa using h.moved s 0 hp)
    have hid : swap s.a 0 = s.a := by ext i j; simp [swap]
    simp only [hid]
    exact runs_skip _
  · exact if_true_of (by simpa [he] using h.moved s p hp) (h.exchange s p hp he)

private theorem scale_step (h : ExactPrimitives I τ x) (s : State m n) (hn : s.a 0 0 ≠ 0) :
    ∃ i, Runs I τ x (.branch Source.below
      (.branch Source.safe Source.scale (.count "I" Source.divisions Source.divide)) .skip)
        s {s with a := columnPrefix s.a m, i := i} := by
  by_cases hb : 0 < m
  · by_cases hs : x.sfmin ≤ |s.a 0 0|
    · refine ⟨s.i, if_true_of (by simpa [hb] using h.below s) ?_⟩
      apply if_true_of (by simpa [hs] using h.safe s)
      simpa only [scal_reciprocal] using h.scale s hb hs
    · exact ⟨_, if_true_of (by simpa [hb] using h.below s)
        (if_false_of (by simpa [hs] using h.safe s) (direct_loop h s hn))⟩
  · have he : m = 0 := by omega
    refine ⟨s.i, if_false_of (by simpa [hb] using h.below s) ?_⟩
    have heq : columnPrefix s.a m = s.a := congrArg (columnPrefix s.a) he |>.trans (prefix_zero s.a)
    simp only [heq]
    exact runs_skip _

private theorem trailing_step (h : ExactPrimitives I τ x) (s : State m n) :
    Runs I τ x (.branch Source.trailing Source.update .skip) s {s with a := ger s.a (-1)} := by
  by_cases ht : 0 < m ∧ 0 < n
  · exact if_true_of (by simpa [ht] using h.trailing s) (h.update s ht)
  · apply if_false_of (by simpa [ht] using h.trailing s)
    have he := ger_empty s.a (show m = 0 ∨ n = 0 by omega) (-1)
    simp only [he]
    exact runs_skip _

/-- Starting at J's first native setter with INFO=0, the entire generated outer loop
body writes the first maximum's one-based index to IPIV(1). For a nonzero pivot it
swaps the whole selected row, stores the multipliers and updates the Schur block.
For a zero pivot it sets INFO=1 and leaves A unchanged. Every other caller word,
including padded rows and the remainder of IPIV, is retained by the physical image.
The only existential scratch after the call is the local I, whose execution depends
on the reciprocal threshold. The result assumes exact, individual primitive contracts. -/
theorem first_iteration (h : ExactPrimitives I τ x) (s : State m n) (hinfo : s.info = 0) :
    ∃ (p : Fin (m + 1)) (idx : Option Nat), FirstMaximum s.a p ∧
      eval I τ roundTree x.env (x.layout.image s) = some (x.active
        {s with a := if s.a p 0 = 0 then s.a else packed (swap s.a p),
                ipiv := some (p.val + 1), jp := some p, i := idx,
                info := if s.a p 0 = 0 then 1 else 0}) := by
  obtain ⟨p, hmax, hsel⟩ := h.select s
  let mark := {s with jp := some p, ipiv := some (p.val + 1)}
  have hsav : Runs I τ x Source.save {s with jp := some p} mark := h.save _ p rfl
  by_cases hz : s.a p 0 = 0
  · refine ⟨p, s.i, hmax, ?_⟩
    simp only [hz, if_true]
    change (eval I τ (setIndex "J" _) _ _).bind _ = _
    rw [h.enter, Option.bind_some]
    apply seq_of h hsel (seq_of h hsav ?_)
    have hrep : Runs I τ x (.branch Source.nonzero Source.prepare
        (.branch Source.unreported Source.report .skip)) mark {mark with info := 1} :=
      if_false_of (by simpa [mark, hz] using h.nonzero mark p rfl)
        (if_true_of (by simpa [mark, hinfo] using h.unreported mark) (h.report mark))
    apply seq_of h hrep
    have htr := trailing_step h {mark with info := 1}
    simpa only [mark, ger_zero_column s.a (hmax.zero_column hz).2] using htr
  · have hx : (swap s.a p) 0 0 ≠ 0 := by simpa [swap] using hz
    obtain ⟨idx, hs⟩ := scale_step h {mark with a := swap mark.a p} hx
    refine ⟨p, idx, hmax, ?_⟩
    simp only [if_neg hz]
    change (eval I τ (setIndex "J" _) _ _).bind _ = _
    rw [h.enter, Option.bind_some]
    apply seq_of h hsel (seq_of h hsav ?_)
    have hprep := seq_of h (exchange_step h mark p rfl) hs
    apply seq_of h (if_true_of (by simpa [mark, hz] using h.nonzero mark p rfl) hprep)
    have htr := trailing_step h {mark with a := columnPrefix (swap mark.a p) m, i := idx}
    simpa only [mark, ger_packed, hinfo] using htr

end NLAlib.Fortran.Lu
