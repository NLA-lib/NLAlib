/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Control.Procedures

/-!
# Sharing a guard and body between control and counted execution

A bounded loop can finish at its cap while the guard is still true. Checking the exit guard
establishes that the uncapped loop stops at the same memory. The bound on its unfolding height
includes the final test. A framed body that ignores the core's extra round index can be used
in both interpretations.

## Main results

* `NLAlib.Ops.WhileLoop.run_of_checked` transfers a checked exit to the high-level loop.
-/

@[expose] public section

namespace NLAlib.Ops

/-- A memory guard and an ordinary Ops body shared by both loop implementations. -/
structure WhileLoop (Op Tst : Type) where
  /-- Query operation. -/
  query : Tst
  /-- Index arguments of the guard. -/
  dims : List IExp
  /-- Memory operands of the guard. -/
  args : List Operand
  /-- One iteration. -/
  body : Stmt Op Tst

namespace WhileLoop

variable {Op Tst K : Type} (L : WhileLoop Op Tst)

/-- The high-level loop has no algorithm-supplied iteration budget. -/
def control : Control Empty Op Tst := .whileDo L.query L.dims L.args (.core L.body)

/-- The ordinary counted tree used by Ops resource certificates. -/
def bounded (fuel : IExp) : Stmt Op Tst :=
  .whileFuel fuel L.query L.dims L.args L.body .skip

/-- Verify the guard is false on exit, including when the last advance uses all the fuel. -/
def checked (fuel : IExp) : Stmt Op Tst :=
  .whileFuel fuel L.query L.dims L.args L.body (.ite L.query L.dims L.args .abort .skip)

private def rounds (I : Interp Op Tst K) (τ : Tape K) (ρ : Env) :=
  whileIter (fun i m => (I.testAt L.query L.dims L.args (ρ.pushIdx i) m).map (·, m))
    (fun i => eval I τ L.body (ρ.pushIdx i))

private theorem of_checked {I : Interp Op Tst K} {τ : Tape K} {ρ : Env} {m out : Mem K}
    {fuel : IExp} (h : eval I τ (L.checked fuel) ρ m = some out) :
    ∃ n i, fuel.eval ρ.idx = some n ∧ L.rounds I τ ρ n 0 m = some (i, out) ∧
      I.testAt L.query L.dims L.args (ρ.pushIdx i) out = some false := by
  change ((fuel.eval ρ.idx).bind fun n => (L.rounds I τ ρ n 0 m).bind _) = some out at h
  obtain ⟨n, hn, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨i, mid⟩, hi, he⟩ := Option.bind_eq_some_iff.mp hm
  change ((_ : Option (List ℕ)).bind _) = some out at he
  obtain ⟨d, hd, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨a, ha, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.mp he
  cases b with
  | true => cases he
  | false =>
    have hout : mid = out := Option.some.inj he
    subst mid
    exact ⟨n, i, hn, hi, by rw [Interp.testAt_eq hd ha, hb]⟩

/-- A verified exit yields the same complete memory in the counted routine. -/
theorem eval_bounded_of_checked {I : Interp Op Tst K} {τ : Tape K} {ρ : Env} {m out : Mem K}
    {fuel : IExp} (h : eval I τ (L.checked fuel) ρ m = some out) :
    eval I τ (L.bounded fuel) ρ m = some out := by
  obtain ⟨n, i, hn, hi, _⟩ := L.of_checked h
  change ((fuel.eval ρ.idx).bind fun n => (L.rounds I τ ρ n 0 m).bind _) = some out
  simp only [hn, hi, Option.bind_some, eval]

private theorem run_of_rounds {I : Interp Op Tst K} {τ : Tape K} {ρ : Env} {m out : Mem K}
    (test : ∀ i μ, I.testAt L.query L.dims L.args (ρ.pushIdx i) μ =
      I.testAt L.query L.dims L.args ρ μ)
    (body : ∀ i μ, eval I τ L.body (ρ.pushIdx i) μ = eval I τ L.body ρ μ)
    {n i j : ℕ} (h : L.rounds I τ ρ n i m = some (j, out))
    (stop : I.testAt L.query L.dims L.args ρ out = some false) :
    Control.run Empty.elim I τ (n + 1) L.control ρ m = .returned out := by
  induction n generalizing i m with
  | zero =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp [control, Control.run, stop]
  | succ n ih =>
    simp only [rounds, whileIter, test, body] at h
    cases hg : I.testAt L.query L.dims L.args ρ m with
    | none => simp [hg] at h
    | some b =>
      cases b with
      | false =>
        have he : m = out := (Prod.mk.inj (Option.some.inj (by simpa [hg] using h))).2
        subst m
        simp [control, Control.run, stop]
      | true =>
        obtain ⟨mid, hm, rest⟩ := Option.bind_eq_some_iff.mp (by simpa [hg] using h)
        change Control.run Empty.elim I τ (n + 1 + 1) (.whileDo _ _ _ _) ρ m = _
        rw [Control.run, hg]
        change Control.andThen (Control.fromOption (eval I τ L.body ρ m)) _ = _
        rw [hm]
        exact ih (i := i + 1) (by simpa only [rounds, test] using rest)

/-- A counted run whose returned memory disables the guard also runs to completion
without a cap. Both the guard and the step must ignore the appended round index. -/
theorem run_of_bounded {I : Interp Op Tst K} {τ : Tape K} {ρ : Env} {m out : Mem K}
    {fuel : IExp} {n : ℕ} (hn : fuel.eval ρ.idx = some n)
    (test : ∀ i μ, I.testAt L.query L.dims L.args (ρ.pushIdx i) μ =
      I.testAt L.query L.dims L.args ρ μ)
    (body : ∀ i μ, eval I τ L.body (ρ.pushIdx i) μ = eval I τ L.body ρ μ)
    (h : eval I τ (L.bounded fuel) ρ m = some out)
    (stop : I.testAt L.query L.dims L.args ρ out = some false) :
    Control.run Empty.elim I τ (n + 1) L.control ρ m = .returned out := by
  change ((fuel.eval ρ.idx).bind fun k => (L.rounds I τ ρ k 0 m).bind _) = some out at h
  rw [hn, Option.bind_some] at h
  obtain ⟨⟨j, mid⟩, hj, hmid⟩ := Option.bind_eq_some_iff.mp h
  have he : mid = out := Option.some.inj hmid
  exact L.run_of_rounds test body (he ▸ hj) stop

/-- If the guard and body ignore the appended round index, a checked exit proves return of the
uncapped loop by height `n + 1`. Thus there are at most `n` advances, even at a zero budget. -/
theorem run_of_checked {I : Interp Op Tst K} {τ : Tape K} {ρ : Env} {m out : Mem K}
    {fuel : IExp} {n : ℕ} (hn : fuel.eval ρ.idx = some n)
    (test : ∀ i μ, I.testAt L.query L.dims L.args (ρ.pushIdx i) μ =
      I.testAt L.query L.dims L.args ρ μ)
    (body : ∀ i μ, eval I τ L.body (ρ.pushIdx i) μ = eval I τ L.body ρ μ)
    (h : eval I τ (L.checked fuel) ρ m = some out) :
    Control.run Empty.elim I τ (n + 1) L.control ρ m = .returned out := by
  obtain ⟨k, i, hk, hi, stop⟩ := L.of_checked h
  rw [hn] at hk
  cases hk
  exact L.run_of_rounds test body hi ((test i out) ▸ stop)

end WhileLoop
end NLAlib.Ops
