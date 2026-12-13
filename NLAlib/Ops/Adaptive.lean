/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Control.While
public import NLAlib.Ops.Reference.Equivalence

/-!
# Counted loops with a data-dependent exit

An indexed while loop appends the round counter to the environment of its guard and body.
After a false test its continuation receives the number of completed rounds. A scoped
search releases its working buffer before passing that index to its continuation.

## Main results

* `NLAlib.Ops.AdaptiveProgram.execFor_stable` preserves the full outcome at larger depths.
* `NLAlib.Ops.AdaptiveProgram.Executes.unique` gives a unique outcome, including all counts.
* `NLAlib.Ops.AdaptiveStmt.Executes.search` uses a counted search with a verified exit.
-/

@[expose] public section

namespace NLAlib.Ops

open Reference

/-- Fixed syntax for counted data-dependent control over ordinary Ops blocks. -/
inductive AdaptiveStmt (Op Tst : Type) where
  /-- Run an existing statement with all of its structural charges. -/
  | block (s : Stmt Op Tst)
  /-- Compose two statements in the same environment. -/
  | seq (first next : AdaptiveStmt Op Tst)
  /-- Select a branch with a charged Boolean test. -/
  | branch (q : Tst) (ds : List IExp) (ins : List Operand) (yes no : AdaptiveStmt Op Tst)
  /-- Scope a buffer over a statement, including all its loops. -/
  | allocAs (fmt : StorageFormat) (len : IExp) (body : AdaptiveStmt Op Tst)
  /-- Test at the round index, execute a possibly nested body on true, continue on false. -/
  | whileLoop (q : Tst) (ds : List IExp) (ins : List Operand) (body next : AdaptiveStmt Op Tst)
  /-- Initialize a temporary buffer, iterate a bounded block until the guard is false,
  then release the buffer and pass the round count to the continuation. -/
  | search (fmt : StorageFormat) (len : IExp) (init : Stmt Op Tst)
      (q : Tst) (ds : List IExp) (ins : List Operand) (body : Stmt Op Tst)
      (next : AdaptiveStmt Op Tst)

/-- One fixed program with `r` dimensions and `b` initial buffer handles. -/
structure AdaptiveProgram (Op Tst : Type) (r b : ℕ) where
  /-- The tree is fixed independently of the input values and tape. -/
  body : AdaptiveStmt Op Tst

variable {Op Tst K : Type} {r b : ℕ}

namespace AdaptiveStmt

/-- Check operand formats in every branch, with the search buffer local to the search. -/
def wellTyped (R : ResourceModel Op Tst) : AdaptiveStmt Op Tst → List StorageFormat → Bool
  | .block s, ctx => s.wellTyped R ctx
  | .seq s t, ctx => s.wellTyped R ctx && t.wellTyped R ctx
  | .branch q _ xs s t, ctx | .whileLoop q _ xs s t, ctx =>
    decide (Operand.formatList ctx xs = some (R.testInputs q)) &&
      s.wellTyped R ctx && t.wellTyped R ctx
  | .allocAs fmt _ body, ctx => decide (fmt ∈ R.formats) && body.wellTyped R (ctx ++ [fmt])
  | .search fmt _ init q _ xs body next, ctx =>
    let inner := ctx ++ [fmt]
    decide (fmt ∈ R.formats) && init.wellTyped R inner &&
      decide (Operand.formatList inner xs = some (R.testInputs q)) &&
      body.wellTyped R inner && next.wellTyped R ctx

/-- Propagate exhaustion and a source fault separately. Only a return enters the next step. -/
def continueWith {α β : Type} (x : Option (Option α)) (k : α → Option (Option β)) :
    Option (Option β) :=
  match x with
  | none => none
  | some none => some none
  | some (some a) => k a

/-- Resolve a guard and record its query at the evaluated dimensions. -/
noncomputable def guardAt (I : Interp Op Tst K) (q : Tst) (ds : List IExp)
    (ins : List Operand) (ρ : Env) (a : State Op Tst K) : Option (Bool × State Op Tst K) :=
  I.instrument.testSt q ds ins ρ a

/-- Run up to the given number of tests starting at index `i`. The false test returns the
index and state. The enclosing instruction charges entry and the final exit bookkeeping. -/
noncomputable def rounds (I : Interp Op Tst K) (q : Tst) (ds : List IExp)
    (ins : List Operand) (ρ : Env)
    (step : ℕ → State Op Tst K → Option (Option (State Op Tst K))) :
    ℕ → ℕ → State Op Tst K → Option (Option (ℕ × State Op Tst K))
  | 0, _, _ => none
  | n + 1, i, a =>
    match guardAt I q ds ins (ρ.pushIdx i) a with
    | none => some none
    | some (false, mid) => some (some (i, mid))
    | some (true, mid) =>
      continueWith (step i (charge (dimensions ds + operands ins + core .round) mid))
        (rounds I q ds ins ρ step n (i + 1))

/-- Simulate with a bound on the number of tests of each individual adaptive loop.
The outer `none` means exhaustion and `some none` means a source fault. -/
noncomputable def evalFor : AdaptiveStmt Op Tst → Interp Op Tst K → ResourceModel Op Tst →
    Tape K → Env → State Op Tst K → ℕ → Option (Option (State Op Tst K))
  | .block s, I, R, τ, ρ, a, _ => some (instrumented I R τ s ρ a)
  | .seq s t, I, R, τ, ρ, a, n =>
    continueWith (s.evalFor I R τ ρ (charge (core .sequence) a) n)
      fun mid => t.evalFor I R τ ρ mid n
  | .branch q ds ins yes no, I, R, τ, ρ, a, n =>
    match guardAt I q ds ins ρ a with
    | none => some none
    | some (v, mid) =>
      let start := charge (dimensions ds + operands ins + core .branch) mid
      if v then yes.evalFor I R τ ρ start n else no.evalFor I R τ ρ start n
  | .allocAs fmt len body, I, R, τ, ρ, a, n =>
    match len.eval ρ.idx with
    | none => some none
    | some k =>
      let start := allocated fmt k (charge (index len) a)
      (body.evalFor I R τ (ρ.pushBuf a.mem.store.length) start n).map
        (Option.map (released fmt k a.cur))
  | .whileLoop q ds ins body next, I, R, τ, ρ, a, n =>
    let step := fun i mid => body.evalFor I R τ (ρ.pushIdx i) mid n
    continueWith (rounds I q ds ins ρ step n 0 (charge (core .loop) a)) fun result =>
      next.evalFor I R τ (ρ.pushIdx result.1)
        (charge (dimensions ds + operands ins + core .exit) result.2) n
  | .search fmt len init q ds ins body next, I, R, τ, ρ, a, n =>
    match len.eval ρ.idx with
    | none => some none
    | some k =>
      let env := ρ.pushBuf a.mem.store.length
      let start := charge (core .sequence) (allocated fmt k (charge (index len) a))
      match instrumented I R τ init env start with
      | none => some none
      | some ready =>
        let step := fun i mid => some (instrumented I R τ body (env.pushIdx i) mid)
        continueWith (rounds I q ds ins env step n 0 (charge (core .loop) ready)) fun result =>
          let done := charge (dimensions ds + operands ins + core .exit) result.2
          next.evalFor I R τ (ρ.pushIdx result.1) (released fmt k a.cur done) n

/-- A finite statement execution, with `none` for a source fault. -/
def Executes (s : AdaptiveStmt Op Tst) (I : Interp Op Tst K) (R : ResourceModel Op Tst)
    (τ : Tape K) (ρ : Env) (a : State Op Tst K) (out : Option (State Op Tst K)) : Prop :=
  ∃ n, s.evalFor I R τ ρ a n = some out

private def Extends {α : Type} (x y : Option α) : Prop := ∀ ⦃v⦄, x = some v → y = some v

private theorem extends_refl {α : Type} (x : Option α) : Extends x x :=
  fun _ h => h

private theorem extends_continue {α β : Type} {x y : Option (Option α)}
    {f g : α → Option (Option β)} (h : Extends x y) (hk : ∀ a, Extends (f a) (g a)) :
    Extends (continueWith x f) (continueWith y g) := by
  cases x with
  | none => intro v hv; cases hv
  | some a =>
    rw [h rfl]
    cases a with
    | none => exact extends_refl _
    | some a => exact hk a

private theorem extends_map {α β : Type} {x y : Option α} (f : α → β) (h : Extends x y) :
    Extends (x.map f) (y.map f) := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hv
  rw [h ha, Option.map_some]

private theorem rounds_extends (I : Interp Op Tst K) (q : Tst) (ds : List IExp)
    (ins : List Operand) (ρ : Env)
    {f g : ℕ → State Op Tst K → Option (Option (State Op Tst K))}
    (h : ∀ i a, Extends (f i a) (g i a)) {n k : ℕ} (hn : n ≤ k)
    (i : ℕ) (a : State Op Tst K) :
    Extends (rounds I q ds ins ρ f n i a) (rounds I q ds ins ρ g k i a) := by
  induction n generalizing k i a with
  | zero => intro v hv; cases hv
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [rounds, rounds]
      cases guardAt I q ds ins (ρ.pushIdx i) a with
      | none => exact extends_refl _
      | some p =>
        rcases p with ⟨_ | _, mid⟩
        · exact extends_refl _
        · exact extends_continue (h _ _) (ih (by omega) _)

private theorem evalFor_extends (s : AdaptiveStmt Op Tst) (I : Interp Op Tst K)
    (R : ResourceModel Op Tst) (τ : Tape K) {n k : ℕ} (hn : n ≤ k)
    (ρ : Env) (a : State Op Tst K) :
    Extends (s.evalFor I R τ ρ a n) (s.evalFor I R τ ρ a k) := by
  induction s generalizing ρ a with
  | block => exact extends_refl _
  | seq s t hs ht => exact extends_continue (hs _ _) (ht _)
  | branch q ds ins yes no hy hn' =>
    simp only [evalFor]
    cases guardAt I q ds ins ρ a with
    | none => exact extends_refl _
    | some p =>
      rcases p with ⟨_ | _, mid⟩
      · exact hn' _ _
      · exact hy _ _
  | allocAs fmt len body ih =>
    simp only [evalFor]
    cases len.eval ρ.idx with
    | none => exact extends_refl _
    | some n => exact extends_map _ (ih _ _)
  | whileLoop q ds ins body next hb hk =>
    exact extends_continue (rounds_extends I q ds ins ρ (fun i => hb (ρ.pushIdx i)) hn _ _)
      (fun _ => hk _ _)
  | search fmt len init q ds ins body next ih =>
    simp only [evalFor]
    cases len.eval ρ.idx with
    | none => exact extends_refl _
    | some n =>
      dsimp only
      split
      · exact extends_refl _
      · exact extends_continue (rounds_extends I q ds ins _ (fun _ _ => extends_refl _) hn _ _)
          (fun _ => ih _ _)

/-- A larger simulation budget preserves all execution fields and any source fault. -/
theorem evalFor_stable {s : AdaptiveStmt Op Tst} {I : Interp Op Tst K}
    {R : ResourceModel Op Tst} {τ : Tape K} {ρ : Env} {a : State Op Tst K}
    {n k : ℕ} {out : Option (State Op Tst K)} (le : n ≤ k)
    (h : s.evalFor I R τ ρ a n = some out) : s.evalFor I R τ ρ a k = some out :=
  evalFor_extends s I R τ le ρ a h

end AdaptiveStmt

namespace AdaptiveProgram

/-- Check the initial formats and then every block and query in the program. -/
def wellTyped (p : AdaptiveProgram Op Tst r b) (R : ResourceModel Op Tst)
    (formats : Fin b → StorageFormat) : Bool :=
  (List.ofFn formats).all (fun f => decide (f ∈ R.formats)) &&
    p.body.wellTyped R (List.ofFn formats)

/-- Counted simulation, with canonical entry checks and a single query reservation.
Exhaustion is inconclusive. A source fault returns `some none`. -/
noncomputable def execFor (p : AdaptiveProgram Op Tst r b) (I : Interp Op Tst K)
    (R : ResourceModel Op Tst) (formats : Fin b → StorageFormat) (τ : Tape K)
    (d : Fin r → ℕ) (m : Mem K) (n : ℕ) : Option (Option (State Op Tst K)) :=
  if p.wellTyped R formats = true ∧ m.store.length = b then
    (p.body.evalFor I R τ (Program.environment (b := b) d) (St.init m) n).map
      (Option.map (fun st => st.reserveQueries R))
  else some none

/-- The observable memory, source fault or exhaustion of a counted simulation. -/
noncomputable def runFor (p : AdaptiveProgram Op Tst r b) (I : Interp Op Tst K)
    (R : ResourceModel Op Tst) (formats : Fin b → StorageFormat) (τ : Tape K)
    (d : Fin r → ℕ) (m : Mem K) (n : ℕ) : Control.Result K :=
  match p.execFor I R formats τ d m n with
  | none => .exhausted
  | some out => Control.fromOption (out.map St.mem)

/-- A return or fault witnessed at finite depth. A divergent execution has no outcome. -/
def Executes (p : AdaptiveProgram Op Tst r b) (I : Interp Op Tst K)
    (R : ResourceModel Op Tst) (formats : Fin b → StorageFormat) (τ : Tape K)
    (d : Fin r → ℕ) (m : Mem K) (out : Option (State Op Tst K)) : Prop :=
  ∃ n, p.execFor I R formats τ d m n = some out

variable {p : AdaptiveProgram Op Tst r b} {I : Interp Op Tst K} {R : ResourceModel Op Tst}
  {formats : Fin b → StorageFormat} {τ : Tape K} {d : Fin r → ℕ} {m : Mem K}
  {out out' : Option (State Op Tst K)}

/-- Increasing the simulation depth preserves the full returned state or fault. -/
theorem execFor_stable {n k : ℕ} (le : n ≤ k) (h : p.execFor I R formats τ d m n = some out) :
    p.execFor I R formats τ d m k = some out := by
  unfold execFor at h ⊢
  split
  · rename_i ht
    rw [if_pos ht] at h
    obtain ⟨raw, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [AdaptiveStmt.evalFor_stable le hr, Option.map_some]
  · rename_i ht
    rwa [if_neg ht] at h

/-- All finite outcomes agree, including primitive counts, tape position and peak memory. -/
theorem Executes.unique (h : p.Executes I R formats τ d m out)
    (h' : p.Executes I R formats τ d m out') : out = out' := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, hk⟩ := h'
  exact Option.some.inj ((execFor_stable (le_max_left n k) hn).symm.trans
    (execFor_stable (le_max_right n k) hk))

/-- A successful body in the canonical environment yields a complete checked run. -/
theorem executes_of_body {raw : State Op Tst K} (ht : p.wellTyped R formats = true)
    (hlen : m.store.length = b)
    (h : p.body.Executes I R τ (Program.environment (b := b) d) (St.init m) (some raw)) :
    p.Executes I R formats τ d m (some (raw.reserveQueries R)) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by simp only [execFor, if_pos (And.intro ht hlen), hn, Option.map_some]⟩

/-- Embedding a fixed bounded program preserves all checked outcomes at every depth. -/
theorem execFor_block (s : Program Op Tst r b) (I : Interp Op Tst K) (R : ResourceModel Op Tst)
    (formats : Fin b → StorageFormat) (τ : Tape K) (d : Fin r → ℕ) (m : Mem K) (n : ℕ) :
    (⟨.block s.body⟩ : AdaptiveProgram Op Tst r b).execFor I R formats τ d m n =
      some (exec s I R formats τ d m) := by
  unfold execFor exec
  split <;> rename_i ht
  · rw [if_pos (show s.wellTyped R formats = true ∧ m.store.length = b from ht)]
    rfl
  · rw [if_neg (show ¬ (s.wellTyped R formats = true ∧ m.store.length = b) from ht)]

end AdaptiveProgram

namespace AdaptiveStmt

variable {I : Interp Op Tst K} {R : ResourceModel Op Tst} {τ : Tape K} {ρ : Env}
  {a ready mid final : State Op Tst K} {q : Tst} {ds : List IExp} {ins : List Operand}
  {body init : Stmt Op Tst} {n i j : ℕ} {next : AdaptiveStmt Op Tst}
  {out : Option (State Op Tst K)}

/-- Ordinary source rules prove a bounded block, with the same complete accounting state. -/
theorem Executes.block (ha : a.cur ≤ a.peak) (h : Derives I R τ body ρ a final) :
    Executes (.block body) I R τ ρ a (some final) :=
  ⟨0, congrArg some ((derives_iff_instrumented I R τ body ρ a final ha).mp h)⟩

/-- A counted source loop ending strictly before its cap has paid for the final false test. -/
theorem rounds_of_while (ha : a.cur ≤ a.peak)
    (h : While I R τ q ds ins body ρ n i a j mid) (hj : j < i + n) :
    rounds I q ds ins ρ (fun l st => some (instrumented I R τ body (ρ.pushIdx l) st))
      n i a = some (some (j, mid)) := by
  induction n generalizing i a with
  | zero =>
    cases h
    omega
  | succ n ih =>
    cases h with
    | stop hd hx hq =>
      rw [rounds, guardAt, Interp.testSt_eq hd hx]
      simp only [Interp.instrument, hq, Option.map_some]
      rfl
    | @step _ _ _ _ _ _ _ _ d xs _ b _ hd hx hq hb ht =>
      have hr := (derives_iff_instrumented I R τ body (ρ.pushIdx i)
        (charge (Count.test q d + dimensions ds + operands ins + core .round) a) b ha).mp hb
      rw [rounds, guardAt, Interp.testSt_eq hd hx]
      simp only [Interp.instrument, hq, Option.map_some]
      have he : charge (dimensions ds + operands ins + core .round) (a.tick q d) =
          charge (Count.test q d + dimensions ds + operands ins + core .round) a := by
        simp only [charge, St.tick, add_assoc]
      rw [he, hr]
      exact ih (consistent_of_evalCounted hr ha) ht (by omega)

/-- A local search releases its scratch before running the continuation at index `j`.
A strict spare test certifies a real exit even when the body executes zero times. -/
theorem Executes.search {fmt : StorageFormat} {len : IExp} {k : ℕ}
    (_ha : a.cur ≤ a.peak) (hlen : len.eval ρ.idx = some k)
    (hinit : Derives I R τ init (ρ.pushBuf a.mem.store.length)
      (charge (core .sequence) (allocated fmt k (charge (index len) a))) ready)
    (hw : While I R τ q ds ins body (ρ.pushBuf a.mem.store.length) n 0
      (charge (core .loop) ready) j mid)
    (hj : j < n)
    (hk : next.Executes I R τ (ρ.pushIdx j)
      (released fmt k a.cur (charge (dimensions ds + operands ins + core .exit) mid)) out) :
    Executes (.search fmt len init q ds ins body next) I R τ ρ a out := by
  obtain ⟨l, hl⟩ := hk
  have hc : (allocated fmt k (charge (index len) a)).cur ≤
      (allocated fmt k (charge (index len) a)).peak := Nat.le_max_right _ _
  have hi := (derives_iff_instrumented I R τ init _
    (charge (core .sequence) (allocated fmt k (charge (index len) a))) ready hc).mp hinit
  have hready := consistent_of_evalCounted (a := charge (core .sequence)
    (allocated fmt k (charge (index len) a))) (b := ready) hi hc
  have hr := rounds_of_while (a := charge (core .loop) ready) hready hw (by omega)
  have step := rounds_extends I q ds ins (ρ.pushBuf a.mem.store.length)
    (fun _ _ => extends_refl _) (le_max_left n l) 0 (charge (core .loop) ready) hr
  refine ⟨max n l, ?_⟩
  simp only [evalFor, hlen, hi, step, continueWith]
  exact evalFor_stable (le_max_right n l) hl

end AdaptiveStmt

end NLAlib.Ops
