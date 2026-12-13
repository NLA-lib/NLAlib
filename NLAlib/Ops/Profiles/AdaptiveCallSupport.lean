/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.AdaptiveStdModelCalls

/-!
# Primitive call support of adaptive executions

Queries and structural charges preserve the policy on original operations. Each checked
block or adaptive loop preserves it in the accumulated count of a successful run.

## Main results

* `NLAlib.Ops.StdModel.callsSatisfy_of_adaptive_exec` transfers a successful catalog check
  to the full counted execution.
-/

@[expose] public section
namespace NLAlib.Ops
open Reference AdaptiveStmt

variable {Op Tst K : Type}

private abbrev Allowed (p : Op → Bool) (a : State Op Tst K) : Prop :=
  (Count.original a.cost).CallsSatisfy (fun o _ => p o = true)

private theorem original_index (e : IExp) :
    Count.original (index e : Count (Op ⊕ Bookkeeping) Tst) = 0 := by
  induction e <;> simp [index, core, *]

private theorem original_dims (ds : List IExp) :
    Count.original (dimensions ds : Count (Op ⊕ Bookkeeping) Tst) = 0 := by
  induction ds with
  | nil => simp [dimensions]
  | cons d ds ih =>
    change Count.original (index d + dimensions ds : Count (Op ⊕ Bookkeeping) Tst) = 0
    simp only [map_add, original_index, ih, zero_add]

private theorem original_args (args : List Operand) :
    Count.original (operands args : Count (Op ⊕ Bookkeeping) Tst) = 0 := by
  induction args with
  | nil => simp [operands]
  | cons a args ih =>
    change Count.original (index a.off + core .operand + operands args :
      Count (Op ⊕ Bookkeeping) Tst) = 0
    simp only [map_add, original_index, core, Count.original_bookkeeping, ih, zero_add]

private theorem guard_allowed {p : Op → Bool} {a mid : State Op Tst K}
    {I : Interp Op Tst K} {ρ : Env} {q : Tst} {ds : List IExp}
    {args : List Operand} {b : Bool} (ha : Allowed p a)
    (h : guardAt I q ds args ρ a = some (b, mid)) :
    Allowed p mid := by
  obtain ⟨d, _, _, eqn⟩ := Interp.testSt_eq_some h
  change mid = a.tick q d at eqn
  subst mid
  simpa [Allowed, St.tick] using ha

private theorem block_allowed {p : Op → Bool} {s : Stmt Op Tst}
    {I : Interp Op Tst K} {R : ResourceModel Op Tst} {τ : Tape K} {ρ : Env}
    {a b : State Op Tst K} (check : s.allOps p = true) (ha : Allowed p a)
    (hr : instrumented I R τ s ρ a = some b) : Allowed p b := by
  have bound := (exec_within hr).2.1
  have proj : Count.original b.cost ≤ Count.original a.cost + stmtCost s ρ.idx := by
    rw [← original_stmtCost_instrument, ← map_add]
    intro key
    simp only [Count.original_apply]
    exact bound _
  have hs := s.allOps_callsSatisfy p (fun o _ => p o = true) (fun _ h _ => h) check ρ.idx
  exact ((Count.callsSatisfy_add _ _ _).mpr ⟨ha, hs⟩).mono proj

private theorem continue_some {α β : Type} {x : Option (Option α)}
    {k : α → Option (Option β)} {b : β} (h : continueWith x k = some (some b)) :
    ∃ a, x = some (some a) ∧ k a = some (some b) := by
  cases x with
  | none => cases h
  | some x => cases x with
    | none => cases h
    | some a => exact ⟨a, rfl, h⟩

private theorem rounds_allowed {p : Op → Bool} {I : Interp Op Tst K} {q : Tst}
    {ds : List IExp} {args : List Operand} {ρ : Env}
    {step : ℕ → State Op Tst K → Option (Option (State Op Tst K))}
    (body : ∀ i a b, Allowed p a → step i a = some (some b) → Allowed p b)
    {n i : ℕ} {a : State Op Tst K} {v : ℕ × State Op Tst K} (ha : Allowed p a)
    (hr : rounds I q ds args ρ step n i a = some (some v)) : Allowed p v.2 := by
  induction n generalizing i a with
  | zero => cases hr
  | succ n ih =>
    simp only [rounds] at hr
    split at hr
    · cases hr
    · rename_i mid test
      cases hr
      exact guard_allowed ha test
    · rename_i mid test
      obtain ⟨b, hb, endRun⟩ := continue_some hr
      apply ih _ endRun
      apply body i _ _ _ hb
      simpa [Allowed, charge, original_dims, original_args, core] using guard_allowed ha test

/-- Structural checking of original operations is preserved by every finite successful run
from a state whose preceding calls satisfy the same policy. -/
theorem AdaptiveStmt.allOps_callsSatisfy (p : Op → Bool) (s : AdaptiveStmt Op Tst)
    {I : Interp Op Tst K} {R : ResourceModel Op Tst} {τ : Tape K} {ρ : Env}
    {a b : State Op Tst K} {n : ℕ} (check : s.allOps p = true) (ha :
      (Count.original a.cost).CallsSatisfy (fun o _ => p o = true))
    (hr : s.evalFor I R τ ρ a n = some (some b)) :
    (Count.original b.cost).CallsSatisfy (fun o _ => p o = true) := by
  change Allowed p a at ha
  change Allowed p b
  induction s generalizing ρ a b with
  | block s => exact block_allowed check ha (Option.some.inj hr)
  | seq s t hs ht =>
    obtain ⟨cs, ct⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨mid, first, last⟩ := continue_some hr
    exact ht ct last (hs cs first (by simpa [Allowed, charge, core] using ha))
  | branch q ds ins yes no hy hn =>
    obtain ⟨cy, cn⟩ := Bool.and_eq_true_iff.mp check
    simp only [evalFor] at hr
    split at hr
    · cases hr
    · rename_i v mid test
      have hm := guard_allowed ha test
      cases v
      · exact hn cn hr (by simpa [Allowed, charge, original_dims, original_args, core] using hm)
      · exact hy cy hr (by simpa [Allowed, charge, original_dims, original_args, core] using hm)
  | allocAs fmt len body ih =>
    simp only [evalFor] at hr
    split at hr
    · cases hr
    · obtain ⟨z, rz, ez⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨mid, rfl, rfl⟩ := Option.map_eq_some_iff.mp ez
      have start := ih check rz
        (by simpa [Allowed, allocated, charge, original_index, core] using ha)
      simpa [Allowed, released, core] using start
  | whileLoop q ds ins body next hb hk =>
    obtain ⟨cb, ck⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨result, rounds, last⟩ := continue_some hr
    have hm := rounds_allowed (p := p) (fun _ _ _ h r => hb cb r h)
      (by simpa [Allowed, charge, core] using ha) rounds
    exact hk ck last (by simpa [Allowed, charge, original_dims, original_args, core] using hm)
  | search fmt len init q ds ins body next ih =>
    obtain ⟨cib, cn⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨ci, cb⟩ := Bool.and_eq_true_iff.mp cib
    simp only [evalFor] at hr
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · rename_i ready first
        have hi := block_allowed ci (by simpa [Allowed, charge, allocated, original_index, core]
          using ha) first
        obtain ⟨result, rounds, last⟩ := continue_some hr
        have hm := rounds_allowed (p := p) (fun _ _ _ h r => block_allowed cb h (Option.some.inj r))
          (by simpa [Allowed, charge, core] using hi) rounds
        apply ih cn last
        simpa [Allowed, released, charge, original_dims, original_args, core] using hm

/-- A structural allowlist gives zero calls at every shape for each excluded primitive,
for every backend and every successfully returned execution. -/
theorem AdaptiveProgram.count_eq_zero_of_allOps {r b : ℕ} {p : AdaptiveProgram Op Tst r b}
    {allows : Op → Bool} (checked : p.body.allOps allows = true)
    {I : Interp Op Tst K} {R : ResourceModel Op Tst} {formats : Fin b → StorageFormat}
    {τ : Tape K} {d : Fin r → ℕ} {m : Mem K} {st : State Op Tst K}
    (ran : p.Executes I R formats τ d m (some st)) {o : Op} (excluded : allows o = false)
    (ds : List ℕ) : st.cost (.inl (.inl o), ds) = 0 := by
  obtain ⟨n, hr⟩ := ran
  unfold AdaptiveProgram.execFor at hr
  split at hr
  · obtain ⟨z, rz, ez⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨mid, rfl, rfl⟩ := Option.map_eq_some_iff.mp ez
    have support := p.body.allOps_callsSatisfy allows checked (by simp [St.init]) rz
    by_contra hn
    have bad := support o ds (by simpa [Count.original_apply, St.reserveQueries] using hn)
    simp [excluded] at bad
  · cases hr

/-- Every original call in a successfully returned adaptive run belongs to a checked group. -/
theorem StdModel.callsSatisfy_of_adaptive_exec {r b : ℕ} {p : AdaptiveProgram Op Tst r b}
    (groups : StdModel.CallGroups Op) (check : StdModel.checkAdaptiveCalls p groups = true)
    {I : Interp Op Tst K} {R : ResourceModel Op Tst} {formats : Fin b → StorageFormat}
    {τ : Tape K} {d : Fin r → ℕ} {m : Mem K} {st : State Op Tst K}
    (ran : p.Executes I R formats τ d m (some st)) :
    (Count.original st.cost).CallsSatisfy (fun o _ => groups.allows o = true) := by
  obtain ⟨n, hr⟩ := ran
  unfold AdaptiveProgram.execFor at hr
  split at hr
  · obtain ⟨z, rz, ez⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨mid, rfl, rfl⟩ := Option.map_eq_some_iff.mp ez
    apply p.body.allOps_callsSatisfy groups.allows check _ rz
    simp [St.init]
  · cases hr

end NLAlib.Ops
