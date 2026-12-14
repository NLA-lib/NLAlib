/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.SingletonOracle
public import NLAlib.Ops.Exec

/-!
# Indexed matrix oracles

An index selects a hidden matrix. Calls on different indices cannot share a
pass. Selecting an index gives the existing batched interface, so the same
width-one wrappers and cost projection apply independently at each index.

## Main results

* `NLAlib.Ops.IndexedOracle.channel` selects one oracle.
* `NLAlib.Ops.IndexedOracle.queries_one` charges only the submitted channel.
* `NLAlib.Ops.Count.oracle_resources` bounds local work, passes, directional
  products and peak workspace from one counted execution.
-/

@[expose] public section

namespace NLAlib.Ops

variable {Op Tst K : Type}

/-- Project a single execution onto arithmetic work, oracle access and scratch.
The price can exclude matrix calls to measure local arithmetic alone. -/
theorem Count.oracle_resources [Has BatchedOperatorOp Op]
    (price : Op ⊕ Tst → List ℕ → ℕ)
    {I : Interp Op Tst K} {W : Op → List ℕ → ℕ} {τ : Tape K}
    {s : Stmt Op Tst} {ρ : Env} {a b : St Op Tst K}
    (h : evalCounted I W τ s ρ a = some b) :
    Count.lift price b.cost ≤ Count.lift price a.cost + Count.lift price (stmtCost s ρ.idx) ∧
    Count.oracleCost b.cost ≤ Count.oracleCost a.cost + Count.oracleCost (stmtCost s ρ.idx) ∧
    b.peak ≤ max a.peak (a.cur + stmtPeak W s ρ.idx) := by
  refine ⟨?_, Count.oracleCost_le_of_evalCounted h, (exec_within h).2.2⟩
  rw [← map_add]
  exact Count.lift_mono price (exec_within h).2.1

namespace IndexedOracle

/-- Local operations and a family of separately addressed batched oracles. -/
abbrev Operation (L ι : Type) := L ⊕ (ι × BatchedOperatorOp)

variable {L ι : Type}

/-- Embed a single-oracle program without changing the local calls. -/
def embed (i : ι) : L ⊕ BatchedOperatorOp → Operation L ι
  | .inl o => .inl o
  | .inr o => .inr (i, o)

/-- Select one channel for an entire single-oracle program. -/
def select (i : ι) : Table (L ⊕ BatchedOperatorOp) (Operation L ι) Tst :=
  fun o => .inr (embed i o)

variable [DecidableEq ι]

/-- An explicit choice avoids a global default when several matrices are present. -/
@[reducible] def channel (i : ι) : Has BatchedOperatorOp (Operation L ι) where
  inj o := .inr (i, o)
  proj
    | .inl _ => none
    | .inr (j, o) => if i = j then some o else none
  proj_inj _ := by simp
  inj_of_proj o g h := by
    rcases o with l | ⟨j, o⟩
    · contradiction
    · change (if i = j then some o else none) = some g at h
      split at h
      · subst j
        cases h
        rfl
      · contradiction

/-- A vector call uses the standard one-column wrapper on the selected matrix. -/
def matvec (i : ι) : Routine (Operation L ι) Tst :=
  @BatchedOperatorOp.matvec _ _ (channel i)

/-- Count passes, forward columns and adjoint columns on one matrix. -/
noncomputable def queries (i : ι) : Count (Operation L ι) Tst →+ ℕ × ℕ × ℕ :=
  letI : Has BatchedOperatorOp (Operation L ι) := channel i
  Count.oracleCost

/-- The same bound applies to every smaller operation count. -/
theorem queries_mono (i : ι) : Monotone (queries (L := L) (Tst := Tst) i) := by
  let _ : Has BatchedOperatorOp (Operation L ι) := channel i
  exact Count.oracleCost_mono

/-- Local operations never query any of the hidden matrices. -/
@[simp] theorem queries_local (i : ι) (o : L) (d : List ℕ) :
    queries i (Count.one (.inl o) d (Tst := Tst)) = 0 := by
  let _ : Has BatchedOperatorOp (Operation L ι) := channel i
  exact Count.oracleCost_local _ _ rfl

/-- Each operation charges precisely its own channel, including a joint call. -/
@[simp] theorem queries_one (i j : ι) (o : BatchedOperatorOp) (d : List ℕ) :
    queries i (Count.one (.inr (j, o) : Operation L ι) d (Tst := Tst)) =
      if i = j then o.cost d else 0 := by
  by_cases h : i = j <;>
    simp [queries, Count.oracleCost, Count.one, Count.lift_single, Has.proj, h]

end IndexedOracle

end NLAlib.Ops
