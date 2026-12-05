/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedRound
public import NLAlibTools.Fortran.LuRoundedResidual

/-!
# Rounded native DGETF2 loop

Chronological matrix states determine the actual one-based pivot log and first zero status.
All bounds and pivot decisions depend on the rounded states produced by the implementation.

## Main results

* `outer_loop` runs every source round and its exit index assignment.
* `trace` gives the packed factorization snapshots from that same calculation.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops

variable {m n : Nat}

/-- Initialize source scratch and INFO after validating the caller and querying SFMIN. -/
def start (a : Rect m n) (piv : Fin (min m n) → Option Value) : Frame m n :=
  {a := a, piv := piv}

/-- All states of the native loop, including carried scratch, with the terminal state
extended constantly beyond the number of LAPACK stages. -/
def states (op : RoundedOps) (x : Call m n) (pick : Selector m n) (s : Frame m n) :
    Nat → Frame m n
  | 0 => s
  | t+1 =>
    let prior := states op x pick s t
    if h : t < min m n then resultFrame op x prior ⟨t,h⟩ (pick prior.a ⟨t,h⟩) else prior

/-- Row chosen on the actually rounded active matrix in stage k. -/
def selected (op : RoundedOps) (x : Call m n) (pick : Selector m n) (s : Frame m n)
    (k : Fin (min m n)) := pick (states op x pick s k.val).a k

/-- The physical state immediately after the last normal loop round and its exit setter. -/
def finished (op : RoundedOps) (x : Call m n) (pick : Selector m n) (s : Frame m n) :
    Frame m n := {states op x pick s (min m n) with j := some (min m n + 1)}

/-- Matrix trace read from the actual stage recurrence. -/
def trace (op : RoundedOps) (x : Call m n) (pick : Selector m n) (s : Frame m n) :
    RoundedTrace op x.sf s.a (selected op x pick s) where
  snap t := (states op x pick s t).a
  initial := rfl
  next k := by simp only [states, k.isLt, ↓reduceDIte]; rfl

/-- Execute every round including the emitted DO exit setter. -/
theorem outer_loop {op : RoundedOps} {x : Call m n} {pick : Selector m n}
    {I : Interp Op Test Value} {τ : Tape Value} (h : Scalars I τ x op pick)
    (hb : Blas I τ x op) (hp : ∀ a k, StagePivot a k (pick a k)) (s : Frame m n) :
    eval I τ ((Code.count "J" Source.active Source.body).lower dgetf2.toInterface dgetf2.depth)
      x.envScope (x.mem s) = some (x.mem (finished op x pick s)) := by
  let st := states op x pick s
  apply Control.run_count (d := dgetf2.depth) "J" Source.active Source.body (min m n)
    (fun t => x.mem (st t))
    rfl (by have := x.hint; omega) (h.outerCount s) (fun j _ => h.outerLive j (st j))
  · intro t ht
    let k : Fin (min m n) := ⟨t,ht⟩
    change eval I τ roundTree (x.outer t) (x.mem (st t)) = some (x.mem (st (t+1)))
    simpa only [st, states, ht, ↓reduceDIte, k] using round_run h hb hp (st t) k
  · exact h.outerIndex (min m n) le_rfl (st (min m n))

private theorem piv_at {op : RoundedOps} {x : Call m n} {pick : Selector m n} {s : Frame m n}
    (k : Fin (min m n)) (t : Nat) (hk : k.val < t) (ht : t ≤ min m n) :
    (states op x pick s t).piv k = some (.int ((selected op x pick s k).val + 1)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    have ht' : t < min m n := by omega
    by_cases he : k.val = t
    · have hh : k = (⟨t,ht'⟩ : Fin (min m n)) := Fin.ext he
      subst k
      simp only [states, ht', ↓reduceDIte, resultFrame, recordPivot, Function.update_self]
      rfl
    · simp only [states, ht', ↓reduceDIte, resultFrame, recordPivot]
      rw [Function.update_of_ne (fun h => he (congrArg Fin.val h))]
      exact ih (by omega) (by omega)

/-- Every physically returned pivot cell stores the absolute selected row, one based. -/
theorem finished_piv (op : RoundedOps) (x : Call m n) (pick : Selector m n) (s : Frame m n)
    (k : Fin (min m n)) :
    (finished op x pick s).piv k = some (.int ((selected op x pick s k).val + 1)) :=
  piv_at k _ k.isLt le_rfl

/-- The selected rounded pivot before stage k. -/
def pivotWord (op : RoundedOps) (x : Call m n) (pick : Selector m n) (s : Frame m n)
    (k : Fin (min m n)) : ℚ :=
  (states op x pick s k.val).a (selected op x pick s k) (stageCol k)

/-- The status is zero if the processed prefix has no zero pivot. Otherwise it identifies
exactly the first zero pivot, one based. -/
def Status (pivot : Fin (min m n) → ℚ) (t info : Nat) : Prop :=
  (info = 0 ∧ ∀ k : Fin (min m n), k.val < t → pivot k ≠ 0) ∨
  ∃ k : Fin (min m n), info = k.val + 1 ∧ k.val < t ∧ pivot k = 0 ∧
    ∀ j : Fin (min m n), j.val < k.val → pivot j ≠ 0

/-- Every stage retains the one-based first-zero convention, even when factorization
continues for several stages after a singular pivot. -/
theorem states_status (op : RoundedOps) (x : Call m n) (pick : Selector m n) (s : Frame m n)
    (hi : s.info = 0) (t : Nat) (ht : t ≤ min m n) :
    Status (pivotWord op x pick s) t (states op x pick s t).info := by
  induction t with
  | zero => exact Or.inl ⟨hi, fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | succ t ih =>
    have ht' : t < min m n := by omega
    let k : Fin (min m n) := ⟨t,ht'⟩
    let st := states op x pick s t
    have hnext : (states op x pick s (t+1)).info =
        if pivotWord op x pick s k = 0 ∧ st.info = 0 then t+1 else st.info := by
      simp only [states, ht', ↓reduceDIte]; rfl
    rw [hnext]
    rcases ih (by omega) with ⟨hz, hn⟩ | ⟨k₀, hk₀, hlt, hp, hn⟩
    · by_cases hp : pivotWord op x pick s k = 0
      · rw [if_pos ⟨hp,hz⟩]
        exact Or.inr ⟨k,rfl,Nat.lt_succ_self t,hp,hn⟩
      · rw [if_neg (by tauto)]
        refine Or.inl ⟨hz, fun j hj => ?_⟩
        by_cases he : j.val = t
        · exact (Fin.ext he : j = k) ▸ hp
        · exact hn j (by omega)
    · have hne : st.info ≠ 0 := by change st.info = _ at hk₀; omega
      rw [if_neg (by tauto)]
      exact Or.inr ⟨k₀,hk₀,by omega,hp,hn⟩

end NLAlib.Fortran.Lu.RoundedRun
