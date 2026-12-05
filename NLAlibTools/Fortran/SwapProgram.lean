/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SwapAccess

/-!
# Executing source statements in the DLASWP frame

A statement works in every enclosing index environment. Counted-loop composition fixes
the triplet before iteration and advances an arbitrary inductive invariant over scratch.
-/

@[expose] public section
namespace NLAlib.Fortran.RowSwaps
open Ops Lu.Control

variable {m n : Nat} {x : Call m n}

/-- An exact source-statement effect, independent of outer DO indices and external handlers. -/
def Runs (x : Call m n) (c : Code) (s t : State m n) : Prop :=
  ∀ (ext : Externals) (τ : Tape Value) (extra : List Nat),
    eval (interpretation abi ext) τ (c.lower abi (x.scope extra).idx.length)
      (x.scope extra) (x.mem s) = some (x.mem t)

/-- Normal source control remains active. -/
def State.live (s : State m n) := s.reg 11 = some (.logical true)

private theorem flagAt (x : Call m n) {s : State m n} (ext : Externals)
    (extra : List Nat) (h : s.live) :
    (interpretation abi ext).testAt .running [] [abi.flag] (x.scope extra) (x.mem s) =
      some true := by
  change (s.reg 11).bind (fun v => match v with | .logical b => some b | _ => none) = _
  rw [h]; rfl

theorem seq_runs {s t u : State m n} {a b : Code} (h : Runs x a s t) (ht : t.live)
    (h' : Runs x b t u) : Runs x (.seq a b) s u := by
  intro ext τ extra
  apply seq_run (h ext τ extra)
  rw [guard_run _ _ true (flagAt x ext extra ht)]
  exact h' ext τ extra

theorem branch_runs {s t : State m n} {e : Expr} {a b : Code} (v : Bool)
    (h : Reads x s e (.logical v)) (hr : Runs x (if v then a else b) s t) :
    Runs x (.branch e a b) s t := by
  intro ext τ extra
  have ha := input_operands x extra [e] (by simpa [names] using h.known)
  have ht : (interpretation abi ext).testAt (.condition e) [] (abi.inputs [e])
      (x.scope extra) (x.mem s) = some v := by
    rw [Interp.testAt_eq rfl ha]
    change (readAt abi [e] _ _ e).bind (fun v =>
      match v with | .logical q => some q | _ => none) = _
    rw [h.atArgs (by simp)]; rfl
  rw [Code.lower, guard_run _ _ v ht]
  cases v <;> exact hr ext τ extra

theorem skip_runs (x : Call m n) (s : State m n) : Runs x .skip s s := fun _ _ _ => rfl

theorem ret_runs (x : Call m n) (s : State m n) : Runs x .ret s (s.put 11 (.logical false)) := by
  intro ext τ extra
  apply eval_call_of (dims := []) (a := []) (b := [(18,0)]) rfl rfl rfl
  · simp [Mem.Live, Call.mem, Call.caller]
  · exact x.shape_same _ _
  · exact x.write_reg s 11 _

/-- Scalar named slot belongs to a specific allocated singleton local. -/
structure Slot (x : Call m n) (name : String) (r : Fin 12) : Prop where
  /-- Resolved operand in all enclosing index scopes. -/
  resolved : ∀ extra, (abi.operand name).eval (x.scope extra) = some (7+r.val, 0)
  /-- Physical named address used by expression evaluation. -/
  base : x.base name = (7+r.val,0)
  /-- The name is present in the parsed declarations. -/
  known : name ∈ abi.slots

theorem read_reg {s : State m n} {name : String} {r : Fin 12} {v : Value}
    (hs : Slot x name r) (hv : s.reg r = some v) : Reads x s (.var name) v := by
  apply read_var _ hs.known
  rw [hs.base, x.read_reg, hv]

theorem assign_runs {s : State m n} {name : String} {r : Fin 12} {e : Expr} {v : Value}
    (hs : Slot x name r) (h : Reads x s e v) : Runs x (.assign name e) s (s.put r v) := by
  intro ext τ extra
  have ha := input_operands x extra [e] (by simpa [names] using h.known)
  apply eval_call_of rfl ha (b := [(7+r.val,0)]) (by simp [hs.resolved])
  · intro a hin
    rcases List.mem_append.mp hin with hi|ho
    · exact x.live_names s _ (by simpa [names] using h.known) a hi
    · simp only [List.mem_singleton] at ho
      subst a; change 7+r.val < 19; omega
  · exact x.shape_same _ _
  · change (do let v ← readAt abi [e] _ _ e; (x.mem s).write _ [v]) = _
    rw [h.atArgs (by simp)]
    exact x.write_reg s r v

private theorem known_args (es : List Expr) (h : ∀ e ∈ es, ∀ k ∈ e.refs abi, k ∈ abi.slots) :
    ∀ k ∈ names es, k ∈ abi.slots := by
  intro k hk
  obtain ⟨e,he,hh⟩ := List.mem_flatMap.mp (by simpa [names] using hk)
  exact h e he k hh

/-- A native range is entered with an invariant, each checked iteration preserves its
next instance, and the post-loop index setter is executed on normal completion. -/
theorem range_runs {s : State m n} (name : String) (r : Fin 12) (sl : Slot x name r)
    (a z step : Expr) (aa zz ss : Int) (body : Code) (lim : Nat)
    (hrA : Reads x s a (.int aa)) (hrZ : Reads x s z (.int zz)) (hrS : Reads x s step (.int ss))
    (ha : -2147483648 ≤ aa ∧ aa ≤ 2147483647) (hs : -2147483648 ≤ ss ∧ ss ≤ 2147483647)
    (count : tripCount aa zz ss = some lim) (hlim : lim ≤ doRadix)
    (index : ∀ j ≤ lim, -2147483648 ≤ aa + j * ss ∧ aa + j * ss ≤ 2147483647)
    (P : Nat → State m n → Prop) (init : P 0 s)
    (awake : ∀ j ≤ lim, ∀ t, P j t → t.live)
    (round : ∀ j < lim, ∀ t, P j t →
      ∃ u, Runs x body (t.put r (.int (aa + j * ss))) u ∧ P (j + 1) u) :
    ∃ u, Runs x (.range name a z step body) s (u.put r (.int (aa + lim * ss))) ∧ P lim u := by
  classical
  let advance := fun (j : Nat) (t : State m n) =>
    if h : j < lim ∧ P j t then (round j h.1 t h.2).choose else t
  let state : Nat → State m n := fun j => Nat.rec (motive := fun _ => State m n) s advance j
  have inv : ∀ j ≤ lim, P j (state j) := by
    intro j hj
    induction j with
    | zero => exact init
    | succ j ih =>
      have hh : j < lim ∧ P j (state j) := ⟨by omega, ih (by omega)⟩
      simpa only [state, advance, Nat.rec_add_one, dif_pos hh] using
        (round j hh.1 _ hh.2).choose_spec.2
  refine ⟨state lim, ?_, inv lim le_rfl⟩
  intro ext τ extra
  let ρ := x.scope extra
  let desc := packedRange lim aa ss
  let d := ρ.idx.length
  let loop := fun j => loopEnv ρ desc j
  have henv (j : Nat) : loop j = x.scope (extra ++ [desc,j]) := by simp [loop, loopEnv,
    ρ, Call.scope, Env.pushIdx, List.append_assoc]
  have hlength (j : Nat) : (loop j).idx.length = d+2 := by simp [loop, loopEnv, d]
  have opidx (j : Nat) (hj : j ≤ lim) (t : State m n) :
      eval (interpretation abi ext) τ (rangeSetter abi name d) (loop j) (x.mem t) =
        some (x.mem (t.put r (.int (aa + j * ss)))) := by
    have h1 : (IExp.var d).eval (loop j).idx = some desc := by simp [loop, loopEnv, d]
    have h2 : (IExp.var (d+1)).eval (loop j).idx = some j := by simp [loop, loopEnv, d]
    apply eval_call_of (dims := [desc,j]) (a := []) (b := [(7+r.val,0)])
      (by simp [h1,h2]) rfl (by simp [henv, sl.resolved])
    · intro y hy; simp only [List.nil_append, List.mem_singleton] at hy
      subst y; change 7 + r.val < 19; omega
    · exact x.shape_same _ _
    · change (do let w ← checkedInteger (rangeValue desc j); (x.mem t).write _ [w]) = _
      rw [packedRange_value lim j ha hs, checkedInteger, if_pos (index j hj)]
      exact x.write_reg t r _
  apply run_range name a z step body desc lim (fun j => x.mem (state j)) _ rfl
    (packedRange_le lim ha.2 hs.2 hlim) (packedRange_count lim ha.2 hs.2)
  · let es := [a,z,step]
    refine ⟨_, input_operands x extra es (known_args _ ?_), ?_⟩
    · intro e he
      simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl
      · exact hrA.known
      · exact hrZ.known
      · exact hrS.known
    · have h₁ := hrA.atArgs (es := es) (by simp [es])
      have h₂ := hrZ.atArgs (es := es) (by simp [es])
      have h₃ := hrS.atArgs (es := es) (by simp [es])
      dsimp only [es] at h₁ h₂ h₃ ⊢
      change (interpretation abi ext).index (.range a z step) _ (x.mem s) = some desc
      simp only [interpretation, h₁,h₂,h₃, Bind.bind, Option.bind_some, pure,
        rangeDescriptor, ha, hs, guard, and_self, if_true, count, desc, packedRange]
  · intro j hj
    change (interpretation abi ext).testAt .running [] [abi.flag] (loop j) _ = some true
    rw [henv j]; exact flagAt _ _ _ (awake j hj _ (inv j hj))
  · intro j hj
    apply seq_run (opidx j hj.le (state j))
    have hp := inv j hj.le
    have hh : j < lim ∧ P j (state j) := ⟨hj,hp⟩
    have hstep := (round j hj _ hp).choose_spec.1 ext τ (extra ++ [desc,j])
    rw [← henv, hlength] at hstep
    simpa only [state, advance, Nat.rec_add_one, dif_pos hh] using hstep
  · exact opidx lim le_rfl _

end NLAlib.Fortran.RowSwaps
