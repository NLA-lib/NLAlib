/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SolveCall
public import NLAlibTools.Fortran.LuControl

/-!
# Complete DGETRS execution with individual external operation effects

## Main results

* `dgetrs_execution` follows the original checks, flags, quick returns and ordered calls.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

open Ops

variable {n r : Nat}

private abbrev I (ext : Externals) := interpretation dgetrs.toInterface ext

private def inside (x : Call n r) := ((x.env.pushBuf 9).pushBuf 10).pushBuf 11

private theorem seqCode {ext : Externals} {tape : Tape Value} {s t : Code} {ρ : Env}
    {μ ν ω : Mem Value} (hs : eval (I ext) tape (s.lower dgetrs.toInterface dgetrs.depth) ρ μ =
      some ν) (hf : (I ext).testAt .running [] [dgetrs.flag] ρ ν = some true)
    (ht : eval (I ext) tape (t.lower dgetrs.toInterface dgetrs.depth) ρ ν = some ω) :
    eval (I ext) tape ((s.seq t).lower dgetrs.toInterface dgetrs.depth) ρ μ = some ω := by
  apply Control.seq_run hs
  rw [Control.guard_run _ _ true hf]
  exact ht

private theorem branchCode {ext : Externals} {τ : Tape Value} {s t : Code} {e : Expr}
    {ρ : Env} {μ ν : Mem Value} (b : Bool)
    (hc : (I ext).testAt (.condition e) [] (dgetrs.inputs [e]) ρ μ = some b)
    (hb : eval (I ext) τ ((if b then s else t).lower dgetrs.toInterface dgetrs.depth) ρ μ =
      some ν) :
    eval (I ext) τ ((Code.branch e s t).lower dgetrs.toInterface dgetrs.depth) ρ μ =
      some ν := by
  rw [Code.lower, Control.guard_run _ _ b hc]
  cases b <;> exact hb

local macro "decode" : tactic => `(tactic|
  (simp only [I, interpretation, readAt, readExpr, List.mapM_cons, List.mapM_nil]
   repeat' (conv => pattern List.eraseDups _; cbv)
   repeat' (conv => pattern Option.map Decl.shape _; cbv)
   repeat' (conv => pattern List.lookup _ _; cbv)
   simp only [Bind.bind, Option.pure_def, Option.bind_some]))

private abbrev checks : Code := match dgetrs.body with
  | .seq _ (.seq _ (.seq c _)) => c
  | _ => .skip

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
-- Reduce the metadata for every nested source validation branch.
private theorem checks_ok (x : Call n r) (b : Rect n r) (τ : Tape Value) (ext : Externals)
    (hf : x.ValidFlag) :
    eval (I ext) τ (checks.lower dgetrs.toInterface dgetrs.depth)
      (inside x) (x.ready b) = some (x.ready b) := by
  apply branchCode false
  · rw [Interp.testAt_eq (d := []) (a := [(10,0),(0,0)]) rfl (by cbv)]
    decode
    have hN : (x.ready b).store.get 10 0 = some (.logical x.normal) := rfl
    have hT : (x.ready b).store.get 0 0 = some (.chr (String.singleton x.trans)) := rfl
    rcases hf with h | h | h <;> simp [hN, hT, applyOperator, Call.normal, h]
  apply branchCode false
  · rw [Interp.testAt_eq (d := []) (a := [(1,0)]) rfl (by cbv)]
    decode
    change some (decide ((n : Int) < 0)) = some false
    simp
  apply branchCode false
  · rw [Interp.testAt_eq (d := []) (a := [(2,0)]) rfl (by cbv)]
    decode
    change some (decide ((r : Int) < 0)) = some false
    simp
  apply branchCode false
  · rw [Interp.testAt_eq (d := []) (a := [(4,0),(1,0)]) rfl (by cbv)]
    decode
    change some (decide ((x.lda : Int) < max 1 (n : Int))) = some false
    have h : max (1 : Int) (n : Int) ≤ x.lda := by exact_mod_cast x.hlda
    simp [not_lt.mpr h]
  apply branchCode false
  · rw [Interp.testAt_eq (d := []) (a := [(7,0),(1,0)]) rfl (by cbv)]
    decode
    change some (decide ((x.ldb : Int) < max 1 (n : Int))) = some false
    have h : max (1 : Int) (n : Int) ≤ x.ldb := by exact_mod_cast x.hldb
    simp [not_lt.mpr h]
  rfl

private abbrev quick : Expr := .app ".OR." [.app ".EQ." [.var "N", .int 0],
  .app ".EQ." [.var "NRHS", .int 0]]

set_option maxRecDepth 16000 in
private theorem quick_test (x : Call n r) (b : Rect n r) (ext : Externals) :
    (I ext).testAt (.condition quick) [] (dgetrs.inputs [quick]) (inside x) (x.ready b) =
      some (decide (n = 0 ∨ r = 0)) := by
  rw [Interp.testAt_eq (d := []) (a := [(1,0),(2,0)]) rfl (by cbv)]
  unfold quick
  decode
  change some (((n : Int) == 0) || ((r : Int) == 0)) = _
  by_cases hn : n = 0 <;> by_cases hr : r = 0 <;> simp [hn, hr]

private def stopped (x : Call n r) (b : Rect n r) :=
  x.scope (x.rhs b) (some (.int 0)) (some x.normal) false

set_option maxRecDepth 12000 in
private theorem return_ok (x : Call n r) (b : Rect n r) (ext : Externals) (τ : Tape Value) :
    eval (I ext) τ (Code.ret.lower dgetrs.toInterface dgetrs.depth)
      (inside x) (x.ready b) = some (stopped x b) := by
  apply eval_call_of (dims := []) (a := []) (b := [(11,0)]) rfl rfl (by rfl)
  · simp [Mem.Live, Call.scope, Call.memory]
  · rfl
  · rfl

variable {tri : TriKind → Rect n r → Rect n r} {sw : Bool → Rect n r → Rect n r}

private theorem same_shape (x : Call n r) (b c : Rect n r) :
    (x.ready c).store.shape = (x.ready b).store.shape := by
  simp [Call.scope, Call.memory, Call.rhs, Store.shape]

set_option maxRecDepth 16000 in
private theorem run_tri (x : Call n r) (ext : Externals) (τ : Tape Value)
    (h : Calls x ext tri sw) (k : TriKind) (b : Rect n r) :
    eval (I ext) τ ((Code.invoke "DTRSM" k.actuals).lower dgetrs.toInterface dgetrs.depth)
      (inside x) (x.ready b) = some (x.ready (tri k b)) := by
  apply eval_call_of (dims := []) (a := x.triInputs) (b := [(6,x.offB)])
    rfl (by cases k <;> cbv) (by cases k <;> cbv)
  · simp [Mem.Live, Call.triInputs, Call.scope, Call.memory]
  · exact same_shape x _ _
  · exact h.triangle k b

set_option maxRecDepth 16000 in
private theorem run_swap (x : Call n r) (ext : Externals) (τ : Tape Value)
    (h : Calls x ext tri sw) (hz : ¬ (n = 0 ∨ r = 0)) (fw : Bool) (b : Rect n r) :
    eval (I ext) τ ((Code.invoke "DLASWP" (swapArgs fw)).lower dgetrs.toInterface dgetrs.depth)
      (inside x) (x.ready b) = some (x.ready (sw fw b)) := by
  apply eval_call_of (dims := []) (a := x.swapInputs) (b := [(6,x.offB)])
    rfl (by cases fw <;> cbv) (by cases fw <;> cbv)
  · simp [Mem.Live, Call.swapInputs, Call.scope, Call.memory]
  · exact same_shape x _ _
  · exact h.swap (fun hn => hz (Or.inl hn)) (fun hr => hz (Or.inr hr)) fw b

private abbrev tailCode : Code := match dgetrs.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ c)))) => c
  | _ => .skip

set_option maxRecDepth 16000 in
private theorem solve_tail (x : Call n r) (ext : Externals) (τ : Tape Value)
    (h : Calls x ext tri sw) (b : Rect n r) (hn : ¬ (n = 0 ∨ r = 0)) :
    eval (I ext) τ (tailCode.lower dgetrs.toInterface dgetrs.depth)
      (inside x) (x.ready b) = some (stopped x (result x.normal tri sw b)) := by
  apply seqCode (ν := x.ready (result x.normal tri sw b))
  · apply branchCode x.normal
    · rw [Interp.testAt_eq (d := []) (a := [(10,0)]) rfl (by cbv)]
      decode
      rfl
    cases he : x.normal
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply seqCode (ν := x.ready (tri .upperTrans b)) (run_tri x ext τ h _ _) rfl
      apply seqCode (ν := x.ready (tri .lowerTrans (tri .upperTrans b)))
        (run_tri x ext τ h _ _) rfl
      simpa only [result, hn, he, ↓reduceIte, Bool.false_eq_true, swapArgs] using
        run_swap x ext τ h hn false (tri .lowerTrans (tri .upperTrans b))
    · simp only [↓reduceIte]
      apply seqCode (ν := x.ready (sw true b)) (run_swap x ext τ h hn _ _) rfl
      apply seqCode (ν := x.ready (tri .lower (sw true b))) (run_tri x ext τ h _ _) rfl
      simpa only [result, hn, he, ↓reduceIte, TriKind.actuals] using
        run_tri x ext τ h .upper (tri .lower (sw true b))
  · rfl
  · exact return_ok x _ ext τ

private abbrev start (x : Call n r) (b : Rect n r) (prev : Option Value) :=
  x.scope (x.rhs b) prev none true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
-- Evaluate the original validation and both quick-return continuations in one physical frame.
private theorem source_body (x : Call n r) (b : Rect n r) (prev : Option Value)
    (τ : Tape Value) (ext : Externals) (hf : x.ValidFlag) (h : Calls x ext tri sw) :
    eval (I ext) τ (dgetrs.body.lower dgetrs.toInterface dgetrs.depth)
      (inside x) (start x b prev) = some (stopped x (result x.normal tri sw b)) := by
  apply seqCode (ν := start x b (some (.int 0)))
  · apply eval_call_of (dims := []) (a := []) (b := [(8,0)]) rfl (by cbv) (by cbv)
    · simp [Mem.Live, Call.scope, Call.memory]
    · rfl
    · simp only [I, interpretation, readAt, readExpr]
      rfl
  · rfl
  apply seqCode (ν := x.ready b)
  · apply eval_call_of (dims := []) (a := [(0,0)]) (b := [(10,0)]) rfl (by cbv) rfl
    · simp [Mem.Live, Call.scope, Call.memory]
    · rfl
    · decode
      have hT : (start x b (some (.int 0))).store.get 0 0 =
          some (.chr (String.singleton x.trans)) := rfl
      simp only [hT, Option.bind_some]
      have hv : applyOperator "LSAME" [.chr (String.singleton x.trans), .chr "N"] =
          some (.logical x.normal) := by simp [applyOperator, Call.normal]
      rw [hv]
      rfl
  · rfl
  apply seqCode (ν := x.ready b) (checks_ok x b τ ext hf) rfl
  apply seqCode (ν := x.ready b)
  · apply branchCode false
    · rw [Interp.testAt_eq (d := []) (a := [(8,0)]) rfl (by cbv)]
      decode
      rfl
    · rfl
  · rfl
  by_cases hz : n = 0 ∨ r = 0
  · have ret : eval (I ext) τ
        ((Code.branch quick .ret .skip).lower dgetrs.toInterface dgetrs.depth)
        (inside x) (x.ready b) = some (stopped x b) := by
      apply branchCode true
      · simpa [hz] using quick_test x b ext
      · exact return_ok x b ext τ
    change (eval (I ext) τ
      ((Code.branch quick .ret .skip).lower dgetrs.toInterface dgetrs.depth) _ _).bind _ = _
    rw [ret, Option.bind_some]
    simp only [result, hz, ↓reduceIte]
    rfl
  · apply seqCode (ν := x.ready b)
    · apply branchCode false
      · simpa [hz] using quick_test x b ext
      · rfl
    · rfl
    · exact solve_tail x ext τ h b hz

private theorem alloc_one {J : Interp Op Test Value} {τ : Tape Value} {ρ : Env}
    {μ v : Mem Value} {ft : StorageFormat} {body : Tree}
    (h : eval J τ body (ρ.pushBuf μ.store.length) ⟨μ.store.push 1, μ.pos⟩ = some v) :
    eval J τ (.allocAs ft (.const 1) body) ρ μ = some ⟨v.store.pop, v.pos⟩ := by
  change (eval J τ body _ _).map _ = _
  rw [h]; rfl

private def withLocals (x : Call n r) (b : Rect n r) (info : Option Value)
    (tail : List (Buf Value)) : Mem Value := ⟨(x.memory (x.rhs b) info).store ++ tail, x.pos⟩

set_option maxRecDepth 20000 in
/-- Whole generated DGETRS run for valid scalar arguments. An empty input returns immediately.
For a nonempty solve the hypotheses supply the effects of the individual calls at their
physical operand addresses. The frame equation fixes the returned right-hand sides, INFO,
unchanged factor and pivot arrays and every caller padding word. -/
theorem dgetrs_execution (x : Call n r) (b : Rect n r) (prev : Option Value)
    (τ : Tape Value) (ext : Externals) (tri : TriKind → Rect n r → Rect n r)
    (sw : Bool → Rect n r → Rect n r) (hf : x.ValidFlag) (h : Calls x ext tri sw) :
    eval (interpretation dgetrs.toInterface ext) τ dgetrs.routine.body x.env
      (x.memory (x.rhs b) prev) =
      some (x.memory (x.rhs (result x.normal tri sw b)) (some (.int 0))) := by
  let y := result x.normal tri sw b
  let o : Buf Value := [some (.real 1)]
  let notrans : Buf Value := [some (.logical x.normal)]
  let stop : Buf Value := [some (.logical false)]
  have noReads (v : String) : dgetrs.inputs [.real v] = [] := by simp [Interface.inputs, Expr.refs]
  apply alloc_one (v := withLocals x y (some (.int 0)) [o])
  apply Control.seq_run (ν := withLocals x b prev [o])
  · apply eval_call_of (dims := []) (a := []) (b := [(9,0)]) rfl (by rw [noReads]; rfl) rfl
    · simp [Mem.Live, Store.push, Call.memory]
    · rfl
    · simp only [interpretation, readAt, readExpr]
      rfl
  apply alloc_one (v := withLocals x y (some (.int 0)) [o,notrans])
  apply alloc_one (v := withLocals x y (some (.int 0)) [o,notrans,stop])
  apply Control.seq_run (ν := start x b prev)
  · apply eval_call_of (dims := []) (a := []) (b := [(11,0)]) rfl rfl (by rfl)
    · simp [Mem.Live, withLocals, Store.push, Call.memory]
    · rfl
    · rfl
  exact source_body x b prev τ ext hf h

end NLAlib.Fortran.Lu.Solve
