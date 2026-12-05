/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedPrimitives
public import NLAlibTools.Fortran.LuRoundedPhysical

/-!
# Entry and return of the rounded LAPACK LU routine

The generated native code allocates its typed scratch, initializes both real constants
and INFO, validates the dimensions, returns on empty shapes, and obtains the environment
safe minimum before starting its loop. At exit every temporary is popped.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops LuRuntime

variable {m n : Nat}

local macro "decode_expr" : tactic => `(tactic|
  (simp only [roundedInterp, interpretation, readAt]
   rw [roundedActual_of_no_divide _ _ _ _ _ _ (by cbv)]
   simp only [resolveActual, readExpr, List.map_cons, List.map_nil]
   repeat' (conv => pattern Interface.find? _ _; cbv)
   repeat' (conv => pattern List.eraseDups _; cbv)
   repeat' (conv => pattern List.lookup _ _; cbv)
   simp only [Bind.bind, Option.bind_some, Option.pure_def]))

private abbrev sizeCheck : Code :=
  match dgetf2.body with
  | .seq _ (.seq check _) => check
  | _ => .skip

private abbrev validTail : Code :=
  match dgetf2.body with
  | .seq _ (.seq _ (.seq _ tail)) => tail
  | _ => .skip

set_option maxRecDepth 10000 in
private theorem valid_checks (op : RoundedOps) (f : FunctionBindings) (ext : Externals)
    (τ : Tape Value) (x : Call m n) (s : Frame m n) :
    let μ := x.scope s (some (.int 0)) none true
    eval (roundedInterp op f ext) τ (sizeCheck.lower dgetf2.toInterface dgetf2.depth)
      x.envScope μ = some μ := by
  intro μ
  apply Control.branch_code false
  · rw [Interp.testAt_eq (d := []) (a := [(0,0)]) rfl (by cbv)]
    decode_expr
    change some (decide ((m : Int) < 0)) = some false
    simp
  apply Control.branch_code false
  · rw [Interp.testAt_eq (d := []) (a := [(1,0)]) rfl (by cbv)]
    decode_expr
    change some (decide ((n : Int) < 0)) = some false
    simp
  apply Control.branch_code false
  · rw [Interp.testAt_eq (d := []) (a := [(3,0),(0,0)]) rfl (by cbv)]
    decode_expr
    change some (decide ((x.lda : Int) < max 1 (m : Int))) = some false
    have hh : max (1 : Int) (m : Int) ≤ x.lda := by exact_mod_cast x.hld
    simp [not_lt.mpr hh]
  rfl

set_option maxRecDepth 10000 in
private theorem validated_source (op : RoundedOps) (f : FunctionBindings) (ext : Externals)
    (τ : Tape Value) (x : Call m n) (s : Frame m n) (prev : Option Value) (endMem : Mem Value)
    (tail : eval (roundedInterp op f ext) τ (validTail.lower dgetf2.toInterface dgetf2.depth)
      x.envScope (x.scope s (some (.int 0)) none true) = some endMem) :
    eval (roundedInterp op f ext) τ (dgetf2.body.lower dgetf2.toInterface dgetf2.depth) x.envScope
      (x.scope s prev none true) = some endMem := by
  let init := x.scope s (some (.int 0)) none true
  apply Control.seq_code (ν := init)
  · apply eval_call_of (dims := []) (a := []) (b := [(5,0)]) rfl (by cbv) rfl
    · simp [Mem.Live, Call.scope, Call.caller]
    · rfl
    · decode_expr
      rfl
  · rfl
  apply Control.seq_code (ν := init)
  · exact valid_checks op f ext τ x s
  · rfl
  apply Control.seq_code (ν := init)
  · apply Control.branch_code false
    · rw [Interp.testAt_eq (d := []) (a := [(5,0)]) rfl (by cbv)]
      decode_expr
      rfl
    · rfl
  · rfl
  exact tail

private abbrev quick : Expr := .app ".OR." [.app ".EQ." [.var "M", .int 0],
  .app ".EQ." [.var "N", .int 0]]

set_option maxRecDepth 10000 in
private theorem quick_test (op : RoundedOps) (f : FunctionBindings) (ext : Externals)
    (x : Call m n) (s : Frame m n) :
    (roundedInterp op f ext).testAt (.condition quick) [] (dgetf2.inputs [quick])
      x.envScope (x.scope s (some (.int 0)) none true) = some (decide (min m n = 0)) := by
  rw [Interp.testAt_eq (d := []) (a := [(0,0),(1,0)]) rfl (by cbv)]
  have hnms : ([quick].flatMap (Expr.refs dgetf2.toInterface)).eraseDups = ["M","N"] := by cbv
  simp only [roundedInterp, interpretation, readAt, hnms]
  rw [roundedActual_of_no_divide _ _ _ _ _ _ (by cbv)]
  simp only [quick, resolveActual, readExpr, List.map_cons, List.map_nil]
  repeat' (conv => pattern Interface.find? _ _; cbv)
  have ha : ((["M","N"].zip [(0,0),(1,0)] : List (String × Address))).lookup "M" =
      some (0,0) := rfl
  have hb : ((["M","N"].zip [(0,0),(1,0)] : List (String × Address))).lookup "N" =
      some (1,0) := rfl
  simp only [ha, hb, Option.bind_some, Bind.bind, Option.pure_def]
  change some (((m : Int) == 0) || ((n : Int) == 0)) = _
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

private theorem ret_at (op : RoundedOps) (f : FunctionBindings) (ext : Externals)
    (τ : Tape Value) (x : Call m n) (s : Frame m n) (info sf : Option Value) :
    eval (roundedInterp op f ext) τ (Code.ret.lower dgetf2.toInterface dgetf2.depth)
      x.envScope (x.scope s info sf true) = some (x.scope s info sf false) := by
  apply eval_call_of (dims := []) (a := []) (b := [(12,0)]) rfl rfl rfl
  · simp [Mem.Live, Call.scope, Call.caller]
  · rfl
  · rfl

set_option maxRecDepth 12000 in
private theorem valid_body (op : RoundedOps) (f : FunctionBindings) (ext : Externals)
    (τ : Tape Value) (x : Call m n) (s out : Frame m n) (prev : Option Value)
    (h0 : s.info = 0) (hs : f.machine "S" = some x.sf)
    (loopRun : eval (roundedInterp op f ext) τ
      ((Code.count "J" Source.active Source.body).lower dgetf2.toInterface dgetf2.depth)
      x.envScope (x.mem s) = some (x.mem out))
    (empty : min m n = 0 → x.caller s (some (.int 0)) = x.caller out (some (.int out.info))) :
    ∃ (t : Frame m n) (sf : Option Value),
      x.caller t (some (.int t.info)) = x.caller out (some (.int out.info)) ∧
      eval (roundedInterp op f ext) τ (dgetf2.body.lower dgetf2.toInterface dgetf2.depth)
        x.envScope (x.scope s prev none true) = some (x.scope t (some (.int t.info)) sf false) := by
  let I := roundedInterp op f ext
  let initialized := x.scope s (some (.int 0)) none true
  have ht := quick_test op f ext x s
  by_cases he : min m n = 0
  · refine ⟨s, none, by rw [h0]; exact empty he, ?_⟩
    rw [h0]
    apply validated_source
    have stop : eval I τ ((Code.branch quick .ret .skip).lower dgetf2.toInterface dgetf2.depth)
        x.envScope initialized = some (x.scope s (some (.int 0)) none false) := by
      apply Control.branch_code true
      · simpa [he] using ht
      · exact ret_at op f ext τ x s _ _
    change (eval I τ ((Code.branch quick .ret .skip).lower dgetf2.toInterface dgetf2.depth)
      x.envScope initialized).bind _ = _
    rw [stop, Option.bind_some]
    rfl
  · refine ⟨out, some (.real x.sf), rfl, ?_⟩
    apply validated_source
    apply Control.seq_code (ν := initialized)
    · apply Control.branch_code false
      · simpa [he] using ht
      · rfl
    · rfl
    apply Control.seq_code (ν := x.mem s)
    · apply eval_call_of (dims := []) (a := []) (b := [(8,0)]) rfl (by cbv) rfl
      · simp [initialized, Mem.Live, Call.scope, Call.caller]
      · rfl
      · have q : readAt dgetf2.toInterface [.app "DLAMCH" [.chr "S"]] [] initialized
            (.app "DLAMCH" [.chr "S"]) (fun addr μ e =>
              (roundedActual op dgetf2.toInterface f addr μ e).value) = some (.real x.sf) := by
          decode_expr
          simp [actualFunction, hs]
        change (readAt _ _ [] initialized _ _).bind _ = _
        rw [q, Option.bind_some]
        unfold Call.mem
        rw [h0]
        rfl
    · rfl
    apply Control.seq_code (ν := x.mem out)
    · exact loopRun
    · rfl
    · exact ret_at op f ext τ x out _ _

private theorem alloc_one {I : Interp Op Test Value} {τ : Tape Value} {ρ : Env}
    {μ v : Mem Value} {ft : StorageFormat} {body : Tree}
    (h : eval I τ body (ρ.pushBuf μ.store.length) ⟨μ.store.push 1, μ.pos⟩ = some v) :
    eval I τ (.allocAs ft (.const 1) body) ρ μ = some ⟨v.store.pop, v.pos⟩ := by
  change (eval I τ body _ _).map _ = _
  rw [h]; rfl

private def withLocals (x : Call m n) (s : Frame m n) (info : Option Value)
    (tail : List (Buf Value)) : Mem Value := ⟨(x.caller s info).store ++ tail, x.pos⟩

set_option maxRecDepth 15000 in
/-- Compose the generated loop with argument checking, quick return, the machine query
and allocation scopes. Scratch values at procedure entry are uninitialized. -/
theorem call_of_loop (op : RoundedOps) (f : FunctionBindings) (ext : Externals) (τ : Tape Value)
    (x : Call m n) (s out : Frame m n) (prev : Option Value)
    (hi : s.i = none) (hj : s.j = none) (hp : s.jp = none) (h0 : s.info = 0)
    (hs : f.machine "S" = some x.sf)
    (loopRun : eval (roundedInterp op f ext) τ
      ((Code.count "J" Source.active Source.body).lower dgetf2.toInterface dgetf2.depth)
      x.envScope (x.mem s) = some (x.mem out))
    (empty : min m n = 0 → x.caller s (some (.int 0)) = x.caller out (some (.int out.info))) :
    eval (roundedInterp op f ext) τ dgetf2.routine.body x.env (x.caller s prev) =
      some (x.caller out (some (.int out.info))) := by
  obtain ⟨t, sf, heq, hrun⟩ := valid_body op f ext τ x s out prev h0 hs loopRun empty
  rw [← heq]
  let info := some (Value.int t.info)
  let o : Buf Value := [some (.real 1)]
  let z : Buf Value := [some (.real 0)]
  let lI : Buf Value := [t.i.map fun v => Value.int v]
  let lJ : Buf Value := [t.j.map fun v => Value.int v]
  let lP : Buf Value := [t.jp.map fun v => Value.int (v.val + 1)]
  let stop : Buf Value := [some (.logical false)]
  have noReads (v : String) : dgetf2.inputs [.real v] = [] := by simp [Interface.inputs, Expr.refs]
  apply alloc_one (v := withLocals x t info [o])
  apply Control.seq_run (ν := withLocals x s prev [o])
  · apply eval_call_of (dims := []) (a := []) (b := [(6,0)]) rfl (by rw [noReads]; rfl) rfl
    · simp [Mem.Live, Store.push, Call.caller]
    · rfl
    · decode_expr
      rfl
  apply alloc_one (v := withLocals x t info [o,z])
  apply Control.seq_run (ν := withLocals x s prev [o,z])
  · apply eval_call_of (dims := []) (a := []) (b := [(7,0)]) rfl (by rw [noReads]; rfl) rfl
    · simp [Mem.Live, Store.push, withLocals, Call.caller]
    · rfl
    · decode_expr
      rfl
  apply alloc_one (v := withLocals x t info [o,z,[sf]])
  apply alloc_one (v := withLocals x t info [o,z,[sf],lI])
  apply alloc_one (v := withLocals x t info [o,z,[sf],lI,lJ])
  apply alloc_one (v := withLocals x t info [o,z,[sf],lI,lJ,lP])
  apply alloc_one (v := withLocals x t info [o,z,[sf],lI,lJ,lP,stop])
  let initial := x.scope s prev none true
  apply Control.seq_run (ν := initial)
  · apply eval_call_of (dims := []) (a := []) (b := [(12,0)]) rfl rfl rfl
    · simp [Mem.Live, Store.push, withLocals, Call.caller]
    · simp [initial, withLocals, Call.scope, Call.caller, Store.shape, Store.push, o, z]
    · unfold initial Call.scope
      rw [hi, hj, hp]
      rfl
  exact hrun

end NLAlib.Fortran.Lu.RoundedRun
