/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SwapProgram

/-!
# DLASWP local allocation and return to its seven caller buffers

## Main results

* `call_of_body` transfers an execution of the source statements under their twelve
  scratch slots to an execution of the original wrapped routine.
-/

@[expose] public section

namespace NLAlib.Fortran.RowSwaps
open Ops
variable {m n : Nat}

private theorem alloc_one {I : Interp Op Test Value} {τ : Tape Value} {ρ : Env}
    {μ v : Mem Value} {ft : StorageFormat} {body : Tree}
    (h : eval I τ body (ρ.pushBuf μ.store.length) ⟨μ.store.push 1, μ.pos⟩ = some v) :
    eval I τ (.allocAs ft (.const 1) body) ρ μ = some ⟨v.store.pop, v.pos⟩ := by
  change (eval I τ body _ _).map _ = _
  rw [h]; rfl

private def prefixMem (x : Call m n) (s : State m n) (k : Nat) : Mem Value :=
  ⟨(x.caller (x.image s.a)).store ++ (List.ofFn fun r : Fin 12 => [s.reg r]).take k,x.pos⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1400000 in
-- Resolve the twelve physical allocations and the return flag against the native frame.
theorem call_of_body (x : Call m n) (a : Lu.Rect m n) (s : State m n)
    (h : Runs x dlaswp.body (start a) s) (ext : Externals) (τ : Tape Value) :
    eval (interpretation abi ext) τ dlaswp.routine.body x.env (x.caller (x.image a)) =
      some (x.caller (x.image s.a)) := by
  apply alloc_one (v := prefixMem x s 1)
  apply alloc_one (v := prefixMem x s 2)
  apply alloc_one (v := prefixMem x s 3)
  apply alloc_one (v := prefixMem x s 4)
  apply alloc_one (v := prefixMem x s 5)
  apply alloc_one (v := prefixMem x s 6)
  apply alloc_one (v := prefixMem x s 7)
  apply alloc_one (v := prefixMem x s 8)
  apply alloc_one (v := prefixMem x s 9)
  apply alloc_one (v := prefixMem x s 10)
  apply alloc_one (v := prefixMem x s 11)
  apply alloc_one (v := x.mem s)
  apply Lu.Control.seq_run (ν := x.mem (start a))
  · apply eval_call_of (dims := []) (a := []) (b := [(18,0)]) rfl rfl (by rfl)
    · simp [Mem.Live, Store.push, Call.caller]
    · rfl
    · rfl
  exact h ext τ []

end NLAlib.Fortran.RowSwaps
