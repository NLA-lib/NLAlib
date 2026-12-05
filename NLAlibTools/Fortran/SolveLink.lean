/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Dlaswp
public import NLAlibTools.Fortran.SolveCall

/-!
# Calling the generated DLASWP from DGETRS

The caller resolves five actual addresses and passes two literal integers. The helper frame
shares the values of both physical array buffers, including their base offsets. On return its
array output is written back to the parent's actual argument.

## Main results

* `linked` interprets the LAPACK helper by executing its generated procedure body.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

open Ops

/-- Storage for one invocation of the imported, dependency-free helper. -/
def swapMemory (cols ld order inc : Value) (a ip : Buf Value) (pos : Nat) : Mem Value :=
  ⟨[[some cols],a,[some ld],[some (.int 1)],[some order],ip,[some inc]],pos⟩

/-- Capacities and base offsets of the two subroutine array actuals. -/
def swapEnv (a ip : Buf Value) (ao po : Nat) : Env :=
  Env.frame [a.length - ao, ip.length - po] [(0,0),(1,ao),(2,0),(3,0),(4,0),(5,po),(6,0)]

/-- Execute the imported DLASWP body with its own dummy slots and local scratch scope. -/
def invokeSwap (tape : Tape Value) (cols ld order inc : Value) (a ip : Buf Value)
    (ao po pos : Nat) : Option (Mem Value) :=
  eval (interpretation dlaswp.toInterface (fun _ _ _ _ _ => none)) tape dlaswp.routine.body
    (swapEnv a ip ao po) (swapMemory cols ld order inc a ip pos)

/-- Physical entry point used by the helper argument binder. -/
abbrev SwapRunner := Value → Value → Value → Value → Buf Value → Buf Value →
  Nat → Nat → Nat → Option (Mem Value)

/-- Recognize the two source sites and bind the passed actuals at their physical addresses.
Other operation names go to the external BLAS and error-handler implementation. -/
def dispatch (run : SwapRunner) (external : Externals) : Externals := fun name args ins outs μ => do
  if name != "DLASWP" then return ← external name args ins outs μ
  let [.var "NRHS", .var "B", .var "LDB", .int 1, .var "N", .var "IPIV", .int inc] :=
    args | none
  guard (inc = 1 ∨ inc = -1)
  let [nr, a, ld, n, ip] := ins | none
  guard (outs == [a])
  let cols ← μ.store.get nr.1 nr.2
  let stride ← μ.store.get ld.1 ld.2
  let order ← μ.store.get n.1 n.2
  let aStore ← μ.store[a.1]?
  let ipStore ← μ.store[ip.1]?
  let out ← run cols stride order (.int inc) aStore ipStore a.2 ip.2 μ.pos
  let outA ← out.store[1]?
  return ⟨μ.store.set a.1 outA, out.pos⟩

/-- The LAPACK helper is linked to its native generated body. -/
def linked (tape : Tape Value) (external : Externals) : Externals :=
  dispatch (invokeSwap tape) external

variable {n r : Nat}

/-- Collect only external DTRSM memory effects. DLASWP is evaluated by the linker. -/
def TriCalls (x : Call n r) (external : Externals) (tri : TriKind → Rect n r → Rect n r) : Prop :=
  ∀ k b, external "DTRSM" k.actuals x.triInputs [(6,x.offB)] (x.ready b) =
    some (x.ready (tri k b))

private theorem dispatch_calls (x : Call n r) (run : SwapRunner) (external : Externals)
    (tri : TriKind → Rect n r → Rect n r) (sw : Bool → Rect n r → Rect n r)
    (ht : TriCalls x external tri)
    (hs : n ≠ 0 → r ≠ 0 → ∀ fw b, run (.int r) (.int x.ldb) (.int n)
      (.int (if fw then 1 else -1))
      (x.rhs b) x.pStore x.offB x.offP x.pos =
      some (swapMemory (.int r) (.int x.ldb) (.int n) (.int (if fw then 1 else -1))
        (x.rhs (sw fw b)) x.pStore x.pos)) : Calls x (dispatch run external) tri sw := by
  constructor
  · intro k b
    exact ht k b
  · intro hn hr fw b
    specialize hs hn hr
    let go (v : Bool) := run (.int r) (.int x.ldb) (.int n)
      (.int (if v then 1 else -1)) (x.rhs b) x.pStore x.offB x.offP x.pos
    unfold dispatch
    cases fw <;> simp only [swapArgs, Bool.false_eq_true, ↓reduceIte,
      show ("DLASWP" != "DLASWP") = false by decide, Call.swapInputs, beq_self_eq_true]
    · change (go false).bind _ = _
      rw [show go false = _ from hs false b]
      rfl
    · change (go true).bind _ = _
      rw [show go true = _ from hs true b]
      rfl

/-- Transfer a run of the generated helper to the physical DLASWP source call. -/
theorem linked_calls (x : Call n r) (t : Tape Value) (external : Externals)
    (tri : TriKind → Rect n r → Rect n r) (sw : Bool → Rect n r → Rect n r)
    (ht : TriCalls x external tri)
    (hs : n ≠ 0 → r ≠ 0 → ∀ fw b, invokeSwap t (.int r) (.int x.ldb) (.int n)
      (.int (if fw then 1 else -1)) (x.rhs b) x.pStore x.offB x.offP x.pos =
      some (swapMemory (.int r) (.int x.ldb) (.int n) (.int (if fw then 1 else -1))
        (x.rhs (sw fw b)) x.pStore x.pos)) : Calls x (linked t external) tri sw :=
  dispatch_calls x _ external tri sw ht hs

end NLAlib.Fortran.Lu.Solve
