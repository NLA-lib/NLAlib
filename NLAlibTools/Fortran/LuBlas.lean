/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuPhysical
public import NLAlibTools.Fortran.LuStorage

/-!
# Physical BLAS boundary for the first DGETF2 iteration

A native Fortran external receives the ordered actual expressions and their
resolved base bindings. The three contracts below specify the matrix action at
that call boundary, before installing any interpretation or running a tree.

## Main results

* `FirstBlas.exchange_runs`, `scale_runs` and `update_runs` bind these
  contracts to the corresponding native calls.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

open Ops LuRuntime

variable {m n : Nat}

/-- Extract the source argument list for an external operation. -/
def Source.actuals : Code → List Expr
  | .invoke _ args => args
  | _ => []

/-- Exact BLAS assumptions for the three actual first-iteration views. Output is specified
over the whole physical memory, so the contracts include the frame and permit the disjoint
subviews of A to share a backing buffer. These obligations are solely about the external
function `ext` on its explicit arguments. -/
structure FirstBlas (ext : Externals) (x : Input m n) : Prop where
  /-- DSWAP across N columns, starting at offA and offA+p, both with increment LDA.
The selected p is zero-based in the specification and one-based in JP's physical cell. -/
  exchange (s : State m n) (p : Fin (m + 1)) (hp : s.jp = some p) (hne : p ≠ 0) :
    ext "DSWAP" (Source.actuals Source.exchange)
      [(1,0), (2,x.offA), (3,0), (10,0), (11,0)] [(2,x.offA)] (x.active s) =
      some (x.active {s with a := swap s.a p})
  /-- DSCAL over the m entries starting at offA+1 with increment one.
The scalar actual is the evaluated reciprocal of A(1,1). -/
  scale (s : State m n) (hb : 0 < m) (hs : x.sfmin ≤ |s.a 0 0|) :
    ext "DSCAL" (Source.actuals Source.scale)
      [(0,0), (10,0), (6,0), (2,x.offA), (3,0)] [(2,x.offA)] (x.active s) =
      some (x.active {s with a := scal s.a (1 / s.a 0 0)})
  /-- DGER subtracts a rank-one product over m by n trailing entries, starting at
offA+LDA+1. The column and row vectors have increments one and LDA. -/
  update (s : State m n) (ht : 0 < m ∧ 0 < n) :
    ext "DGER" (Source.actuals Source.update)
      [(0,0), (10,0), (1,0), (6,0), (2,x.offA), (3,0)] [(2,x.offA)] (x.active s) =
      some (x.active {s with a := ger s.a (-1)})

private theorem invoke_of {ext : Externals} {x : Input m n} {s t : State m n}
    (f : FunctionBindings) (τ : Tape Value) (name : String) (args : List Expr)
    (ins outs : List Address)
    (hin : Operand.evalList x.env (dgetf2.inputs args) = some ins)
    (hout : Operand.evalList x.env ((externalOutputs name args).map dgetf2.operand) = some outs)
    (hl : (x.active s).Live (ins ++ outs))
    (hc : ext name args ins outs (x.active s) = some (x.active t)) :
    Runs (interpretation dgetf2.toInterface ext (withFunctions dgetf2.toInterface f)) τ x
      (.invoke name args) s t := by
  unfold Runs
  rw [Code.lower, eval]
  simp only [IExp.evalList, Option.bind_some, hin, hout]
  exact Interp.callS_eq_some_iff.mpr ⟨hl, hc, (x.active_shape t).trans (x.active_shape s).symm⟩

/-- Bind the external row-swap law to the native DSWAP node and its actual addresses. -/
theorem FirstBlas.exchange_runs {ext : Externals} {x : Input m n} (h : FirstBlas ext x)
    (f : FunctionBindings) (τ : Tape Value) (s : State m n) (p : Fin (m + 1))
    (hp : s.jp = some p) (hne : p ≠ 0) :
    Runs (interpretation dgetf2.toInterface ext (withFunctions dgetf2.toInterface f)) τ x
      Source.exchange s {s with a := swap s.a p} := by
  apply invoke_of f τ (ins := _) (outs := _) (hc := h.exchange s p hp hne)
  · conv => lhs; arg 2; cbv
    rfl
  · rfl
  · simp [Mem.Live, Input.active, Layout.image, Input.layout]

/-- Bind the external reciprocal scaling law to the native DSCAL node. -/
theorem FirstBlas.scale_runs {ext : Externals} {x : Input m n} (h : FirstBlas ext x)
    (f : FunctionBindings) (τ : Tape Value) (s : State m n) (hb : 0 < m)
    (hs : x.sfmin ≤ |s.a 0 0|) :
    Runs (interpretation dgetf2.toInterface ext (withFunctions dgetf2.toInterface f)) τ x
      Source.scale s {s with a := scal s.a (1 / s.a 0 0)} := by
  apply invoke_of f τ (ins := _) (outs := _) (hc := h.scale s hb hs)
  · conv => lhs; arg 2; cbv
    rfl
  · rfl
  · simp [Mem.Live, Input.active, Layout.image, Input.layout]

/-- Bind the external rank-one law to the native DGER node. -/
theorem FirstBlas.update_runs {ext : Externals} {x : Input m n} (h : FirstBlas ext x)
    (f : FunctionBindings) (τ : Tape Value) (s : State m n) (ht : 0 < m ∧ 0 < n) :
    Runs (interpretation dgetf2.toInterface ext (withFunctions dgetf2.toInterface f)) τ x
      Source.update s {s with a := ger s.a (-1)} := by
  apply invoke_of f τ (ins := _) (outs := _) (hc := h.update s ht)
  · conv => lhs; arg 2; cbv
    rfl
  · rfl
  · simp [Mem.Live, Input.active, Layout.image, Input.layout]

end NLAlib.Fortran.Lu
