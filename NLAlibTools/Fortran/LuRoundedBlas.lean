/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedPrimitives
public import NLAlibTools.Fortran.LuRoundedPhysical
public import NLAlibTools.Fortran.LuBlas

/-!
# BLAS bindings for the rounded DGETF2 loop

The three independent contracts specify the memory result of one physical external
CALL with its actual expressions and ordered operands, including the output frame.
One exchange moves entire rows, one scale applies the common rounded reciprocal, and
one rank-one update acts on the selected trailing rectangle. All views share the
original leading dimension and base offset.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops LuRuntime

variable {m n : Nat}

/-- Memory-result contracts at the external ABI, with an arbitrary admissible rectangular
call and rounded scalar kernels. Each contract covers all pivot stages and incoming data. -/
structure ExternalBlas (ext : Externals) (x : Call m n) (op : RoundedOps) : Prop where
  /-- Full row swap with both increments equal to the caller's LDA. -/
  exchange (k : Fin (min m n)) (s : Frame m n) (p : Fin m)
    (hj : s.j = some (k.val + 1)) (hp : s.jp = some p) (hne : p ≠ stageRow k) :
    ext "DSWAP" (Source.actuals Source.exchange)
      [(1,0), (2,x.offA), (3,0), (10,0), (11,0)] [(2,x.offA)] (x.mem s) =
      some (x.mem {s with a := swapRows s.a k p})
  /-- Unit-stride column scaling, using the rounded result of the shared scalar division. -/
  scale (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1))
    (hb : k.val + 1 < m) (hs : x.sf ≤ |s.a (stageRow k) (stageCol k)|) :
    ext "DSCAL" (Source.actuals Source.scale)
      [(0,0), (10,0), (6,0), (2,x.offA), (3,0)] [(2,x.offA)] (x.mem s) =
      some (x.mem {s with a := roundedColumn op x.sf s.a k})
  /-- The output is the entire memory with the specified trailing rectangle updated. -/
  update (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1))
    (ht : k.val + 1 < min m n) :
    ext "DGER" (Source.actuals Source.update)
      [(0,0), (10,0), (1,0), (6,0), (2,x.offA), (3,0)] [(2,x.offA)] (x.mem s) =
      some (x.mem {s with a := roundedGer op s.a k})

private theorem invoke_of {ext : Externals} {x : Call m n} {s t : Frame m n}
    (o : RoundedOps) (f : FunctionBindings) (τ : Tape Value) (k : Fin (min m n))
    (name : String) (args : List Expr) (ins outs : List Address)
    (hi : Operand.evalList (x.outer k.val) (dgetf2.inputs args) = some ins)
    (ho : Operand.evalList (x.outer k.val) ((externalOutputs name args).map dgetf2.operand) =
      some outs)
    (hl : (x.mem s).Live (ins ++ outs))
    (hc : ext name args ins outs (x.mem s) = some (x.mem t)) :
    Runs (roundedInterp o f ext) τ x k (.invoke name args) s t := by
  unfold Runs
  rw [Code.lower, eval]
  simp only [IExp.evalList, Option.bind_some, hi, ho]
  refine Interp.callS_eq_some_iff.mpr ⟨hl, hc, ?_⟩
  simp [Call.mem, Call.scope, Call.caller, Call.matrix, Call.pivots, Store.shape]

/-- Applying the three physical contracts to the generated external calls resolves their
actual ordered operands at every outer-loop index. -/
theorem ExternalBlas.runs {x : Call m n} {o : RoundedOps} {ext : Externals}
    (h : ExternalBlas ext x o) (f : FunctionBindings) (τ : Tape Value) :
    Blas (roundedInterp o f ext) τ x o := by
  constructor
  · intro k s p hj hp hn
    apply invoke_of o f τ k (ins := _) (outs := _) (hc := h.exchange k s p hj hp hn)
    · conv => lhs; arg 2; cbv
      rfl
    · rfl
    · simp [Mem.Live, Call.mem, Call.scope, Call.caller]
  · intro k s hj hb hs
    apply invoke_of o f τ k (ins := _) (outs := _) (hc := h.scale k s hj hb hs)
    · conv => lhs; arg 2; cbv
      rfl
    · rfl
    · simp [Mem.Live, Call.mem, Call.scope, Call.caller]
  · intro k s hj ht
    apply invoke_of o f τ k (ins := _) (outs := _) (hc := h.update k s hj ht)
    · conv => lhs; arg 2; cbv
      rfl
    · rfl
    · simp [Mem.Live, Call.mem, Call.scope, Call.caller]

end NLAlib.Fortran.Lu.RoundedRun
