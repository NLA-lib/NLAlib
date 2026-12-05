/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SwapCaller
public import NLAlibTools.Fortran.SwapCells
public import NLAlibTools.Fortran.SwapColumns
public import NLAlibTools.Fortran.SwapSetup
public import NLAlibTools.Fortran.SwapStrip

/-!
# Complete signed-stride execution of LAPACK DLASWP

The checked source tree traverses the caller's pivot array for each 32-column strip and once
more for a nonempty remainder. Its complete physical output is a single chronological row
permutation of the input, including both positive and negative pivot strides.

## Main results

* `dlaswp_image` applies the permutation to an arbitrary intermediate encoded in the caller view.
* `dlaswp_run` starts directly from physical caller buffers containing the initialized matrix.
-/

@[expose] public section
namespace NLAlib.Fortran.RowSwaps
open Ops Lu.Control

variable {m n : Nat}

/-- The successive source blocks below the source RETURN flag and local scopes. -/
private theorem source_eq : dlaswp.body = .seq setupCode
    (.seq n32Code (.seq Source.fullColumns (.seq Source.tailColumns .ret))) := rfl

private theorem stopped_seq {x : Call m n} {a b : Code} {s t : State m n}
    (h : Runs x a s t) (hr : t.reg 11 = some (.logical false)) : Runs x (.seq a b) s t := by
  intro ext τ extra
  apply seq_run (h ext τ extra)
  have ht : (interpretation abi ext).testAt .running [] [abi.flag] (x.scope extra) (x.mem t) =
      some false := by
    change (t.reg 11).bind (fun v => match v with | .logical q => some q | _ => none) = _
    rw [hr]; rfl
  rw [guard_run _ _ false ht]
  rfl

/-- A zero increment returns its input image and needs no pivot hypotheses. -/
theorem dlaswp_zero_image (x : Call m n) (a : Lu.Rect m n) (hs : x.stride = 0)
    (ext : Externals) (τ : Tape Value) :
    eval (interpretation abi ext) τ dlaswp.routine.body x.env (x.caller (x.image a)) =
      some (x.caller (x.image a)) := by
  apply call_of_body x a ((start a).put 11 (.logical false)) _ ext τ
  rw [source_eq]
  exact stopped_seq (setup_zero x a hs) (by simp [State.put])

/-- Running the parsed procedure on any matrix encoded in this physical view permutes rows
in call order and preserves all other cells. The signed pivot vector is read at its actual
strided subscripts. A zero increment executes the immediate return. -/
theorem dlaswp_image (x : Call m n) (p : Fin x.len → Fin m) (hp : x.Pivots p)
    (a : Lu.Rect m n) (ext : Externals) (τ : Tape Value) :
    eval (interpretation abi ext) τ dlaswp.routine.body x.env (x.caller (x.image a)) =
      some (x.caller (x.image fun i j => a (order (x.pairs p) i) j)) := by
  by_cases hz : x.stride = 0
  · simpa only [Call.pairs, hz, ↓reduceIte, order, List.foldl_nil, Equiv.Perm.one_apply]
      using dlaswp_zero_image x a hz ext τ
  obtain ⟨s, prep, ready, hs⟩ := setup_nonzero_only x a hz
  let middle := s.put 9 (.int (offset n))
  have mid : Ready x middle := ⟨ready.first,ready.last,ready.dir,ready.ix0,ready.live⟩
  have hv : middle.reg 9 = some (.int (offset n)) := by simp [middle, State.put]
  have strip : StripEffect x p := strip_of_cells x (cell_loop x) p hp hz
  obtain ⟨v,full,rv,vn,vm⟩ := full_columns x p strip middle mid hv
  obtain ⟨u,tail,lu,um⟩ := tail_columns x p strip v rv (vn.trans hv)
  have total : Runs x dlaswp.body (start a) (u.put 11 (.logical false)) := by
    rw [source_eq]
    exact seq_runs prep ready.live (seq_runs (n32_runs x s) mid.live
      (seq_runs full rv.live (seq_runs tail lu (ret_runs x u))))
  have hm : u.a = fun i j => a (order (x.pairs p) i) j := by
    rw [um,vm,columns_append _ _ _ _ _ (Nat.zero_le _) (Nat.div_mul_le_self n 32),columns_full]
    exact congrArg (fun b : Lu.Rect m n => fun i j => b (order (x.pairs p) i) j) hs
  simpa only [State.put, hm] using call_of_body x a _ total ext τ

/-- Starting from the caller's original array buffers, the whole generated DLASWP updates
only the active matrix rows, leaving padding, pivot words and every integer argument intact. -/
theorem dlaswp_run (x : Call m n) (p : Fin x.len → Fin m) (hp : x.Pivots p)
    (a : Lu.Rect m n) (ha : x.Holds a) (ext : Externals) (τ : Tape Value) :
    eval (interpretation abi ext) τ dlaswp.routine.body x.env (x.caller x.aStore) =
      some (x.caller (x.image fun i j => a (order (x.pairs p) i) j)) := by
  simpa only [x.image_of_holds a ha] using dlaswp_image x p hp a ext τ

end NLAlib.Fortran.RowSwaps
