/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRealization
public import NLAlibTools.Fortran.LuDivision
public import NLAlibTools.Fortran.LuIteration
public import NLAlibTools.Fortran.LuPivot
public import NLAlibTools.Fortran.LuSave

/-!
# First LU iteration under the external BLAS contracts

The entry frame contains the positive safe minimum obtained before the DO loop.
The physical scalar, subscript, pivot-log and loop bindings are interpreted
directly. The magnitude search must return the earliest maximum, and the
three mutating external BLAS subroutines have exact action contracts.

## Main results

* `first_iteration_of_blas` computes the packed rectangular step under those contracts.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

open Ops LuRuntime

variable {m n : Nat}

/-- External IDAMAX law on the positive, unit-stride first-column view. Any binding
returning the earliest absolute maximum may supply the query. -/
def FirstIamax (f : FunctionBindings) (x : Input m n) : Prop :=
  ∀ s : State m n, ∃ p : Fin (m + 1), FirstMaximum s.a p ∧
    f.iamax (m + 1 : Nat) (2, x.offA) 1 (x.active s) = some (p.val + 1 : Nat)

/-- The executable rational search realizes the full first-maximum and tie law. -/
theorem firstIamax_exact (x : Input m n) : FirstIamax (exactLuFunctions x.sfmin) x :=
  x.active_first_maximum

/-- Realize the generated scalar, index and array operations on caller storage with
independent contracts for the magnitude search and the three mutating BLAS calls. -/
theorem FirstBlas.exactPrimitives {ext : Externals} {x : Input m n} (h : FirstBlas ext x)
    {f : FunctionBindings} (query : FirstIamax f x) (τ : Tape Value) :
    ExactPrimitives (scalarInterp f ext) τ x := by
  exact
    { enter := fun s => active_enter x s f ext τ
      live := fun s => active_running x s f ext
      select := fun s => by
        obtain ⟨p, hp, hi⟩ := query s
        exact ⟨p, hp, x.select_of_iamax s f ext τ p hi⟩
      save := fun s p hp => active_save x s f ext τ p hp
      nonzero := fun s p hp => active_nonzero x s f ext p hp
      moved := fun s p hp => active_moved x s f ext p hp
      exchange := fun s p hp hn => h.exchange_runs f τ s p hp hn
      below := fun s => active_below x s f ext
      safe := fun s => active_safe x s f ext
      scale := fun s hb hs => h.scale_runs f τ s hb hs
      unreported := fun s => active_unreported x s f ext
      report := fun s => active_report x s f ext τ
      trailing := fun s => active_trailing x s f ext
      update := fun s ht => h.update_runs f τ s ht
      count := active_count x f ext
      innerLive := fun s t _ => active_inner_running x s f ext t
      index := fun s t ht => active_index x s f ext τ t ht
      divide := fun s t ht hi hn => active_divide_assignment x s f ext τ t ht hi hn }

/-- Execute the first generated DGETF2 round on a physically valid input with INFO=0.
With an exact binding for each mutating BLAS routine the only modified caller words are
the packed active matrix, the first pivot-log entry and INFO. Ties select the first row,
a zero pivot records INFO=1, and a nonzero pivot gives the entrywise Schur formula.
The dimensions may be rectangular and the matrix may have padding and a nonzero offset. -/
theorem first_iteration_of_blas {ext : Externals} {f : FunctionBindings} (x : Input m n)
    (query : FirstIamax f x) (h : FirstBlas ext x) (τ : Tape Value) (s : State m n)
    (hinfo : s.info = 0) :
    ∃ (p : Fin (m + 1)) (idx : Option Nat), FirstMaximum s.a p ∧
      eval (scalarInterp f ext) τ roundTree x.env
        (x.layout.image s) = some (x.active
          {s with a := if s.a p 0 = 0 then s.a else packed (swap s.a p),
                  ipiv := some (p.val + 1), jp := some p, i := idx,
                  info := if s.a p 0 = 0 then 1 else 0}) :=
  first_iteration (h.exactPrimitives query τ) s hinfo

end NLAlib.Fortran.Lu
