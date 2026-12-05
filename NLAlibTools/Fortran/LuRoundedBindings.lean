/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedDivision
public import NLAlibTools.Fortran.LuRoundedSelection

/-!
# Scalar and index bindings for the generated rounded DGETF2

Every scalar, index and array instruction in the native outer loop runs in the installed
interpreter. At this layer only the external first-maximum query has an implementation law.

## Main results

* `scalars_of_query` binds all scalar instructions at arbitrary stages.
* `exists_pivotQuery` discharges the query for the positive-stride reference implementation.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops LuRuntime

variable {m n : Nat} (x : Call m n)

/-- The generated outer-loop scalar instructions run with the installed rounded division
operation. The pivot query receives its actual count, base and unit stride. -/
theorem scalars_of_query (op : RoundedOps) (f : FunctionBindings) (ext : Externals)
    (τ : Tape Value) (pick : Selector m n) (sel : ∀ a k, StagePivot a k (pick a k))
    (law : PivotQuery x f pick) : Scalars (roundedInterp op f ext) τ x op pick where
  outerIndex := outer_index x op f ext τ
  outerLive _ s := flag_at x op f ext _ s rfl
  innerLive _ _ s := flag_at x op f ext _ s rfl
  outerCount := outer_count x op f ext
  innerCount := inner_count x op f ext
  innerIndex := inner_index x op f ext τ
  select := select_runs x op f ext τ pick sel law
  save := save_runs x op f ext τ
  nonzero := nonzero_reads x op f ext
  moved := moved_reads x op f ext
  below := below_reads x op f ext
  safe := safe_reads x op f ext
  unreported := unreported_reads x op f ext
  report := report_runs x op f ext τ
  trailing := trailing_reads x op f ext
  divide := divide_runs x op f ext τ

/-- For every valid rectangular layout, one selector works for every active matrix and
for every frame. The physical reference IDAMAX reads the actual active column each time. -/
theorem exists_pivotQuery (v : ℚ) :
    ∃ pick : Selector m n, (∀ a k, StagePivot a k (pick a k)) ∧
      PivotQuery x (exactLuFunctions v) pick := by
  classical
  let seed (a : Rect m n) : Frame m n := { a := a, piv := fun _ => none }
  have h (a : Rect m n) (k : Fin (min m n)) : ∃ p, StagePivot a k p := by
    obtain ⟨p, hp, _⟩ := exact_pivot_query x k (seed a)
    exact ⟨p, hp⟩
  let pick : Selector m n := fun a k => (h a k).choose
  have hs (a : Rect m n) (k : Fin (min m n)) : StagePivot a k (pick a k) :=
    (h a k).choose_spec
  refine ⟨pick, hs, ?_⟩
  intro s k
  obtain ⟨p, hp, hq⟩ := exact_pivot_query x k s
  rw [← stagePivot_unique hp (hs s.a k)]
  exact hq

end NLAlib.Fortran.Lu.RoundedRun
