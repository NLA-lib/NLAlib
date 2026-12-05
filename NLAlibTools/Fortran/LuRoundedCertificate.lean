/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedCall
public import NLAlibTools.Fortran.LuRoundedBindings
public import NLAlibTools.Fortran.LuRoundedViews
public import NLAlibTools.Fortran.LuRoundedOutput

/-!
# Full rounded DGETF2 execution and componentwise backward error

The complete generated Ops routine accepts a physical column-major rectangle, computes
pivot indices and packed factors through the source branches, and returns the first zero
pivot in INFO if present. The bound applies to elementary arithmetic and BLAS backends
satisfying their stated contracts on the actually computed operands.

## Main results

* `dgetf2_backward_error` connects the entire routine to its componentwise residual.
* `realized_backward_error` instantiates all external contracts at each valid layout.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops LuRuntime

variable {m n : Nat}

/-- Starting from the six ordinary caller buffers, run every instruction of the generated
routine and return the physical packed output. Valid inputs include empty and singular
rectangles. The assumed first-maximum query, SFMIN lookup and three mutating external BLAS
operations concern their individual calls, with arbitrary otherwise-unconstrained behavior. -/
theorem dgetf2_execution (x : Call m n) (a : Rect m n) (ha : x.Holds a)
    (prev : Option Value) (op : RoundedOps) (f : FunctionBindings) (ext : Externals)
    (τ : Tape Value) (pick : Selector m n) (hp : ∀ b k, StagePivot b k (pick b k))
    (hq : PivotQuery x f pick) (hm : f.machine "S" = some x.sf) (hb : ExternalBlas ext x op) :
    let out := finished op x pick (x.initial a)
    eval (roundedInterp op f ext) τ dgetf2.routine.body x.env (x.original prev) =
      some (x.caller out (some (.int out.info))) := by
  let s := x.initial a
  intro out
  have hr := outer_loop (scalars_of_query x op f ext τ pick hp hq) (hb.runs f τ) hp s
  have empty (he : min m n = 0) : x.caller s (some (.int 0)) =
      x.caller out (some (.int out.info)) := by
    have hs : states op x pick s (min m n) = s := by rw [he]; rfl
    dsimp only [out, finished]
    change x.caller s _ = x.caller {states op x pick s (min m n) with j := _}
      (some (.int (states op x pick s (min m n)).info))
    rw [hs]
    rfl
  rw [← x.initial_caller a ha prev]
  exact call_of_loop op f ext τ x s out prev rfl rfl rfl rfl hm hr empty

/-- Componentwise backward error of the whole generated unblocked partial-pivoted LU routine.
The matrix is initialized at the caller's supplied physical offsets. The dimensions, strides
and loop counters fit the signed integer model. Only executed scalar and BLAS operands need
the specified standard-model accuracy. The returned facts give exact storage and INFO,
the chronological pivot log, the accumulated local error and the growth-based corollary. -/
theorem dgetf2_backward_error (x : Call m n) (a : Rect m n) (ha : x.Holds a)
    (prev : Option Value) (op : RoundedOps) (u : ℚ) (hu : 0 ≤ u) (f : FunctionBindings)
    (ext : Externals) (τ : Tape Value) (pick : Selector m n)
    (hp : ∀ b k, StagePivot b k (pick b k)) (hq : PivotQuery x f pick)
    (hm : f.machine "S" = some x.sf) (hb : ExternalBlas ext x op)
    (hr : InRange op u x pick (x.initial a)) :
    ∃ μ, eval (roundedInterp op f ext) τ dgetf2.routine.body x.env (x.original prev) = some μ ∧
      OutputFacts op u x pick (x.initial a) μ :=
  ⟨_, dgetf2_execution x a ha prev op f ext τ pick hp hq hm hb,
    output_facts op u hu x pick hp (x.initial a) rfl hr⟩

/-- One concrete combination of a first-maximum search and three in-place memory-result
handlers works for all caller matrices on the fixed layout. The scalar arithmetic can round.
Only the operand-specific numerical range, represented input, and nonnegative unit roundoff
are supplied for each call. -/
theorem realized_backward_error (x : Call m n) (op : RoundedOps) :
    ∃ pick : Selector m n, ∀ (a : Rect m n), x.Holds a → ∀ (prev : Option Value)
      (u : ℚ), 0 ≤ u → ∀ τ : Tape Value, InRange op u x pick (x.initial a) →
      ∃ μ, eval (roundedInterp op (exactLuFunctions x.sf) (x.viewCalls op)) τ
        dgetf2.routine.body x.env (x.original prev) = some μ ∧
          OutputFacts op u x pick (x.initial a) μ := by
  obtain ⟨pick,hp,hq⟩ := exists_pivotQuery x x.sf
  refine ⟨pick, fun a ha prev u hu τ hr => ?_⟩
  exact dgetf2_backward_error x a ha prev op u hu (exactLuFunctions x.sf) (x.viewCalls op)
    τ pick hp hq (by simp [exactLuFunctions, x.hsf]) (externalBlas_viewCalls x op) hr

end NLAlib.Fortran.Lu.RoundedRun
