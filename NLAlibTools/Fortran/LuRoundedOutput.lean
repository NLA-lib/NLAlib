/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedCaller
public import NLAlibTools.Fortran.LuRoundedGrowth

/-!
# Componentwise guarantees for the physical LU output

The bound uses the chronological pivot choices actually encoded in IPIV and the L and U
factors interpreted from the physical caller buffer. The computed trace determines both
the calls on which range is required and the optional growth bound.

## Main results

* `output_facts` recovers the complete caller memory, pivot and status convention, and
  the componentwise residual and growth bounds from the constructed state sequence.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops

variable {m n : Nat}

/-- Range and rounding contracts on the operands of each executed multiplication/division
and trailing update, after the row exchange. The trace is computed from the caller matrix,
the primitive arithmetic and the pivot selector. -/
def InRange (op : RoundedOps) (u : ℚ) (x : Call m n) (pick : Selector m n) (s : Frame m n) :
    Prop := ∀ k : Fin (min m n), StageRange op u x.sf
      (swapRows (states op x pick s k.val).a k (selected op x pick s k)) k

/-- Physical output of a complete rounded LU call. The caller supplies its own buffers;
the frame equality retains padding, surrounding data and the tape cursor. Both bounds
are in the selected permutation order of the original input. -/
structure OutputFacts (op : RoundedOps) (u : ℚ) (x : Call m n) (pick : Selector m n)
    (s : Frame m n) (μ : Mem Value) : Prop where
  /-- Equality of all caller storage with the packed matrix and recorded status. -/
  memory : let out := finished op x pick s
    μ = x.caller out (some (.int out.info))
  /-- Reading the matrix buffer at a LAPACK address gives the corresponding packed word. -/
  matrix (i : Fin m) (j : Fin n) : μ.store.get 2 (x.offA + (j.val*x.lda+i.val)) =
    some (.real ((finished op x pick s).a i j))
  /-- Reading the pivot log gives the one-based absolute pivot actually used. -/
  pivot (k : Fin (min m n)) : μ.store.get 4 (x.offP+k.val) =
    some (.int ((selected op x pick s k).val + 1))
  /-- The status word is initialized on return. -/
  info : μ.store.get 5 0 = some (.int (finished op x pick s).info)
  /-- The selected rows satisfy the first-maximum tie convention. -/
  maximum (k : Fin (min m n)) : StagePivot (states op x pick s k.val).a k
    (selected op x pick s k)
  /-- INFO is zero on success and identifies the first zero computed pivot otherwise. -/
  status : Status (pivotWord op x pick s) (min m n) (finished op x pick s).info
  /-- The residual of the factors is bounded by accumulated local errors in the final row order. -/
  residual (i : Fin m) (j : Fin n) :
    let out := (finished op x pick s).a
    let piv := selected op x pick s
    |s.a (pivotOrder piv (min m n) i) j - (packedLower out * packedUpper out) i j| ≤
      errorSum op u x.sf (fun t => (states op x pick s t).a) piv (min m n) i j
  /-- A uniform growth bound on active entries gives a simpler residual bound for each entry. -/
  growth (G : ℚ) (hG : 0 ≤ G)
      (hg : ∀ k : Fin (min m n), ∀ i j, k.val ≤ i.val → k.val ≤ j.val →
        |(states op x pick s k.val).a i j| ≤ G) (i : Fin m) (j : Fin n) :
    let out := (finished op x pick s).a
    let piv := selected op x pick s
    |s.a (pivotOrder piv (min m n) i) j - (packedLower out * packedUpper out) i j| ≤
      (min m n : Nat) * growthCoefficient u * G

/-- Decode and bound the constructed return state when the caller starts with INFO zero
and the per-operation standard model holds on its executed inputs. -/
theorem output_facts (op : RoundedOps) (u : ℚ) (hu : 0 ≤ u) (x : Call m n)
    (pick : Selector m n) (hp : ∀ a k, StagePivot a k (pick a k)) (s : Frame m n)
    (hs : s.info = 0) (hr : InRange op u x pick s) :
    let out := finished op x pick s
    OutputFacts op u x pick s (x.caller out (some (.int out.info))) := by
  intro out
  let tr := trace op x pick s
  have ps (k : Fin (min m n)) : StagePivot (tr.snap k.val) k (selected op x pick s k) :=
    hp _ _
  exact ⟨rfl, x.output_entry out, x.output_pivot op pick s, rfl, ps,
    states_status op x pick s hs _ le_rfl, tr.abs_factor_residual_le hu ps hr,
    fun _ hG hg => tr.abs_factor_residual_le_growth hu hG ps hr hg⟩

end NLAlib.Fortran.Lu.RoundedRun
