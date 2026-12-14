/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Estimation.Trace.HutchPlusPlus.Routine
public import NLAlib.Estimation.Trace.HutchPlusPlus.Resources
public import NLAlib.Ops.Profiles.BatchedOracle

/-!
# Hutch++ in two forward passes

The first response determines the basis. The basis and projected probes are
ready together for the second pass. The common driver's data operand has
length zero and is never passed to a kernel.

## Main results

* `NLAlib.HutchPlusPlus.Oracle.estimate_meets` and
  `NLAlib.HutchPlusPlus.Oracle.estimate_oracleCost` certify the result and query budget.
-/

@[expose] public section

namespace NLAlib.HutchPlusPlus.Oracle

open Ops

/-- Local linear algebra, sample draws, dimension conversion and a hidden matrix. -/
abbrev Operation := (RCLikeBlas.Operation ⊕ (SampleOp ⊕ IndexOp)) ⊕ BatchedOperatorOp

instance : Has ScalarOp Operation :=
  Has.sumLeft _ _ _ (Has.sumLeft _ RCLikeBlas.Operation _ inferInstance)
instance : Has Blas1Op Operation :=
  Has.sumLeft _ _ _ (Has.sumLeft _ RCLikeBlas.Operation _ inferInstance)
instance : Has SampleOp Operation :=
  Has.sumLeft _ _ _ (Has.sumRight _ RCLikeBlas.Operation _ inferInstance)
instance : Has IndexOp Operation :=
  Has.sumLeft _ _ _ (Has.sumRight _ RCLikeBlas.Operation _ inferInstance)

/-- Only the block of columns is submitted. -/
def batch : Stmt Operation CmpTst := ops% [n, k] (data, X) → (Y) {
  call (Has.inj BatchedOperatorOp.forward) [k] (X) → (Y)
}

/-- Two forward batches, including when the sketch is rank deficient. -/
def estimate (stream : ℕ) : Routine Operation CmpTst :=
  estimateRoutineWith batch stream (fun _ _ => 0)

variable {I : Interp Operation CmpTst ℝ} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/-- Only the square case at the oracle dimension is admitted by the specification. -/
noncomputable def hidden (r c : ℕ) (_ : List ℝ) : Matrix (Fin r) (Fin c) ℝ :=
  if h : r = n then if g : c = n then h.symm ▸ g.symm ▸ A else 0 else 0

@[simp] theorem hidden_self (xs : List ℝ) : hidden A n n xs = A := by
  simp [hidden]

private theorem applies [h : IsBatchedOracle I A] :
    Applies I (fun _ _ => 0) (hidden A) n batch := by
  intro m τ k data x y xs X hl _ hx _ _ hy
  have live : m.Live [x, y] := fun z hz => hl z (List.mem_cons_of_mem _ hz)
  unfold batch
  refine (writes_call_fn1 (h.exact_call .forward) (d := [k]) (a := [x]) (z := y)
    (l := k * n) (xs := [(EntryCodec.scalar ℝ).packFinMatrix X])
    rfl rfl rfl rfl ?_ trivial live ?_ (BatchedOperatorOp.kernel_forward A X) ?_ hy).mono
      le_rfl ?_
  · simp [BatchedOperatorOp.kernel, Nat.mul_comm]
  · simp [BatchedOperatorOp.kernel, Mem.readBlocks, Nat.mul_comm n k, hx]
  · simp [EntryCodec.scalar]
  intro t _ hp
  exact ⟨hp.1, by rw [hidden_self]; exact hp.2⟩

/-- The returned scalar is the mathematical estimator on the actual tape windows. -/
theorem estimate_meets [IsBatchedOracle I A]
    (hS : IsScalar (RCLikeBlas.machine : Machine ℝ) I)
    (hB : RCLikeBlas.IsExact I) (hC : IsCmp RCLike.re I) (hSample : IsSample I)
    (hLit : IsDimensionCast (RCLikeBlas.machine : Machine ℝ) I) (stream : ℕ) :
    (estimate stream).Meets I (specWith (· = n) stream (hidden A)) :=
  estimateRoutineWith_meets (product := batch) (allowed := (· = n)) hS hB hC
    (fun _ he => he.symm ▸ applies A) hSample hLit stream

private theorem noScalar (o : ScalarOp) (d : List ℕ) :
    Count.oracleCost (Count.one (Has.inj o : Operation) d (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

private theorem noVector (o : Blas1Op) (d : List ℕ) :
    Count.oracleCost (Count.one (Has.inj o : Operation) d (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

private theorem noDraw (o : SampleOp) (d : List ℕ) :
    Count.oracleCost (Count.one (Has.inj o : Operation) d (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

private theorem noIndex (o : IndexOp) (d : List ℕ) :
    Count.oracleCost (Count.one (Has.inj o : Operation) d (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

private theorem noTest (q : CmpTst) (d : List ℕ) :
    Count.oracleCost (Count.test q d (Op := Operation)) = 0 := by
  simp [Count.oracleCost, Count.test, Count.lift_single]

/-- Both passes count even when one of the submitted blocks has no columns. -/
theorem estimate_oracleCost (stream n k ell data out : ℕ) :
    Count.oracleCost (stmtCost (estimate stream).body [n, k, ell, data, out]) =
      (2, k + (k + ell), 0) := by
  simp [estimate, estimateRoutineWith, estimateWith, prepareWith, sketchWith, finishWith,
    evaluateWith, batch, sampleRoutine, stmtCost_sampleVector, projectProbes, accumulate,
    combineTrace, ColumnProducts.sum, ColumnProducts.step, MGS.factorRoutine, MGS.factor,
    MGS.factorWithScratch, MGS.factorColumn, MGS.sweepRoutine, MGS.sweep, MGS.reduce,
    MGS.normalize, MGS.normalizeGuard, stmtCost, useCost, testCost, map_sum, noScalar,
    noVector, noDraw, noIndex, noTest, BatchedOperatorOp.cost]

end NLAlib.HutchPlusPlus.Oracle
