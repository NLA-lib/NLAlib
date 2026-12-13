/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticMemory
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticWork
public import NLAlib.Ops.SelectedWork

/-!
# Supplied-kernel call counts for automatic spectral bisection

The matrix call count omits scalar arithmetic and control work. It yields a bound using
a single price ceiling when the exact call histogram is unavailable.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.runDense_work_envelope_le`
  bounds work over the matrix dimensions reached by the solver.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.RelativeAutomatic

open Ops

private def isMatrix : DenseOp → Bool
  | .matrix _ => true
  | _ => false

/-- One count for each supplied matrix multiplication or QR, at any dimensions. -/
noncomputable def matrixCalls (c : Count DenseOp ScalarIndex.Queries) : ℕ :=
  Count.weight (Dense.matrixWeight (fun _ _ => 1)) (fun _ _ => 0) c

private theorem selected_bound (n a b : ℕ) :
    CountPoly.eval [n, a, b] ((dense.body.keepCalls isMatrix).countPoly
      (Program.sizeBounds 3 5)) ≤ 51249 * (n+1) * (n+a+b+1)^2 := by
  have hp : (dense.body.keepCalls isMatrix).countPoly (Program.sizeBounds 3 5) =
      [(3, []), (51249, [0]), (4721, [0,0]), (3137, [0,1]), (792, [0,2]), (48, [0,1,1]),
        (24, [0,1,2]), (144, [0,0,1]), (96, [0,0,0]), (24, [0,0,2])] := by kernel_rfl
  rw [hp]
  simp only [CountPoly.eval, CountPoly.monoEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, List.getD_cons_zero, List.getD_cons_succ]
  ring_nf
  omega

/-- The full automatic driver's supplied matrix calls, over all actual call dimensions. -/
theorem runDense_calls_le {u : ℝ} {F : Arithmetic u} {a b n : ℕ}
    {mm : MatMulMap (ℝ × ℝ)} {qr : QRMap (ℝ × ℝ)} {w v} {A : Matrix (Fin n) (Fin n) ℂ}
    {δ p : ℝ} {τ : Tape ℝ} {st} (hr : runDense F a b mm qr w v A δ p τ = some st) :
    matrixCalls (Count.original st.cost) ≤ 51249 * (n+1) * (n+a+b+1)^2 := by
  obtain ⟨raw, hraw, _, hcost⟩ := exec_original_count (p := dense) hr
  let g := Dense.matrixWeight (fun _ _ => 1)
  have h := evalCounted_weight_le g (fun _ _ => 0) hraw
  simp only [St.init, map_zero, Nat.zero_add] at h
  rw [← stmtWeightedCost_keepCalls (sel := isMatrix)
    (fun o ds ho => by cases o <;> simp [isMatrix, g, Dense.matrixWeight] at ho ⊢)] at h
  have hp := stmtWeightedCost_le_countPoly (op := g) (query := fun _ _ => 0)
    (fun o _ => by cases o <;> simp [g, Dense.matrixWeight])
    (fun _ _ => Nat.zero_le _) (dense.body.keepCalls isMatrix)
    (Program.boundedBy_sizeBounds (b := 5) ![n, a, b])
  rw [← hcost]
  exact (h.trans hp).trans (selected_bound ..)

private theorem priced_calls {c : Count DenseOp ScalarIndex.Queries} {n : ℕ}
    (w : MatrixOp → List ℕ → ℕ) (h : c.CallsSatisfy (MatrixShape n)) :
    Count.weight (Dense.matrixWeight w) (fun _ _ => 0) c ≤
      matrixCalls c * MatrixOp.workspaceEnvelope w n := by
  classical
  induction c using Finsupp.induction with
  | zero => simp [matrixCalls]
  | single_add key m c hk hm ih =>
    obtain ⟨hs, hc⟩ := (Count.callsSatisfy_add _ _ _).mp h
    have htail := ih hc
    simp only [matrixCalls, map_add, Nat.add_mul] at htail ⊢
    refine Nat.add_le_add ?_ htail
    rcases key with ⟨o | q, ds⟩
    · have hshape := hs o ds (by simpa using hm)
      have henv := workspace_le_envelope_of_matrixShape w hshape
      cases o <;> simp only [Count.weight, Dense.matrixWeight, Count.lift_single, Sum.elim_inl,
        smul_eq_mul, Nat.mul_one, Nat.mul_zero, Nat.zero_mul, le_refl]
      exact Nat.mul_le_mul_left _ henv
    · simp [Count.weight, Count.lift_single]

/-- Total work in terms of the maximum declared price on valid multiplication and QR shapes
up to order `n`. The two factors for nonmatrix work and supplied calls are independent. -/
theorem runDense_work_envelope_le {u : ℝ} {F : Arithmetic u} {a b n : ℕ}
    {mm : MatMulMap (ℝ × ℝ)} {qr : QRMap (ℝ × ℝ)} {w v} {A : Matrix (Fin n) (Fin n) ℂ}
    {δ p : ℝ} {τ : Tape ℝ} {st} (hr : runDense F a b mm qr w v A δ p τ = some st) :
    (Dense.resources w v).work st.cost ≤ 6405527 * (n+1)^3 * (n+a+b+1)^2 +
      51249 * (n+1) * (n+a+b+1)^2 * MatrixOp.workspaceEnvelope w n := by
  obtain ⟨raw, hraw, _, hcost⟩ := exec_original_count (p := dense) hr
  have hs := (dense_matrixShapes n a b).mono (by simpa [St.init] using (exec_within hraw).2.1)
  rw [hcost] at hs
  apply (runDense_work_le hr).trans
  exact Nat.add_le_add_left ((priced_calls w hs).trans
    (Nat.mul_le_mul_right _ (runDense_calls_le hr))) _

end NLAlib.SpectralBisection.RelativeAutomatic
