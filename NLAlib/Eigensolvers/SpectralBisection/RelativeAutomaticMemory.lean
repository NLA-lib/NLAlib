/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomatic
public import NLAlib.Eigensolvers.SpectralBisection.ProgramMatrixShapes
public import NLAlib.Ops.WorkspacePolynomial

/-!
# Peak memory for automatic spectral bisection

The scratch bound includes parameter selection, normalization, bisection and rescaling.
The supplied-kernel bound adds one reservation at the largest supported call shape.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.run_totalMemory_le`
  bounds peak occupancy including resident input and output buffers.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.RelativeAutomatic

open Ops

private theorem solveAndRescale_shapes (n a b : ℕ) (os : List ℕ) (hos : os.length = 6) :
    (stmtCost solveAndRescale ([n, a, b] ++ os)).CallsSatisfy (MatrixShape n) := by
  refine (Count.callsSatisfy_add _ _ _).mpr ⟨Count.callsSatisfy_test _ _ _, ?_⟩
  refine (Count.callsSatisfy_finset_sup _ _ (MatrixShape n)).mpr ?_
  intro l _
  refine (Count.callsSatisfy_add _ _ _).mpr ⟨Count.callsSatisfy_test _ _ _, ?_⟩
  refine (Count.callsSatisfy_finset_sup _ _ (MatrixShape n)).mpr ?_
  intro c _
  refine (Count.callsSatisfy_add _ _ _).mpr ⟨?_, matrixShapes_of_allOps n _ (by rfl) _⟩
  refine callsSatisfy_stmtCost_frame (d := [n, l, c]) (P := MatrixShape n) ?_ ?_
  · simp [IExp.evalList, IExp.eval, hos]
  · exact solve_matrixShapes n l c

/-- Every supplied matrix call has its declared shape, with each dimension at most the
original matrix order. -/
theorem dense_matrixShapes (n a b : ℕ) :
    (stmtCost dense.body (Program.environment (b := 5) ![n, a, b]).idx).CallsSatisfy
      (MatrixShape n) := by
  refine (Count.callsSatisfy_add _ _ _).mpr ⟨matrixShapes_of_allOps n _ (by rfl) _, ?_⟩
  refine (Count.callsSatisfy_add _ _ _).mpr ⟨callsSatisfy_testCost _ _ _ _, ?_⟩
  refine (Count.callsSatisfy_sup _ _ _).mpr ⟨matrixShapes_of_allOps n _ (by rfl) _, ?_⟩
  iterate 4 refine (Count.callsSatisfy_add _ _ _).mpr ⟨matrixShapes_of_allOps n _ (by rfl) _, ?_⟩
  refine callsSatisfy_stmtCost_frame_of_length (d := [n, a, b]) (P := MatrixShape n) ?_ ?_
  · rfl
  · exact solveAndRescale_shapes n a b

/-- The common allocation terms apart from the implementation-specific quadratic and constant
terms. The outer depth capacity is `n + a + 32`. -/
def sharedScratch (n a : ℕ) :=
  6 * n^3 + 6 * n^2 * a + 4 * n * a + 137 * n + 2 * a

private theorem dense_stored (n a b : ℕ) :
    stmtPeak (fun _ _ => 0) dense.body (Program.environment (b := 5) ![n, a, b]).idx ≤
      sharedScratch n a + 260 * n^2 + 177 := by
  apply (stmtPeak_le_workspacePoly _ (Program.boundedBy_sizeBounds _)).trans_eq
  have hp : dense.body.workspacePoly (Program.sizeBounds 3 5) =
      [(6, [0,0,0]), (6, [0,0,1]), (4, [0,1]), (137, [0]), (177, []), (260, [0,0]),
        (2, [1])] := by kernel_rfl
  rw [hp]
  change CountPoly.eval [n, a, b] _ = _
  poly_eval [sharedScratch]

private theorem scalar_stored (n a b : ℕ) :
    stmtPeak (fun _ _ => 0) scalar.body (Program.environment (b := 5) ![n, a, b]).idx ≤
      sharedScratch n a + 286 * n^2 + 315 := by
  apply (stmtPeak_le_workspacePoly _ (Program.boundedBy_sizeBounds _)).trans_eq
  have hp : scalar.body.workspacePoly (Program.sizeBounds 3 5) =
      [(6, [0,0,0]), (6, [0,0,1]), (4, [0,1]), (137, [0]), (315, []), (286, [0,0]),
        (2, [1])] := by kernel_rfl
  rw [hp]
  change CountPoly.eval [n, a, b] _ = _
  poly_eval [sharedScratch]

/-- The scalar implementation's complete peak additional workspace in model cells. -/
theorem run_peak_le {u : ℝ} {F : Arithmetic u} {a b n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {δ p : ℝ} {τ : Tape ℝ} {st}
    (hr : run F a b A δ p τ = some st) :
    st.peak ≤ sharedScratch n a + 286 * n^2 + 315 := by
  apply (run_resources hr).2.trans
  rw [staticPeak_eq, ResourceModel.queryReserve_of_zero _ (fun _ _ => rfl), Nat.add_zero]
  exact scalar_stored n a b

/-- The supplied-kernel implementation's peak workspace, including the largest single
kernel reservation among compatible shapes up to order `n`. -/
theorem runDense_peak_le {u : ℝ} {F : Arithmetic u} {a b n : ℕ}
    {mm : MatMulMap (ℝ × ℝ)} {qr : QRMap (ℝ × ℝ)} {w v} {A : Matrix (Fin n) (Fin n) ℂ}
    {δ p : ℝ} {τ : Tape ℝ} {st} (hr : runDense F a b mm qr w v A δ p τ = some st) :
    st.peak ≤ sharedScratch n a + 260 * n^2 + 177 + MatrixOp.workspaceEnvelope v n := by
  apply (runDense_resources hr).2.trans
  rw [staticPeak_eq, ResourceModel.queryReserve_of_zero _ (fun _ _ => rfl), Nat.add_zero]
  apply (stmtPeak_le_zero_add_on_support _ _ _ _ ?_).trans
    (Nat.add_le_add_right (dense_stored ..) _)
  intro o ds ho
  have h := workspace_le_envelope_of_matrixShape v (dense_matrixShapes n a b o ds ho)
  cases o <;> exact h

/-- The public input and output buffers occupy two interleaved complex matrices, a real
eigenvalue vector, and two real request cells. -/
theorem resident_cells {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (δ p : ℝ) :
    ((memory A δ p).store.map List.length).sum = 4 * n^2 + n + 2 := by
  simp [memory]
  ring

/-- Total peak occupancy, including resident inputs and outputs, after lowering matrix
operations to scalar instructions. -/
theorem run_totalMemory_le {u : ℝ} {F : Arithmetic u} {a b n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {δ p : ℝ} {τ : Tape ℝ} {st}
    (hr : run F a b A δ p τ = some st) :
    ((memory A δ p).store.map List.length).sum + st.peak ≤
      sharedScratch n a + 290 * n^2 + n + 317 := by
  rw [resident_cells]
  exact (Nat.add_le_add_left (run_peak_le hr) _).trans_eq (by ring)

/-- Total peak occupancy for the supplied implementation, including its resident buffers
and one primitive workspace reservation. -/
theorem runDense_totalMemory_le {u : ℝ} {F : Arithmetic u} {a b n : ℕ}
    {mm : MatMulMap (ℝ × ℝ)} {qr : QRMap (ℝ × ℝ)} {w v} {A : Matrix (Fin n) (Fin n) ℂ}
    {δ p : ℝ} {τ : Tape ℝ} {st} (hr : runDense F a b mm qr w v A δ p τ = some st) :
    ((memory A δ p).store.map List.length).sum + st.peak ≤
      sharedScratch n a + 264 * n^2 + n + 179 + MatrixOp.workspaceEnvelope v n := by
  rw [resident_cells]
  exact (Nat.add_le_add_left (runDense_peak_le hr) _).trans_eq (by ring)

end NLAlib.SpectralBisection.RelativeAutomatic
