/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Scalar
public import NLAlib.Eigensolvers.SpectralSubdivision.OperationCount
public import NLAlib.Ops.WorkspacePolynomial

/-!
# Scratch bounds for complex Schur subdivision

Compute an allocation envelope from each actual Ops tree. Loop iterations reuse their
scratch buffers. Temporary arrays from enclosing frames remain live across nested calls.

## Main results

* `NLAlib.SpectralSubdivision.scalarSchurProgram_memory`
  bounds peak storage of the scalar Schur solver.
-/
@[expose] public section
namespace NLAlib.SpectralSubdivision
open Ops

private theorem dense_peak (d : Fin 3 → ℕ) :
    stmtPeak (fun _ _ => 0) schurProgram.body (Program.environment (b := 5) d).idx ≤
      30 * d 0 ^ 2 + 4 * d 0 + 18 := by
  have h := stmtPeak_le_workspacePoly schurProgram.body
    (Program.boundedBy_sizeBounds (b := 5) d)
  have tree : Stmt.workspacePoly schurProgram.body (Program.sizeBounds 3 5) =
      [(30, [0, 0]), (18, []), (4, [0])] := by kernel_rfl
  rw [tree] at h
  exact h.trans_eq (by poly_eval [])

private theorem scalar_peak (d : Fin 3 → ℕ) :
    stmtPeak (fun _ _ => 0) scalarSchurProgram.body (Program.environment (b := 5) d).idx ≤
      46 * d 0 ^ 2 + 6 * d 0 + 102 := by
  have h := stmtPeak_le_workspacePoly scalarSchurProgram.body
    (Program.boundedBy_sizeBounds (b := 5) d)
  have tree : Stmt.workspacePoly scalarSchurProgram.body (Program.sizeBounds 3 5) =
      [(6, [0]), (46, [0, 0]), (102, [])] := by kernel_rfl
  rw [tree] at h
  exact h.trans_eq (by poly_eval [])

/-- Peak storage of the supplied-kernel program in abstract cells. The workspace allowance
is the largest workspace of one supported call; it is added once to resident and scratch. -/
theorem schurProgram_memory {K : Type} [Inhabited K] (w v : MatrixOp → List ℕ → ℕ)
    (I : Interp DenseOp (CmpTst ⊕ IdxTst) K) (τ : Tape K) (d : Fin 3 → ℕ)
    (x : (problem (K := K)).Input d) {st}
    (run : exec schurProgram I (Dense.resources w v) (problem (K := K)).formats τ d
      ((problem (K := K)).initial d x) =
      some st) (E : ℕ) (workspace : Count.BoundsWorkspace
      (stmtCost schurProgram.body (Program.environment (b := 5) d).idx)
      (Dense.resources w v).workspace E) :
    (problem (K := K)).initialBytes d x + st.peak ≤ 36 * d 0 ^ 2 + 4 * d 0 + 21 + E := by
  have h := (exec_static run).2
  rw [staticPeak_eq, ResourceModel.queryReserve_of_zero _ (fun _ _ => rfl), Nat.add_zero] at h
  have e := stmtPeak_le_zero_add_on_support _ E _ _ workspace
  rw [initialBytes_problem]
  nlinarith [dense_peak d]

/-- Peak storage of the whole scalar-linked program in the abstract-cell model.
The initial storage includes the input, parameters, both output factors and the status word. -/
theorem scalarSchurProgram_memory {K : Type} [Inhabited K]
    (R : ResourceModel ScalarOperation ScalarIndex.Queries)
    (workspace : ∀ o ds, R.workspace o ds = 0) (query : ∀ q ds, R.queryWorkspace q ds = 0)
    (I : Interp ScalarOperation ScalarIndex.Queries K) (τ : Tape K) (d : Fin 3 → ℕ)
    (x : (problem (K := K)).Input d) {st}
    (run : exec scalarSchurProgram I R (problem (K := K)).formats τ d
      ((problem (K := K)).initial d x) = some st) :
    (problem (K := K)).initialBytes d x + st.peak ≤ 52 * d 0 ^ 2 + 6 * d 0 + 105 := by
  have h := (exec_static run).2
  rw [staticPeak_eq, ResourceModel.queryReserve_of_zero _ query, Nat.add_zero,
    show R.workspace = fun _ _ => 0 from funext fun o => funext (workspace o)] at h
  rw [initialBytes_problem]
  nlinarith [scalar_peak d]

end NLAlib.SpectralSubdivision
