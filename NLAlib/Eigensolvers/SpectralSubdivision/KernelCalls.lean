/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.OperationCount
public import NLAlib.Ops.SelectedWork
public import NLAlib.Ops.Profiles.DenseWork

/-!
# Dimension-sensitive cost of complex Schur subdivision

The ledger retains every kernel name and dimension tuple. Bounding the total number of
calls by name gives separate caps for multiplication, rectangular QR and checked solves.

## Main results

* `NLAlib.SpectralSubdivision.schurProgram_work_at_dimensions`
  bounds work using the prices of the actual kernel dimensions.
-/
@[expose] public section
namespace NLAlib.SpectralSubdivision
open Ops

/-- Select one kernel constructor while preserving its call dimensions. -/
def selectedKernel (k : MatrixOp) : DenseOp → Bool
  | .matrix o => decide (k = o)
  | _ => false

/-- Number of calls to one dense matrix kernel, summed over its actual dimension tuples. -/
noncomputable def kernelCalls (k : MatrixOp) (cost : Count DenseOp (CmpTst ⊕ IdxTst)) : ℕ :=
  Count.weight (fun o _ => if selectedKernel k o then 1 else 0) (fun _ _ => 0) cost

/-- Whole-program bound for one kind of matrix call, on every returned run including fallback. -/
theorem schurProgram_kernelCalls_le {K : Type} (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {formats : Fin 5 → StorageFormat}
    {d : Fin 3 → ℕ} {m : Mem K} {st}
    (run : exec schurProgram I R formats τ d m = some st) (k : MatrixOp) :
    kernelCalls k (Count.original st.cost) ≤ match k with
      | .hermitianSquare => 0
      | .mul => 3 * d 0 * d 1 * d 2 + 6 * d 0 * d 1 + 6 * d 1
      | .qr => 2 * d 0 * d 1 * d 2 + 6 * d 0 * d 1 + 2 * d 1
      | .trsm => 2 * d 0 * d 1 * d 2 + 3 * d 0 * d 1 + 2 * d 1 := by
  obtain ⟨raw, hr, _, cost⟩ := exec_original_count (p := schurProgram) run
  let g : DenseOp → List ℕ → ℕ := fun o _ => if selectedKernel k o then 1 else 0
  have h := evalCounted_weight_le g (fun _ _ => 0) hr
  simp only [St.init, map_zero, Nat.zero_add] at h
  rw [← stmtWeightedCost_keepCalls (sel := selectedKernel k) (fun o ds ho => by simp [g, ho])] at h
  have hp := stmtWeightedCost_le_countPoly (op := g) (query := fun _ _ => 0)
    (fun o _ => by dsimp only [g]; split <;> decide) (fun _ _ => Nat.zero_le _)
    (schurProgram.body.keepCalls (selectedKernel k)) (Program.boundedBy_sizeBounds (b := 5) d)
  rw [← cost]
  apply (h.trans hp).trans
  cases k
  · have eq : (schurProgram.body.keepCalls (selectedKernel .mul)).countPoly
        (Program.sizeBounds 3 5) =
        [(3, [0, 1, 2]), (6, [0, 1]), (6, [1])] := by kernel_rfl
    rw [eq]; exact le_of_eq (by poly_eval [])
  · have eq : (schurProgram.body.keepCalls (selectedKernel .qr)).countPoly
        (Program.sizeBounds 3 5) =
        [(2, [1]), (2, [0, 1, 2]), (6, [0, 1])] := by kernel_rfl
    rw [eq]; exact le_of_eq (by poly_eval [])
  · have eq : (schurProgram.body.keepCalls (selectedKernel .trsm)).countPoly
        (Program.sizeBounds 3 5) =
        [(2, [1]), (2, [0, 1, 2]), (3, [0, 1])] := by kernel_rfl
    rw [eq]; exact le_of_eq (by poly_eval [])
  · have eq : (schurProgram.body.keepCalls (selectedKernel .hermitianSquare)).countPoly
        (Program.sizeBounds 3 5) = [] := by kernel_rfl
    rw [eq]; exact le_rfl

/-- For arbitrary kernel prices, total work is at most the scalar/index/control polynomial
plus the exact sum of the supplied matrix charges at their executed dimensions. -/
theorem schurProgram_work_at_dimensions {K : Type} (w v : MatrixOp → List ℕ → ℕ)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {formats : Fin 5 → StorageFormat}
    {d : Fin 3 → ℕ} {m : Mem K} {st}
    (run : exec schurProgram I (Dense.resources w v) formats τ d m = some st) :
    (Dense.resources w v).work st.cost ≤
      d 1 * d 2 * (97 * d 0 ^ 3 + 15 * d 0 ^ 2 + 115 * d 0) +
      d 1 * (279 * d 0 ^ 3 + 242 * d 0 ^ 2 + 613 * d 0 + 198) +
      166 * d 0 ^ 2 + 29 * d 0 + 243 +
      Count.weight (Dense.matrixWeight w) (fun _ _ => 0) (Count.original st.cost) := by
  rw [Dense.work_eq_nonmatrix_add_matrix]
  apply Nat.add_le_add_right
  have h := schurProgram.exec_weight_le_countPoly (Dense.resources w v)
    (Dense.resources (fun _ _ => 0) v) (fun o _ => by cases o <;> simp [Dense.resources])
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) run
  exact h.trans_eq (eval_countPoly_schurProgram d)
end NLAlib.SpectralSubdivision
