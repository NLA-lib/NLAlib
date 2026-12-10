/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.MonomialWorkspace
public import NLAlib.Eigensolvers.ShiftedQR.Cost
public import NLAlib.Eigensolvers.ShiftedQR.RoundedSmallEigCertification
public import NLAlib.Eigensolvers.Schur.EigCertification
public import NLAlib.Eigensolvers.Schur.VerifiedCertificate

/-!
# Peak live workspace of the shifted QR programs

The indexed bounds follow the actual scoped allocation trees. They exclude the caller's
buffers. In exact arithmetic one active spectral kernel can also occupy private workspace.

## Main results

* `NLAlib.ShiftedQR.exactDeflation_scratch_le` and `NLAlib.ShiftedQR.shqrSmallEig_scratch_le`
  bound the scratch of exact and rounded Hessenberg deflation.
* `NLAlib.Schur.denseSchur_scratch_le`, `NLAlib.Schur.verifiedSchur_scratch_le` and
  `NLAlib.Schur.denseEig_scratch_le` bound the scratch of the dense pipelines.
-/
@[expose] public section
namespace NLAlib
open Ops SmallEig

private def initialPeakSlots (r b : ℕ) : List WorkMono :=
  (List.range r).map (fun i => ⟨1, List.replicate i 0 ++ [1]⟩) ++ List.replicate b (.const 0)

namespace ShiftedQR

-- Kernel reduction evaluates all nested calls of the fixed tree.
set_option maxRecDepth 100000 in
private theorem exactDeflation_peak_monomial :
    stmtPeakMono (deflationProgram scalarDecouple).body (initialPeakSlots 5 3) =
      ⟨102, [2, 0, 1]⟩ := by kernel_rfl

/-- Peak scratch of the exact Hessenberg deflation, in the
unit-cell resource model. -/
theorem exactDeflation_scratch_le (K W : EigenvalueKernelOp → List ℕ → ℕ)
    (w : ℕ) (d : Fin 5 → ℕ)
    (hw : (stmtCost (deflationProgram scalarDecouple).body
      (Program.environment (b := 3) d).idx).BoundsWorkspace (resources K W).workspace w) :
    staticPeak (resources K W) (deflationProgram scalarDecouple) d ≤
      102 * (d 0 + 1) ^ 2 * (d 2 + 1) + w := by
  let bs := [d 0 + 1, d 1 + 1, d 2 + 1, d 3 + 1, d 4 + 1]
  have hb : ∀ x ∈ bs, 1 ≤ x := by simp [bs]
  have slots : SlotsLe bs (Program.environment (b := 3) d).idx (initialPeakSlots 5 3) := by
    change List.Forall₂ _ [d 0, d 1, d 2, d 3, d 4, 0, 0, 0] _
    simp [bs, initialPeakSlots, List.range_succ, WorkMono.eval, WorkMono.const, powProd]
  have H := stmtPeak_zero_le_peakMono hb (deflationProgram scalarDecouple).body slots
  rw [exactDeflation_peak_monomial] at H
  rw [staticPeak, stmtPeak_instrument, ResourceModel.queryReserve_of_zero _ (fun _ _ => rfl),
    Nat.add_zero]
  apply (stmtPeak_le_zero_add_on_support _ w _ _ hw).trans
  apply Nat.add_le_add_right _ w
  simpa [bs, WorkMono.eval, powProd, mul_assoc] using H

end ShiftedQR

namespace ShiftedQR

-- Kernel reduction evaluates all nested calls of the fixed tree.
set_option maxRecDepth 100000 in
private theorem shqrSmallEig_peak_monomial (sG : ℕ) :
    stmtPeakMono (shqrSmallEigProgram sG).body (initialPeakSlots 5 5) =
      ⟨179, [2, 2, 1, 1, 1]⟩ := by kernel_rfl

/-- Peak scratch of the rounded Hessenberg shifted QR with the BGS III leaf, in the
unit-cell resource model. -/
theorem shqrSmallEig_scratch_le (sG : ℕ) (d : Fin 5 → ℕ) :
    staticPeak smallEigResources (shqrSmallEigProgram sG) d ≤
      179 * (d 0 + 1) ^ 2 * (d 1 + 1) ^ 2 * (d 2 + 1) * (d 3 + 1) * (d 4 + 1) := by
  let bs := [d 0 + 1, d 1 + 1, d 2 + 1, d 3 + 1, d 4 + 1]
  have hb : ∀ x ∈ bs, 1 ≤ x := by simp [bs]
  have slots : SlotsLe bs (Program.environment (b := 5) d).idx (initialPeakSlots 5 5) := by
    change List.Forall₂ _ [d 0, d 1, d 2, d 3, d 4, 0, 0, 0, 0, 0] _
    simp [bs, initialPeakSlots, List.range_succ, WorkMono.eval, WorkMono.const, powProd]
  have H := stmtPeak_zero_le_peakMono hb (shqrSmallEigProgram sG).body slots
  rw [shqrSmallEig_peak_monomial] at H
  rw [staticPeak, stmtPeak_instrument, ResourceModel.queryReserve_of_zero _ (fun _ _ => rfl),
    Nat.add_zero]
  rw [show smallEigResources.workspace = (fun _ _ => 0) by rfl]
  simpa [bs, WorkMono.eval, powProd, mul_assoc] using H

end ShiftedQR

namespace Schur

-- Kernel reduction evaluates all nested calls of the fixed tree.
set_option maxRecDepth 100000 in
private theorem denseSchur_peak_monomial (sG : ℕ) :
    stmtPeakMono (schurPipelineProgram frobNormStage (ginibrePerturb sG) hessenbergReduceQ
    (ShiftedQR.roundedShQRSchur sG)).body (initialPeakSlots 6 4) =
      ⟨181, [2, 0, 1, 2, 1, 1]⟩ := by kernel_rfl

/-- Peak scratch of the dense Schur pipeline, in the
unit-cell resource model. -/
theorem denseSchur_scratch_le (sG : ℕ) (d : Fin 6 → ℕ) :
    staticPeak smallEigResources (schurPipelineProgram frobNormStage
      (ginibrePerturb sG) hessenbergReduceQ
    (ShiftedQR.roundedShQRSchur sG)) d ≤
      181 * (d 0 + 1) ^ 2 * (d 2 + 1) * (d 3 + 1) ^ 2 * (d 4 + 1) * (d 5 + 1) := by
  let bs := [d 0 + 1, d 1 + 1, d 2 + 1, d 3 + 1, d 4 + 1, d 5 + 1]
  have hb : ∀ x ∈ bs, 1 ≤ x := by simp [bs]
  have slots : SlotsLe bs (Program.environment (b := 4) d).idx (initialPeakSlots 6 4) := by
    change List.Forall₂ _ [d 0, d 1, d 2, d 3, d 4, d 5, 0, 0, 0, 0] _
    simp [bs, initialPeakSlots, List.range_succ, WorkMono.eval, WorkMono.const, powProd]
  have H := stmtPeak_zero_le_peakMono hb (schurPipelineProgram frobNormStage
    (ginibrePerturb sG) hessenbergReduceQ
    (ShiftedQR.roundedShQRSchur sG)).body slots
  rw [denseSchur_peak_monomial] at H
  rw [staticPeak, stmtPeak_instrument, ResourceModel.queryReserve_of_zero _ (fun _ _ => rfl),
    Nat.add_zero]
  rw [show smallEigResources.workspace = (fun _ _ => 0) by rfl]
  simpa [bs, WorkMono.eval, powProd, mul_assoc] using H

end Schur

namespace Schur

-- Kernel reduction evaluates all nested calls of the fixed tree.
set_option maxRecDepth 100000 in
private theorem verifiedSchur_peak_monomial (sG : ℕ) :
    stmtPeakMono (verifiedSchurProgram sG).body (initialPeakSlots 6 4) =
      ⟨189, [2, 0, 1, 2, 1, 1]⟩ := by kernel_rfl

/-- Peak scratch of the residual-checked dense Schur pipeline, in the
unit-cell resource model. -/
theorem verifiedSchur_scratch_le (sG : ℕ) (d : Fin 6 → ℕ) :
    staticPeak smallEigResources (verifiedSchurProgram sG) d ≤
      189 * (d 0 + 1) ^ 2 * (d 2 + 1) * (d 3 + 1) ^ 2 * (d 4 + 1) * (d 5 + 1) := by
  let bs := [d 0 + 1, d 1 + 1, d 2 + 1, d 3 + 1, d 4 + 1, d 5 + 1]
  have hb : ∀ x ∈ bs, 1 ≤ x := by simp [bs]
  have slots : SlotsLe bs (Program.environment (b := 4) d).idx (initialPeakSlots 6 4) := by
    change List.Forall₂ _ [d 0, d 1, d 2, d 3, d 4, d 5, 0, 0, 0, 0] _
    simp [bs, initialPeakSlots, List.range_succ, WorkMono.eval, WorkMono.const, powProd]
  have H := stmtPeak_zero_le_peakMono hb (verifiedSchurProgram sG).body slots
  rw [verifiedSchur_peak_monomial] at H
  rw [staticPeak, stmtPeak_instrument, ResourceModel.queryReserve_of_zero _ (fun _ _ => rfl),
    Nat.add_zero]
  rw [show smallEigResources.workspace = (fun _ _ => 0) by rfl]
  simpa [bs, WorkMono.eval, powProd, mul_assoc] using H

end Schur

namespace Schur

-- Kernel reduction evaluates all nested calls of the fixed tree.
set_option maxRecDepth 100000 in
private theorem denseEig_peak_monomial (sG : ℕ) :
    stmtPeakMono (eigSolverProgram (denseSchur sG) triEigvecStage).body (initialPeakSlots 7 6) =
      ⟨182, [2, 0, 1, 2, 1, 1]⟩ := by kernel_rfl

/-- Peak scratch of the dense eigendecomposition pipeline, in the
unit-cell resource model. -/
theorem denseEig_scratch_le (sG : ℕ) (d : Fin 7 → ℕ) :
    staticPeak smallEigResources (eigSolverProgram (denseSchur sG) triEigvecStage) d ≤
      182 * (d 0 + 1) ^ 2 * (d 2 + 1) * (d 3 + 1) ^ 2 * (d 4 + 1) * (d 5 + 1) := by
  let bs := [d 0 + 1, d 1 + 1, d 2 + 1, d 3 + 1, d 4 + 1, d 5 + 1, d 6 + 1]
  have hb : ∀ x ∈ bs, 1 ≤ x := by simp [bs]
  have slots : SlotsLe bs (Program.environment (b := 6) d).idx (initialPeakSlots 7 6) := by
    change List.Forall₂ _ [d 0, d 1, d 2, d 3, d 4, d 5, d 6, 0, 0, 0, 0, 0, 0] _
    simp [bs, initialPeakSlots, List.range_succ, WorkMono.eval, WorkMono.const, powProd]
  have H := stmtPeak_zero_le_peakMono hb
    (eigSolverProgram (denseSchur sG) triEigvecStage).body slots
  rw [denseEig_peak_monomial] at H
  rw [staticPeak, stmtPeak_instrument, ResourceModel.queryReserve_of_zero _ (fun _ _ => rfl),
    Nat.add_zero]
  rw [show smallEigResources.workspace = (fun _ _ => 0) by rfl]
  simpa [bs, WorkMono.eval, powProd, mul_assoc] using H

end Schur

end NLAlib
