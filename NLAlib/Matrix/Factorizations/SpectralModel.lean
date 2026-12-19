/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.SpectralExecution
public import NLAlib.Ops.Profiles.Confined
public import NLAlib.Ops.Profiles.Sampling
public import NLAlib.Ops.Profiles.SingletonOracle

/-!
# Real spectral kernels with priced access to a hidden matrix

The same prices apply to algorithms with supplied inputs and to their sampled versions.
The matrix occurs only in the contracts of the three batch operations.

## Main results

* `NLAlib.Ops.RealKernels.SpectralPrices.model` assigns prices to the library model.
* `NLAlib.Ops.RealKernels.SpectralPrices.laws` supplies the local and oracle contracts.
-/

@[expose] public section

namespace NLAlib.Ops.RealKernels

/-- Price schedule for the dense spectral oracle. Scalar and structural operations
retain the prices of the underlying family. -/
structure SpectralPrices where
  /-- Vector kernel pricing rule. -/
  vectors : Standard.Costing
  /-- Work of matrix operations and batches at their actual dimensions. -/
  work : DenseSpectralOracleOp → List ℕ → ℕ
  /-- Internal workspace of matrix operations and batches. -/
  scratch : DenseSpectralOracleOp → List ℕ → ℕ

namespace SpectralPrices

variable {r b : ℕ} (p : SpectralPrices) (D : Inputs ℝ r b)
  {m n : (Fin r → ℕ) → ℕ}
  (A : (d : Fin r → ℕ) → D.Unstored d → Matrix (Fin (m d)) (Fin (n d)) ℝ)

/-- Apply the work and workspace schedules only to the priced kernel families. -/
noncomputable def model : AccessModel DenseSpectralOracleOp CmpTst D.problem :=
  denseSpectralOracle D A p.vectors
    (fun o => p.work (Has.inj o)) (fun o => p.scratch (Has.inj o))
    (fun o => p.work (Has.inj o)) (fun o => p.scratch (Has.inj o))
    (fun o => p.work (Has.inj o)) (fun o => p.scratch (Has.inj o))
    (fun o => p.work (Has.inj o)) (fun o => p.scratch (Has.inj o))
    (fun o => p.work (.inr o)) (fun o => p.scratch (.inr o))

/-- The SVD charge selected by this model at a rectangular shape. -/
def svdWork (a b : ℕ) : ℕ := p.work (Has.inj SpectralOp.svd) [a, b]

/-- Reading the SVD price from the model gives the same symbolic charge. -/
theorem operationWork_svd (a b : ℕ) :
    (p.model D A).resources.operationWork (Has.inj SpectralOp.svd) [a, b] =
      p.svdWork a b := rfl

/-- The three batched calls are the entire interface to the unstored matrix. -/
noncomputable def oracles : D.Oracles (p.model D A) :=
  Family.oracles (denseSpectral p.vectors
    (fun o => p.work (Has.inj o)) (fun o => p.scratch (Has.inj o))
    (fun o => p.work (Has.inj o)) (fun o => p.scratch (Has.inj o))
    (fun o => p.work (Has.inj o)) (fun o => p.scratch (Has.inj o))
    (fun o => p.work (Has.inj o)) (fun o => p.scratch (Has.inj o)))
    D A (fun o => p.work (.inr o)) (fun o => p.scratch (.inr o))

instance confined_model : (p.model D A).Confined := by
  unfold model denseSpectralOracle Family.oracleModel
  infer_instance

variable {p D A} {d : Fin r → ℕ} {x : D.problem.Input d}

/-- The model supplies exact local vector and spectral instructions alongside the
three batch operations for the matrix of the actual input. -/
theorem laws {I : Interp DenseSpectralOracleOp CmpTst ℝ} (h : (p.model D A).contracts d x I) :
    IsBatchedOracle I (A d (D.unstored d x.val.1)) ∧
    SpectralKernels.ExactLocal I ∧ SingletonOracle.Local I :=
  ⟨⟨fun o => h.1 (.inr o)⟩, SpectralKernels.exactLocal_of_contracts h,
    ⟨fun o => h.1 (Has.inj o), fun o => h.1 (Has.inj o), Functional.isCmpWithAdm h⟩⟩

/-- Projection onto the core preserves the hidden operator. Tape reads give the same
cursor semantics for every choice of distribution. -/
theorem sampled_laws {I : Interp (DenseSpectralOracleOp ⊕ SampleOp) CmpTst ℝ}
    {w : ℕ} (h : ((p.model D A).withSamples w).contracts d x I) :
    IsBatchedOracle (I.link sampleInclusion) (A d (D.unstored d x.val.1)) ∧
    SpectralKernels.ExactLocal (I.link sampleInclusion) ∧ IsSample I := by
  obtain ⟨ho, hl, _⟩ := laws (AccessModel.contracts_of_withSamples h)
  exact ⟨ho, hl, AccessModel.isSample_of_withSamples h⟩

end SpectralPrices

end NLAlib.Ops.RealKernels
