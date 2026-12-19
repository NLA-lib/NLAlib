/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.BatchedOracle
public import NLAlib.Ops.Profiles.Confined
public import NLAlib.Ops.Profiles.Prices
public import NLAlib.Ops.Profiles.Sampling

/-!
# Exact real level-one BLAS and batched products

The same vector family can be used with or without tape reads.
A batch has a separate price and scratch charge for each direction and width.

## Main results

* `NLAlib.Ops.BlasBatches.laws` recovers the exact local and oracle contracts.
* `NLAlib.Ops.BlasBatches.sampled_laws` also supplies the tape cursor contract.
-/

@[expose] public section

namespace NLAlib.Ops.BlasBatches

open RealKernels

/-- Exact real scalar operations and vectors with three matrix calls. -/
abbrev Operation := RCLikeBlas.Operation ⊕ BatchedOperatorOp

instance : Has ScalarOp Operation := Has.sumLeft _ _ _ inferInstance
instance : Has Blas1Op Operation := Has.sumLeft _ _ _ inferInstance

/-- The same alphabet extended by tape reads. -/
abbrev Sampled := Operation ⊕ SampleOp

instance : Has ScalarOp Sampled := Has.sumLeft _ _ _ inferInstance
instance : Has Blas1Op Sampled := Has.sumLeft _ _ _ inferInstance
instance : Has BatchedOperatorOp Sampled := Has.sumLeft _ _ _ inferInstance

/-- Logical traffic at the program interface, including the input and output
blocks of each request. The zero matrix supplies only the dimensions. -/
noncomputable def sampledTraffic (width m n : ℕ) : Price Sampled CmpTst (ℕ × ℕ) :=
  Price.operations fun o => match o with
    | .inl (.inl (.inl s)) => Price.traffic width ((RCLikeBlas.machine : Machine ℝ).fn s)
    | .inl (.inl (.inr b)) => Price.traffic width (RCLikeBlas.functions (𝕜 := ℝ) b)
    | .inl (.inr b) => Price.traffic width (BatchedOperatorOp.kernel
        (0 : Matrix (Fin m) (Fin n) ℝ) b)
    | .inr s => Price.traffic width (BlockFn.draw (K := ℝ) (sampleStream s))

/-- Logical oracle traffic is independent of the entries of the hidden matrix. -/
theorem sampledTraffic_batch {m n : ℕ} (width : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (o : BatchedOperatorOp) (d : List ℕ) :
    sampledTraffic width m n (.inl (Has.inj o)) d =
      Price.traffic width (BatchedOperatorOp.kernel A o) d := by
  cases o <;> rfl

/-- Independent operation prices for local vectors and the hidden matrix. -/
structure Prices where
  /-- Vector price convention. -/
  cost : Standard.Costing
  /-- Batch work at the requested widths. -/
  work : BatchedOperatorOp → List ℕ → ℕ
  /-- Internal batch workspace. -/
  scratch : BatchedOperatorOp → List ℕ → ℕ

variable {r b : ℕ} (p : Prices) (D : Inputs ℝ r b)
  {m n : (Fin r → ℕ) → ℕ}
  (A : (d : Fin r → ℕ) → D.Unstored d → Matrix (Fin (m d)) (Fin (n d)) ℝ)

/-- Level-one kernels with exact real arithmetic. -/
noncomputable def family : Family RCLikeBlas.Operation :=
  (scalar RCLikeBlas.machine).sum (vectors p.cost)

/-- Access to the unstored matrix through batched calls. -/
noncomputable def model : AccessModel Operation CmpTst D.problem :=
  (family p).oracleModel D A p.work p.scratch

/-- All local operations are independent of the hidden matrix. -/
noncomputable def oracles : D.Oracles (model p D A) :=
  (family p).oracles D A p.work p.scratch

instance confined : (model p D A).Confined := by
  unfold model Family.oracleModel
  infer_instance

variable {p D A} {d : Fin r → ℕ} {x : D.problem.Input d}

/-- Exact arithmetic and the three contracts for the actual hidden input. -/
theorem laws {I : Interp Operation CmpTst ℝ} (h : (model p D A).contracts d x I) :
    IsBatchedOracle I (A d (D.unstored d x.val.1)) ∧ IsScalar RCLikeBlas.machine I ∧
    RCLikeBlas.IsExact I ∧ IsCmp id I :=
  ⟨⟨fun o => h.1 (.inr o)⟩, fun o => h.1 (Has.inj o), fun o => h.1 (Has.inj o),
    Functional.isCmpWithAdm h⟩

/-- Adding a tape leaves the scalar, vector and matrix contracts unchanged. -/
theorem sampled_laws {I : Interp Sampled CmpTst ℝ} {w : ℕ}
    (h : ((model p D A).withSamples w).contracts d x I) :
    IsBatchedOracle I (A d (D.unstored d x.val.1)) ∧ IsScalar RCLikeBlas.machine I ∧
    RCLikeBlas.IsExact I ∧ IsCmp id I ∧ IsSample I :=
  ⟨⟨fun o => h.1 (.inl (.inr o))⟩, fun o => h.1 (Has.inj o), fun o => h.1 (Has.inj o),
    (laws (AccessModel.contracts_of_withSamples h)).2.2.2, AccessModel.isSample_of_withSamples h⟩

end NLAlib.Ops.BlasBatches
