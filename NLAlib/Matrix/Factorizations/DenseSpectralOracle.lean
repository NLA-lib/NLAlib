/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.RealKernels
public import NLAlib.Ops.Profiles.BatchedOracle

/-!
# Dense spectral computation with batched matrix access

The local kernels operate on packed real operands, including the thin SVD.
Only forward, adjoint and joint batches see the matrix of the unstored input.

## Main results

* `NLAlib.Ops.RealKernels.denseSpectralOracle` supplies the combined access model.
* `NLAlib.Ops.RealKernels.oracleCost_local` excludes local calls from the pass count.
-/

@[expose] public section

namespace NLAlib.Ops.RealKernels

/-- The local signature of `denseSpectral`. -/
abbrev DenseSpectralOp :=
  ((((ScalarOp ⊕ Blas1Op) ⊕ LevelTwoOp) ⊕ ProductOp) ⊕ FactorOp) ⊕ SpectralOp

/-- The combined signature for algorithms on a hidden matrix. -/
abbrev DenseSpectralOracleOp := DenseSpectralOp ⊕ BatchedOperatorOp

instance : Has SpectralOp DenseSpectralOracleOp := Has.sumLeft _ _ _ inferInstance

instance : Has FactorOp DenseSpectralOracleOp :=
  Has.sumLeft _ _ _ (Has.sumLeft _ _ _ inferInstance)

instance : Has ProductOp DenseSpectralOracleOp :=
  Has.sumLeft _ _ _ (Has.sumLeft _ _ _ (Has.sumLeft _ _ _ inferInstance))

instance : Has LevelTwoOp DenseSpectralOracleOp :=
  Has.sumLeft _ _ _ (Has.sumLeft _ _ _ (Has.sumLeft _ _ _ (Has.sumLeft _ _ _ inferInstance)))

instance : Has Blas1Op DenseSpectralOracleOp :=
  Has.sumLeft _ _ _ (Has.sumLeft _ _ _ (Has.sumLeft _ _ _ (Has.sumLeft _ _ _
    (Has.sumLeft _ _ _ inferInstance))))

instance : Has ScalarOp DenseSpectralOracleOp :=
  Has.sumLeft _ _ _ (Has.sumLeft _ _ _ (Has.sumLeft _ _ _ (Has.sumLeft _ _ _
    (Has.sumLeft _ _ _ inferInstance))))

/-- The local price schedule is independent of the oracle prices. -/
noncomputable def denseSpectralOracle {r b : ℕ} (D : Inputs ℝ r b)
    {m n : (Fin r → ℕ) → ℕ}
    (A : (d : Fin r → ℕ) → D.Unstored d → Matrix (Fin (m d)) (Fin (n d)) ℝ)
    (cost : Standard.Costing) (vw vs : LevelTwoOp → List ℕ → ℕ)
    (w s : ProductOp → List ℕ → ℕ) (fw fs : FactorOp → List ℕ → ℕ)
    (v t : SpectralOp → List ℕ → ℕ) (ow os : BatchedOperatorOp → List ℕ → ℕ) :
    AccessModel DenseSpectralOracleOp CmpTst D.problem :=
  (denseSpectral cost vw vs w s fw fs v t).oracleModel D A ow os

/-- Local arithmetic and spectral operations have zero oracle cost. -/
theorem oracleCost_local (o : DenseSpectralOp) (d : List ℕ) :
    Count.oracleCost (Count.one (Sum.inl o : DenseSpectralOracleOp) d
      (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

end NLAlib.Ops.RealKernels
