/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.PartitionCost
public import NLAlib.Eigensolvers.SpectralBisection.RunTheorem
public import NLAlib.Ops.ClaimTransfer

/-!
# Accuracy and block-size-sensitive work of spectral bisection on one execution

The supplied-radius program has the Shah diagonalization guarantee and the quadratic
non-matrix overhead of `NLAlib.SpectralBisection.partitionedBisectionAlgorithm`. The
certificate covers work and storage on every tape. The accuracy event uses the same rounded
uniform and Gaussian tape law as `NLAlib.SpectralBisection.countedBisectionClaim`.

## Main results

* `NLAlib.SpectralBisection.partitionedBisectionClaim` combines the accuracy probability with
  the block-size-sensitive resource bounds for the same counted execution.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops MeasureTheory

variable {K : Type} [Inhabited K] [MeasurableSpace K] [MeasurableSingletonClass K]
  {domain : (Fin 3 → ℕ) → Prop} {admitted : ∃ d, domain d}

/-- With failure probability at most `p`, the counted run returns an approximate unitary
diagonalization with spectral residual at most `2 δ R` and near-unitarity tolerance `δ / 3`
within the work, span and storage bounds of `partitionedSpecification`. -/
noncomputable def partitionedBisectionClaim (M : Machine K) (dec : K → ℝ)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (matrixWork matrixWorkspace : MatrixOp → List ℕ → ℕ) (T : ℕ → ℕ)
    (hLit : ∀ d, domain d → IsExactNatLit dec M (max (d 0) 4))
    (hN : ∀ d, domain d → 2 ≤ d 0) (hT : Monotone T)
    (hadd : ∀ i j, T i + T j ≤ T (i + j))
    (hMatrix : ∀ o ds, matrixWork o ds ≤ T (ds.foldr max 0))
    (roundUnif roundGaussian : ℝ → K)
    {u floor bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hAcc : FloatMachine.IsAccurate (M.toFloatMachine dec mm qr (M.uniformSample roundUnif)
      (M.normalSample roundGaussian)) dec u floor bound muM muQ cN)
    (hUnif : Measurable roundUnif) (hGaussian : Measurable roundGaussian)
    (hUnifRange : (Set.range roundUnif).Countable)
    (hGaussianRange : (Set.range roundGaussian).Countable)
    (hMuM : Monotone muM) (hMuQ : Monotone muQ)
    (hMuM0 : 0 ≤ muM 0) (hMuQ0 : 0 ≤ muQ 0) (hCN : 0 ≤ cN) (hFloorNonneg : 0 ≤ floor)
    {p : ℝ} (hp : 0 < p) (hpMax : p ≤ 1) :
    RandomizedClaim (partitionedBisectionAlgorithm M dec mm qr domain admitted matrixWork
      matrixWorkspace T hLit hN hT hadd hMatrix) :=
  (countedBisectionClaim M dec mm qr matrixWork matrixWorkspace T hLit
    (fun d hd => Nat.le_trans (Nat.le_succ 1) (hN d hd)) hT hadd hMatrix
    roundUnif roundGaussian hAcc hUnif hGaussian hUnifRange hGaussianRange
    hMuM hMuQ hMuM0 hMuQ0 hCN hFloorNonneg hp hpMax).ofSameProgram _ rfl

end NLAlib.SpectralBisection
