/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticScalarPartitionWork
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticPartitionWork
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticMemory
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticSearchAccounting
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticSearchFrame

/-!
# Resource bounds for bisection at computed request capacities

The solver uses the indices returned by the two searches. The work and scratch envelopes
below can be evaluated at any proved upper bounds on those indices. The search instructions
themselves are charged separately.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.scalarWorkEnvelope_mono` and
  `NLAlib.SpectralBisection.RelativeAutomatic.kernelWorkEnvelope_mono` transfer the
  two partition-aware work estimates to upper bounds on both request capacities.
* `NLAlib.SpectralBisection.RelativeAutomatic.sharedScratch_mono` transfers the
  capacity-dependent part of the peak memory estimate.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic

/-- Increasing either request capacity preserves the scalar-linked work envelope. -/
theorem scalarWorkEnvelope_mono (n : ℕ) {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
    driverOverhead n a b +
        1020000 * (n + 1)^3 * (requestDepthCap n a + 1) * (requestStepCap n a b + 1) ≤
      driverOverhead n A B +
        1020000 * (n + 1)^3 * (requestDepthCap n A + 1) * (requestStepCap n A B + 1) := by
  unfold driverOverhead requestDepthCap requestStepCap
  gcongr

/-- Increasing either request capacity preserves the supplied-kernel work envelope at
the same price bound for the largest matrix order. -/
theorem kernelWorkEnvelope_mono (n price : ℕ) {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
    let bound (x y : ℕ) := driverOverhead n x y +
      (1000000 * (requestDepthCap n x + 1) * (requestStepCap n x y + 1) * (n + 1)^2 +
       (requestDepthCap n x + 1) * (2 * requestStepCap n x y + 11) * price)
    bound a b ≤ bound A B := by
  dsimp only
  unfold driverOverhead requestDepthCap requestStepCap
  gcongr

/-- The common scratch reservation is monotone in the tolerance capacity. -/
theorem sharedScratch_mono (n : ℕ) : Monotone (sharedScratch n) := by
  intro a A ha
  unfold sharedScratch
  gcongr

open Ops

/-- One successful request search pays for setup and teardown, one comparison per
round, one final comparison and one scalar addition per completed round. -/
theorem requestSearch_work {Op Tst : Type} [Has ScalarOp Op] [Has CmpTst Tst]
    (R : ResourceModel Op Tst) (j : ℕ)
    (hc : ∀ k ds, R.coreWork k ds = 1) (hq : R.queryWork (Has.inj CmpTst.lt) [] = 1)
    (hs : ∀ o : ScalarOp, R.operationWork (Has.inj o) [] = 1) :
    R.work (requestSearchCount j) = 20 + 13 * j := by
  simp [requestSearchCount, requestInitCharge, requestSetupCharge, requestRoundCharge,
    requestTestCharge,
    requestAddressCharge, requestAddCharge, Reference.core, ResourceModel.work, Count.one,
    Count.test, Count.lift_single, hc, hq, hs, Nat.mul_comm]
  omega

/-- Charge the two search counters as dimensions and resolve the five original buffers. -/
theorem requestFrame_work {Op Tst : Type} (R : ResourceModel Op Tst)
    (hc : ∀ k ds, R.coreWork k ds = 1) :
    R.work requestFrameCost = 18 := by
  simp [requestFrameCost, requestDims, requestOperands, Reference.dimensions, Reference.operands,
    Reference.index, Reference.core, ResourceModel.work, Count.one, Count.lift_single, hc]

/-- Complete preprocessing price for two searches and the call frame in any of Shah's
unit-price scalar models. The completed round counts refer to the two stored requests. -/
theorem requestSetup_work {Op Tst : Type} [Has ScalarOp Op] [Has CmpTst Tst]
    (R : ResourceModel Op Tst) (i j : ℕ)
    (hc : ∀ k ds, R.coreWork k ds = 1) (hq : R.queryWork (Has.inj CmpTst.lt) [] = 1)
    (hs : ∀ o : ScalarOp, R.operationWork (Has.inj o) [] = 1) :
    R.work (requestSearchCount i + requestSearchCount j + requestFrameCost) =
      58 + 13 * (i + j) := by
  simp only [map_add, requestSearch_work R _ hc hq hs, requestFrame_work R hc]
  omega

/-- Compose a scalar solve with an earlier counted search whose scratch has been released.
The two work counts add, and the two scratch peaks combine by maximum. -/
theorem scalar_search_resources {u : ℝ} (F : Arithmetic u) {n a b A B : ℕ} (hn : 2 ≤ n)
    (X : Matrix (Fin n) (Fin n) ℂ) {ε δ : ℝ}
    (hε : ((2 : ℝ) ^ a)⁻¹ ≤ ε) (hδ : ((2 : ℝ) ^ b)⁻¹ ≤ δ) (hδ1 : δ ≤ 1)
    (ha : a ≤ A) (hb : b ≤ B)
    (prec : (32 * ((n + a + b + 16 : ℕ) : ℝ) + 10) * u ≤ 1 / 64)
    (lit : IsExactNatLit id F.machine (max n 4)) {τ : Tape ℝ} {st}
    (hr : run F a b X ε δ τ = some st) (setup : Count _ _) (peak : ℕ) :
    let result := st.addHistory setup peak
    resources.work result.cost ≤ resources.work setup + driverOverhead n A B +
        1020000 * (n + 1)^3 * (requestDepthCap n A + 1) * (requestStepCap n A B + 1) ∧
      result.peak ≤ max peak (sharedScratch n A + 286 * n^2 + 315) := by
  have hw := (run_partition_work F hn X hε hδ hδ1 prec lit hr).trans
    (scalarWorkEnvelope_mono n ha hb)
  have hm := (run_peak_le hr).trans (Nat.add_le_add_right
    (Nat.add_le_add_right (sharedScratch_mono n ha) _) _)
  dsimp only [St.addHistory]
  rw [map_add, Nat.add_assoc]
  exact ⟨Nat.add_le_add_left hw _, max_le_max_left _ hm⟩

/-- Compose a supplied-kernel solve with a released search prefix. The work bound uses
the common price envelope at the original order, and the peak includes kernel scratch. -/
theorem kernel_search_resources {u : ℝ} (F : Arithmetic u) {n a b A B : ℕ} (hn : 2 ≤ n)
    (X : Matrix (Fin n) (Fin n) ℂ) {ε δ : ℝ}
    (hε : ((2 : ℝ) ^ a)⁻¹ ≤ ε) (hδ : ((2 : ℝ) ^ b)⁻¹ ≤ δ) (hδ1 : δ ≤ 1)
    (ha : a ≤ A) (hb : b ≤ B)
    (prec : (32 * ((n + a + b + 16 : ℕ) : ℝ) + 10) * u ≤ 1 / 64)
    (lit : IsExactNatLit id F.machine (max n 4))
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (w v : MatrixOp → List ℕ → ℕ) (T : ℕ → ℕ) (mono : Monotone T)
    (add : ∀ i j, T i + T j ≤ T (i + j)) (price : ∀ o ds, w o ds ≤ T (ds.foldr max 0))
    {τ : Tape ℝ} {st} (hr : runDense F a b mm qr w v X ε δ τ = some st)
    (setup : Count _ _) (peak : ℕ) :
    let result := st.addHistory setup peak
    let D := requestDepthCap n A
    let C := requestStepCap n A B
    (Dense.resources w v).work result.cost ≤ (Dense.resources w v).work setup +
        (driverOverhead n A B + (1000000 * (D+1) * (C+1) * (n+1)^2 + (D+1)*(2*C+11)*T n)) ∧
      result.peak ≤ max peak (sharedScratch n A + 260*n^2 + 177 + MatrixOp.workspaceEnvelope v n) :=
  by
  have hw := (runDense_partition_work F X lit hn hε hδ hδ1 prec mm qr w v T mono add price hr).trans
    (kernelWorkEnvelope_mono n (T n) ha hb)
  have hm := (runDense_peak_le hr).trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (sharedScratch_mono n ha) _) _) _)
  dsimp only [St.addHistory]
  rw [map_add]
  exact ⟨Nat.add_le_add_left hw _, max_le_max_left _ hm⟩

end NLAlib.SpectralBisection.RelativeAutomatic
