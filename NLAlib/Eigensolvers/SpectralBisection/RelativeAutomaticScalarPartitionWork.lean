/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.CachedSquare
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticCappedEntry
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticCompositionWork
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticLinkedWorkBound
public import NLAlib.Eigensolvers.SpectralSubdivision.GivensQRVerified
public import NLAlib.Eigensolvers.SpectralSubdivision.PackedMultiplyVerified

/-!
# End-to-end partition-aware scalar work for Shah's automatically scaled solver

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.run_partition_work` bounds the total work of
  the complete scalar driver using the block dimensions encountered by its inner solver.
-/
@[expose] public section

namespace NLAlib.SpectralBisection.RelativeAutomatic

open Ops SpectralSubdivision

/-- Total work of the complete scalar program, including norm evaluation, request selection,
both scaling passes, all recursive calls and their expanded kernels. -/
theorem run_partition_work {u : ℝ} (F : Arithmetic u) {n a b : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) {δ p : ℝ}
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1)
    (prec : (32 * ((n + a + b + 16 : ℕ) : ℝ) + 10) * u ≤ 1 / 64)
    (lit : IsExactNatLit id F.machine (max n 4)) {τ : Tape ℝ} {st}
    (runOk : run F a b A δ p τ = some st) :
    resources.work st.cost ≤ driverOverhead n a b +
      1020000 * (n + 1)^3 * (requestDepthCap n a + 1) * (requestStepCap n a b + 1) := by
  obtain ⟨k, bound, cost⟩ := run_work_decomposition runOk
  apply cost.trans
  apply Nat.add_le_add_left
  let I := (interp F).link scalarTable
  cases entry : Composition.denseContext.firstEntry I τ (Program.environment (b := 5) ![n, a, b])
      (memory A δ p) with
  | none =>
    rw [entry] at bound
    exact bound.le.trans (Nat.zero_le _)
  | some e =>
    obtain ⟨ρ, m⟩ := e
    rw [entry] at bound
    obtain ⟨x, y, mem, consistent, inner, rfl⟩ := bound
    obtain ⟨hS, hL, hC, hQ, hSample⟩ := scalar_link_laws F
    have one : F.machine.lit 1 = 1 := by simpa using lit 1 (by omega)
    let inst : Has ScalarOp ScalarOperation :=
      Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance
    have scalarLaw : IsScalar F.machine (interp F) := fun op => hS op
    have cmpLaw : IsCmp id (interp F) := hC
    have hMM := SpectralSubdivision.linked_isMatrixMul scalarLaw
    let _ := SpectralSubdivision.linked_hasCachedSquare_of_isMatrixMul scalarLaw F.accurate hMM
    have qr := FullQR.linked_isMatrixQR scalarLaw cmpLaw F.accurate.zero one
    obtain ⟨L, c, B, ε, β, frame, depth, steps, live, mat, pars⟩ :=
      firstEntry_capped F hS hC hL hQ A lit hn hδ hp hp1 prec entry
    subst ρ
    rw [← mem] at live mat pars
    have h := solve_scalar_work_le F.machine (packedProductMap F.machine)
      (GivensQR.wordMap F.machine) 1 ε β B
      hS hL hC hMM qr hQ hSample consistent lit live mat pars inner
    exact (Nat.sub_le_iff_le_add.mpr (h.trans_eq (Nat.add_comm ..))).trans (by gcongr)

end NLAlib.SpectralBisection.RelativeAutomatic
