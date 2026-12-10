/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticCappedEntry
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticCompositionWork
public import NLAlib.Eigensolvers.SpectralBisection.SolverPricedWork

/-!
# Partition-aware work for automatic spectral bisection with supplied kernels

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.runDense_partition_work` charges the full
  driver and uses the sum of the active block sizes at each level to bound kernel work.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops NLAlib.SpectralBisection.RelativeAutomatic.Composition

/-- Work on a completed automatic run with a common dimension-dependent kernel price.
The depth and iteration factors use the precision request and the actual schedule. -/
theorem runDense_partition_work {u : ℝ} (F : Arithmetic u) {a b n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {δ p : ℝ}
    (lit : IsExactNatLit id F.machine (max n 4)) (hn : 2 ≤ n)
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1)
    (prec : (32 * ((n + a + b + 16 : ℕ) : ℝ) + 10) * u ≤ 1 / 64)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (w v : MatrixOp → List ℕ → ℕ) (T : ℕ → ℕ) (mono : Monotone T)
    (add : ∀ i j, T i + T j ≤ T (i + j)) (price : ∀ o ds, w o ds ≤ T (ds.foldr max 0))
    {τ : Tape ℝ} {st} (run : runDense F a b mm qr w v A δ p τ = some st) :
    let D := requestDepthCap n a
    let C := requestStepCap n a b
    (Dense.resources w v).work st.cost ≤ driverOverhead n a b +
      (1000000 * (D + 1) * (C + 1) * (n + 1) ^ 2 + (D + 1) * (2 * C + 11) * T n) := by
  dsimp only
  let I := denseInterp F.machine id (EntryCodec.pair ℝ) mm qr
  have ⟨hS, indexLit, hMM, hQR, samp, hC, index⟩ :=
    denseInterp_contracts F.machine id (EntryCodec.pair ℝ) mm qr
  have dims : DimensionLiterals F.machine I := ⟨indexLit,
    Interp.ofFns_isFn (Tst := ScalarIndex.Queries)
      (denseFunctions F.machine (EntryCodec.pair ℝ) mm qr) .total (.index .toScalar) AnyOperands⟩
  have queries : IndexQueries id I := ⟨index, index⟩
  obtain ⟨k, measured, work⟩ := runDense_work_decomposition run
  apply work.trans
  apply Nat.add_le_add_left
  cases hit : denseContext.firstEntry I τ (Program.environment (b := 5) ![n,a,b])
      (memory A δ p) with
  | none =>
    rw [hit] at measured
    exact (show k = 0 from measured) ▸ Nat.zero_le _
  | some pair =>
    obtain ⟨ρ, m⟩ := pair
    rw [hit] at measured
    obtain ⟨x, y, mem, cur, ran, count⟩ := measured
    obtain ⟨L, c, B, ε, β, rfl, hL, hc, live, mat, par⟩ :=
      firstEntry_capped F hS hC dims queries A lit hn hδ hp hp1 prec hit
    have bound := solve_pricedWork_le_of_exec F.machine id mm qr 1 ε β B hS dims hC hMM hQR
      queries samp lit live mat par T mono add w v price (Dense.resources w v) mem cur ran
    rw [count]
    apply Nat.le_trans (m := 1000000 * (L + 1) * (c + 1) * (n + 1) ^ 2 +
      (L + 1) * (2 * c + 11) * T n)
    · omega
    · gcongr

end NLAlib.SpectralBisection.RelativeAutomatic
