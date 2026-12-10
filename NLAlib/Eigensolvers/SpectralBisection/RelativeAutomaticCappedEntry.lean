/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticEntry
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticLogCaps

/-!
# The capped solver frame of an automatic spectral bisection run

The request program writes the two index words and the three parameters consumed by
the recursive solve. At the first entry, all four solver buffers are live.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.firstEntry_capped` identifies the framed solve,
  its actual stored inputs and the logarithmic bounds on both index parameters.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops

/-- Reaching the inner solve provides its live input and output buffers, the normalized
matrix in pair-word layout, the three parameter words, and both logarithmic index bounds. -/
theorem firstEntry_capped {u : ℝ} (F : Arithmetic u) {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar F.machine I) (hC : IsCmp id I) (hL : DimensionLiterals F.machine I)
    (hQ : IndexQueries id I) {n a b : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (lit : IsExactNatLit id F.machine (max n 4)) (hn : 2 ≤ n) {δ p : ℝ}
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1)
    (prec : (32 * ((n + a + b + 16 : ℕ) : ℝ) + 10) * u ≤ 1 / 64)
    {τ : Tape ℝ} {ρ : Env} {entry : Mem ℝ}
    (hit : Composition.denseContext.firstEntry I τ (Program.environment (b := 5) ![n, a, b])
      (memory A δ p) = some (ρ, entry)) :
    ∃ (L c : ℕ) (B : Matrix (Fin n) (Fin n) (ℝ × ℝ)) (ε β : ℝ),
      ρ = Env.frame [n, L, c] [(7, 0), (8, 0), (3, 0), (4, 0)] ∧ L ≤ requestDepthCap n a ∧
      c ≤ requestStepCap n a b ∧ entry.Live [(7, 0), (8, 0), (3, 0), (4, 0)] ∧
      entry.store.readBlock 7 0 (2 * (n * n)) = some ((EntryCodec.pair ℝ).packFinMatrix B) ∧
      entry.store.readBlock 8 0 3 = some [1, ε, β] := by
  obtain ⟨w, ε, β, l, c, run, rad, he, hb, hl, hc, fits, -, -⟩ :=
    parameters F.accurate F.nonnegative lit hn hδ hp hp1 prec
  have writes : ScheduleWrites I n a b δ p ε β l c := fun _ _ len hδ' hp' hpar hlim =>
    Request.schedule_writes hS hC hL run rad he hb hl hc len hδ' hp' hpar hlim
  obtain ⟨frame, B, length, mat, par⟩ := firstEntry_inputs hS hC hQ A writes fits hit
  obtain ⟨ld, cs⟩ :=
    index_logCaps_of_compute F.accurate F.nonnegative hn hδ hp hp1 prec run hl hc
  exact ⟨_, _, B.map (fun z => (z.re, z.im)), ε, β, frame, ld, cs,
    by simp [Mem.Live, length], mat, par⟩

end NLAlib.SpectralBisection.RelativeAutomatic
