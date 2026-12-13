/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAdaptive
public import NLAlib.Ops.Profiles.AdaptiveCallSupport

/-!
# The zero-input return of adaptive spectral bisection

Both searches run on the original requests. A zero matrix then returns the identity basis
and zero eigenvalues with no random draw.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.adaptiveScalar_zero` gives the scalar result.
* `NLAlib.SpectralBisection.RelativeAutomatic.adaptiveDense_zero` allows supplied kernels.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops

/-- The full program, including the request searches, calls only standard sampled groups. -/
theorem adaptiveScalar_stdCalls :
    StdModel.checkAdaptiveCalls adaptiveScalar StdModel.CallGroups.sampled = true := rfl

/-- Every original operation actually charged by a successful return belongs to the standard
sampled scalar catalog, including both request searches and the scalar-linked solver. -/
theorem adaptiveScalar_callsSatisfy {u : ℝ} (F : Arithmetic u) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {ε δ : ℝ} {τ : Tape ℝ} {out}
    (ran : adaptiveScalar.Executes (interp F) resources (fun _ => .cell) τ ![n] (memory A ε δ)
      (some out)) : (Count.original out.cost).CallsSatisfy
        (fun o _ => StdModel.CallGroups.sampled.allows o = true) :=
  StdModel.callsSatisfy_of_adaptive_exec _ adaptiveScalar_stdCalls ran

private theorem crossing_of_norm {u x : ℝ} (F : Arithmetic u) {n : ℕ}
    (small : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2) (hx : 0 < x) :
    ∃ i, RequestCrossing F.machine x i := by
  have hu : u ≤ 1 / 4 := by nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) F.nonnegative]
  obtain ⟨i, bound, early, reaches, safe⟩ := request_search_stops F.accurate hu hx
  exact ⟨i, early, reaches, safe, bound⟩

/-- On a zero input and positive requests, the scalar program returns an exact identity
basis and zero eigenvalues on every tape, without consuming any draws. -/
theorem adaptiveScalar_zero {u : ℝ} (F : Arithmetic u) {n : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (τ : Tape ℝ) (one : F.machine.lit 1 = 1)
    (small : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2) :
    ∃ st, adaptiveScalar.Executes (interp F) resources (fun _ => .cell) τ ![n]
      (memory (0 : Matrix (Fin n) (Fin n) ℂ) ε δ) (some st) ∧
      automaticResult n st.mem = some (1, 0) ∧ st.mem.pos = 0 := by
  obtain ⟨i, hi⟩ := crossing_of_norm F small hε
  obtain ⟨j, hj⟩ := crossing_of_norm F small hδ
  obtain ⟨st, ran, res, pos⟩ := run_zero (n := n) (a := 2*i) (b := 2*j) F ε δ τ one small
  have ret := adaptiveScalar_result F (0 : Matrix (Fin n) (Fin n) ℂ) hi hj one τ
  rw [ran, Option.map_some] at ret
  exact ⟨_, ret, res, pos⟩

/-- On a zero matrix and positive requests, supplied kernels and their prices may be
arbitrary. The program returns the exact identity decomposition and consumes no draws. -/
theorem adaptiveDense_zero {u : ℝ} (F : Arithmetic u) {n : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (τ : Tape ℝ) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (w v : MatrixOp → List ℕ → ℕ) (one : F.machine.lit 1 = 1)
    (small : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2) :
    ∃ st, adaptiveDense.Executes (denseInterp F.machine id (EntryCodec.pair ℝ) mm qr)
      (Dense.resources w v) (fun _ => .cell) τ ![n] (memory (0 : Matrix (Fin n) (Fin n) ℂ) ε δ)
      (some st) ∧ automaticResult n st.mem = some (1, 0) ∧ st.mem.pos = 0 := by
  obtain ⟨i, hi⟩ := crossing_of_norm F small hε
  obtain ⟨j, hj⟩ := crossing_of_norm F small hδ
  obtain ⟨st, ran, res, pos⟩ :=
    runDense_zero (n := n) (a := 2*i) (b := 2*j) F ε δ τ mm qr w v one small
  have ret := adaptiveDense_result F (0 : Matrix (Fin n) (Fin n) ℂ) hi hj one mm qr w v τ
  rw [ran, Option.map_some] at ret
  exact ⟨_, ret, res, pos⟩

end NLAlib.SpectralBisection.RelativeAutomatic
