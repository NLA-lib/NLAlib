/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAdaptiveResources
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAdaptive

/-!
# Whole-program work and memory for adaptive Shah diagonalization

The public estimates account for the two searches, their result indices and the
solver run. The ceiling logarithms occur only in the analysis of the input requests.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.adaptiveScalar_resources` bounds the work
  and scratch of a returning scalar execution.
* `NLAlib.SpectralBisection.RelativeAutomatic.adaptiveDense_resources` gives the corresponding
  bound at the supplied kernel prices.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops SpectralSubdivision

/-- Embed scalar calls in the scalar, sample and index signature of the linked solver. -/
local instance adaptiveWorkScalarOps : Has ScalarOp ScalarOperation :=
  Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance

private theorem adaptiveScalar_to_exec {u : ℝ} (F : Arithmetic u) {n i j : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) {ε δ : ℝ}
    (hi : RequestCrossing F.machine ε i) (hj : RequestCrossing F.machine δ j)
    (one : F.machine.lit 1 = 1) {τ : Tape ℝ} {out}
    (ran : adaptiveScalar.Executes (interp F) resources (fun _ => .cell) τ ![n]
      (memory X ε δ) (some out)) :
    ∃ st, run F (2 * i) (2 * j) X ε δ τ = some st ∧
      out = st.addHistory (requestDriverCount i j) 2 := by
  have eq := ran.unique (adaptiveScalar_result F X hi hj one τ)
  cases hr : run F (2 * i) (2 * j) X ε δ τ with
  | none => simp [hr] at eq
  | some st => exact ⟨st, rfl, by simpa [hr] using eq⟩

private theorem adaptiveDense_to_exec {u : ℝ} (F : Arithmetic u) {n i j : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) {ε δ : ℝ}
    (hi : RequestCrossing F.machine ε i) (hj : RequestCrossing F.machine δ j)
    (one : F.machine.lit 1 = 1) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (w v : MatrixOp → List ℕ → ℕ) {τ : Tape ℝ} {out}
    (ran : adaptiveDense.Executes (denseInterp F.machine id (EntryCodec.pair ℝ) mm qr)
      (Dense.resources w v) (fun _ => .cell) τ ![n] (memory X ε δ) (some out)) :
    ∃ st, runDense F (2 * i) (2 * j) mm qr w v X ε δ τ = some st ∧
      out = st.addHistory (requestDriverCount i j) 2 := by
  have eq := ran.unique (adaptiveDense_result F X hi hj one mm qr w v τ)
  cases hr : runDense F (2 * i) (2 * j) mm qr w v X ε δ τ with
  | none => simp [hr] at eq
  | some st => exact ⟨st, rfl, by simpa [hr] using eq⟩

private theorem crossings_of_selection {u ε δ : ℝ} (F : Arithmetic u) (n : ℕ)
    (hε : 0 < ε) (hδ : 0 < δ)
    (prec : (32 * ((n + 4 * ⌈Real.logb 2 ε⁻¹⌉₊ + 4 * ⌈Real.logb 2 δ⁻¹⌉₊ + 16 : ℕ) : ℝ)
      + 10) * u ≤ 1 / 64) :
    ∃ i j, RequestCrossing F.machine ε i ∧ RequestCrossing F.machine δ j ∧
      (32 * ((n + 2 * i + 2 * j + 16 : ℕ) : ℝ) + 10) * u ≤ 1 / 64 := by
  have hu : u ≤ 1 / 4 := by
    have pos : 0 ≤ ((n + 4 * ⌈Real.logb 2 ε⁻¹⌉₊ + 4 * ⌈Real.logb 2 δ⁻¹⌉₊ + 16 : ℕ) : ℝ) := by
      positivity
    nlinarith [mul_nonneg pos F.nonnegative]
  obtain ⟨i, hi, early, hit, safe⟩ := request_search_stops F.accurate hu hε
  obtain ⟨j, hj, early', hit', safe'⟩ := request_search_stops F.accurate hu hδ
  refine ⟨i, j, ⟨early, hit, safe, hi⟩, ⟨early', hit', safe', hj⟩, le_trans ?_ prec⟩
  have h : n + 2 * i + 2 * j + 16 ≤
      n + 4 * ⌈Real.logb 2 ε⁻¹⌉₊ + 4 * ⌈Real.logb 2 δ⁻¹⌉₊ + 16 := by omega
  apply mul_le_mul_of_nonneg_right _ F.nonnegative
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num : (0 : ℝ) ≤ 32))
    (le_refl 10)

/-- All successful scalar executions satisfy an input-only work bound. The scratch bound
includes the request searches and the linked matrix routines. -/
theorem adaptiveScalar_resources {u : ℝ} (F : Arithmetic u) {n : ℕ} (hn : 2 ≤ n)
    (X : Matrix (Fin n) (Fin n) ℂ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (prec : (32 * ((n + 4 * ⌈Real.logb 2 ε⁻¹⌉₊ + 4 * ⌈Real.logb 2 δ⁻¹⌉₊ + 16 : ℕ) : ℝ)
      + 10) * u ≤ 1 / 64)
    (lit : IsExactNatLit id F.machine (max n 4)) {τ : Tape ℝ} {out}
    (ran : adaptiveScalar.Executes (interp F) resources (fun _ => .cell) τ ![n]
      (memory X ε δ) (some out)) :
    let a := ⌈Real.logb 2 ε⁻¹⌉₊
    let b := ⌈Real.logb 2 δ⁻¹⌉₊
    let D := requestDepthCap n (4 * a)
    let C := requestStepCap n (4 * a) (4 * b)
    resources.work out.cost ≤ 58 + 26 * (a + b) + driverOverhead n (4 * a) (4 * b) +
        1020000 * (n + 1)^3 * (D + 1) * (C + 1) ∧
      out.peak ≤ sharedScratch n (4 * a) + 286 * n^2 + 315 := by
  obtain ⟨i, j, hi, hj, sel⟩ := crossings_of_selection F n hε hδ prec
  have one : F.machine.lit 1 = 1 := by simpa using lit 1 (by omega)
  obtain ⟨st, hst, rfl⟩ := adaptiveScalar_to_exec F X hi hj one ran
  have ci := hi.rounds
  have cj := hj.rounds
  have bound := scalar_search_resources F hn X hi.admits hj.admits hδ1
    (A := 4 * ⌈Real.logb 2 ε⁻¹⌉₊) (B := 4 * ⌈Real.logb 2 δ⁻¹⌉₊) (by omega) (by omega)
    sel lit hst (requestDriverCount i j) 2
  have charge : resources.work (requestDriverCount i j) = 58 + 13 * (i + j) :=
    requestSetup_work resources i j (fun _ _ => rfl) rfl (fun _ => rfl)
  dsimp only at bound ⊢
  rw [charge] at bound
  exact ⟨bound.1.trans (by omega), bound.2.trans (max_le (by omega) le_rfl)⟩

/-- All successful supplied-kernel executions satisfy an input-only work and scratch bound.
The kernel workspace envelope covers a single call at order at most the input order. -/
theorem adaptiveDense_resources {u : ℝ} (F : Arithmetic u) {n : ℕ} (hn : 2 ≤ n)
    (X : Matrix (Fin n) (Fin n) ℂ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (prec : (32 * ((n + 4 * ⌈Real.logb 2 ε⁻¹⌉₊ + 4 * ⌈Real.logb 2 δ⁻¹⌉₊ + 16 : ℕ) : ℝ)
      + 10) * u ≤ 1 / 64)
    (lit : IsExactNatLit id F.machine (max n 4))
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (w v : MatrixOp → List ℕ → ℕ)
    (T : ℕ → ℕ) (mono : Monotone T) (add : ∀ i j, T i + T j ≤ T (i + j))
    (price : ∀ o ds, w o ds ≤ T (ds.foldr max 0)) {τ : Tape ℝ} {out}
    (ran : adaptiveDense.Executes (denseInterp F.machine id (EntryCodec.pair ℝ) mm qr)
      (Dense.resources w v) (fun _ => .cell) τ ![n] (memory X ε δ) (some out)) :
    let a := ⌈Real.logb 2 ε⁻¹⌉₊
    let b := ⌈Real.logb 2 δ⁻¹⌉₊
    let D := requestDepthCap n (4 * a)
    let C := requestStepCap n (4 * a) (4 * b)
    (Dense.resources w v).work out.cost ≤ 58 + 26 * (a + b) +
      (driverOverhead n (4 * a) (4 * b) +
        (1000000 * (D + 1) * (C + 1) * (n + 1)^2 + (D + 1) * (2 * C + 11) * T n)) ∧
      out.peak ≤ sharedScratch n (4 * a) + 260 * n^2 + 177 + MatrixOp.workspaceEnvelope v n := by
  obtain ⟨i, j, hi, hj, sel⟩ := crossings_of_selection F n hε hδ prec
  have one : F.machine.lit 1 = 1 := by simpa using lit 1 (by omega)
  obtain ⟨st, hst, rfl⟩ := adaptiveDense_to_exec F X hi hj one mm qr w v ran
  have ci := hi.rounds
  have cj := hj.rounds
  have bound := kernel_search_resources F hn X hi.admits hj.admits hδ1
    (A := 4 * ⌈Real.logb 2 ε⁻¹⌉₊) (B := 4 * ⌈Real.logb 2 δ⁻¹⌉₊) (by omega) (by omega)
    sel lit mm qr w v T mono add price hst (requestDriverCount i j) 2
  have charge : (Dense.resources w v).work (requestDriverCount i j) = 58 + 13 * (i + j) :=
    requestSetup_work _ i j (fun _ _ => rfl) rfl (fun _ => rfl)
  dsimp only at bound ⊢
  rw [charge] at bound
  exact ⟨bound.1.trans (by omega), bound.2.trans (max_le (by omega) le_rfl)⟩

end NLAlib.SpectralBisection.RelativeAutomatic
