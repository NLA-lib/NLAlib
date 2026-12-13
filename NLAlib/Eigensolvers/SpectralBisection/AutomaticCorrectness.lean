/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.AutomaticBranches
public import NLAlib.Eigensolvers.SpectralBisection.AutomaticPrelude
public import NLAlib.Eigensolvers.SpectralBisection.SuppliedRadiusExecution

/-!
# Numerical result of the counted automatic spectral bisection program

## Main results

* `NLAlib.SpectralBisection.AutomaticProfile.run_eq_scheduled` identifies the result read from
  the counted program with the scheduled driver on every admissible input and tape.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops

private theorem automaticMatrix_input {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (δ : ℚ) (p : ℝ) :
    HoldsMatrix (0, 0) A (automaticMemory A δ p).store := by
  apply Store.readBlock_eq_some_iff.mpr
  refine ⟨length_matrixWords _, fun j hj => ?_⟩
  simp [automaticMemory, Store.get, hj]

private theorem automaticSchedule_blocks {n : ℕ} {δ : ℚ} {p : ℝ} {round : ℝ → ℝ} {t : Mem ℝ}
    (h : ∀ z ∈ scheduleOutputs, t.store.cellFn z = some (scheduleWord n δ p round z))
    (hn : 0 < n) (hp : 0 < p) (hp1 : p ≤ 1) :
    let s := relativeBisectionSchedule n δ p round
    t.store.readBlock 5 0 3 = some [1, bisectionTolerance n δ, s.beta] ∧
    t.store.get 6 0 = some (s.depth : ℝ) ∧ t.store.get 6 1 = some (⌈s.steps⌉₊ : ℝ) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := scheduleWord_parameters n δ p round hn hp hp1
  have Z (j : ℕ) (hj : (5, j) ∈ scheduleOutputs) := h (5, j) hj
  have S (j : ℕ) (hj : (6, j) ∈ scheduleOutputs) := h (6, j) hj
  refine ⟨?_, (S 0 (by decide)).trans (congrArg some h3),
    (S 1 (by decide)).trans (congrArg some h4)⟩
  have z0 := (Z 0 (by decide)).trans (congrArg some h0)
  have z1 := (Z 1 (by decide)).trans (congrArg some h1)
  have z2 := (Z 2 (by decide)).trans (congrArg some h2)
  change t.store.get 5 0 = _ at z0
  change t.store.get 5 1 = _ at z1
  change t.store.get 5 2 = _ at z2
  simp [Store.readBlock, z0, z1, z2]


/-- Extending the dense interpreter with setup operations preserves its square cache. -/
private instance {mm : MatMulMap (ℝ × ℝ)} {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ}
    [h : Sign.HasCachedSquare mm I] (round : ℝ → ℝ) :
    Sign.HasCachedSquare mm (automaticInterp I round) where
  exists_square := h.exists_square

/-- The complete counted program, including scratch setup and cleanup, writes the same result
as the mathematical automatic driver on the same tape. -/
theorem AutomaticProfile.writes_scheduled (F : AutomaticProfile) (M : Machine ℝ)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (round : ℝ → ℝ) {n : ℕ} (A : StoredMatrix round n) (δ : ℚ) (p : ℝ) (τ : Tape ℝ)
    (hS : IsScalar M I) (hL : DimensionLiterals M I) (hC : IsCmp id I)
    [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm I) (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr I)
    (hQ : IndexQueries id I) (hSample : IsSample I) (hLit : IsExactNatLit id M (max n 4))
    (hn : 0 < n) (hp : 0 < p) (hpMax : p ≤ 1)
    (hlCap : (relativeBisectionSchedule n δ p round).depth ≤ n + F.accuracyExponent + 20)
    (hcCap : ⌈(relativeBisectionSchedule n δ p round).steps⌉₊ ≤
      8 * F.accuracyExponent + 16 * n + 4 * F.failureExponent + 200) :
    Writes .total (automaticInterp I round) τ automaticDenseProgram.body
      (Program.environment (b := 5) (F.dims n)) (Fp.above 3)
      (fun ν => automaticResult n ν = scheduledRelativeBisection I
        (Dense.resources F.matrixWork F.matrixSpace) τ round A.decode δ p)
      (automaticMemory A.decode δ p) := by
  classical
  let sched := relativeBisectionSchedule n δ p round
  obtain ⟨os, ol, oc, om, oq, oi, ot⟩ :=
    automaticInterp_denseLaws M mm qr round I hS hL hC hMM hQR hQ hSample
  have pc := automaticInterp_parameterContracts I round
  apply automatic_allocs_writes (a := F.accuracyExponent) (b := F.failureExponent) rfl
  intro store hlen h5 h6 h7 h8 h9 hb
  apply automaticPrelude_writes os hS pc ol.scalar (hexact := hLit n (le_max_left _ _))
    (m := ⟨store, 0⟩) hlen ((automaticMatrix_input A.decode δ p).of_below hb (by decide))
    (hb.get_of (by decide : 1 < 5) (by rfl : (automaticMemory A.decode δ p).store.get 1 0 = _))
    (hb.get_of (by decide : 2 < 5) (by rfl : (automaticMemory A.decode δ p).store.get 2 0 = _))
    (by simp [h5]) (by simp [h6]) (by simp [h7])
    (by simp [h8]) (by simp [h9])
  intro t α hpos hlen' hlens hwords hB hs hscale
  rw [← A.load_decode] at hB hscale
  have hq : 2 * (n * n) ≤ t.store.len 3 := by
    rw [hlens, (hb 3 (by decide)).1]
    simp [automaticMemory, Store.len]
  have he : n ≤ t.store.len 4 := by
    rw [hlens, (hb 4 (by decide)).1]
    simp [automaticMemory, Store.len]
  obtain ⟨par, depth, steps⟩ := automaticSchedule_blocks hwords hn hp hpMax
  refine writes_ite (ρ := automaticFrame n F.accuracyExponent F.failureExponent)
    (a := [(9, 0)]) rfl rfl (oc.test_isZero (x := (9, 0)) hs) ?_
  by_cases ha : α = 0
  · subst α
    simp only [id_eq, decide_true, ↓reduceIte]
    have h0 : M.lit 0 = 0 := by simpa using hLit 0 (by omega)
    have h1 : M.lit 1 = 1 := by simpa using hLit 1 (by omega)
    refine (automaticZero_writes (q := (3, 0)) (e := (4, 0)) os h0 h1
      rfl rfl rfl (by simp [Mem.Live, hlen']) (by simp [Mem.Live, hlen'])
      (by simpa) (by simpa) (by decide)).mono ?_ ?_
    · intro x j h
      rcases h with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> simp [Fp.above]
    · intro ν _ ⟨hQout, hdout, _⟩
      unfold scheduledRelativeBisection relativeBisection FrobeniusScaling.runScaled
      change ν.store.readBlock 3 0 _ = some (matrixWords _) at hQout
      simp [automaticResult, hQout, hdout, hscale, BisectionSchedule.dims]
      rfl
  · simp only [id_eq, ha, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnon := automaticNonzero_writes M mm qr pc os ol oc om oq oi ot
      (τ := τ) (a := F.accuracyExponent) (b := F.failureExponent)
      (FrobeniusScaling.load round A.decode) hLit (by omega) hB
      (by rw [hlens, h7]) par hs depth steps hlCap hcCap hq he
    apply hnon.mono
    · intro x j h
      rcases h with ⟨rfl, -, -⟩ | h
      · exact (by decide : 3 ≤ 7)
      · simp only [Fp.blocks_cons, Fp.blocks_nil, sup_bot_eq] at h
        rcases h with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> simp [Fp.above]
    · intro ν _ hout
      have hrun := bisectionWithRadius_eq_eigh M mm qr hS hL hC hMM hQR hQ hSample
        F.matrixWork F.matrixSpace (sched.dims n) τ
        (FrobeniusScaling.normalized α (FrobeniusScaling.load round A.decode))
        1 (bisectionTolerance n δ) sched.beta hLit
      unfold scheduledRelativeBisection relativeBisection
      change automaticResult n ν = FrobeniusScaling.runScaled (N := n) I round A.decode
        (1, 0) (fun C => bisectionWithRadius (sched.dims n) I
          (Dense.resources F.matrixWork F.matrixSpace) τ C 1 (bisectionTolerance n δ) sched.beta)
        (fun scale out => (out.1, fun i => scale * out.2 i))
      rw [FrobeniusScaling.runScaled_of_ne_zero hscale ha]
      erw [hrun]
      simpa [hpos, BisectionSchedule.dims, sched] using hout.1

/-- Reading the counted run gives the scheduled driver’s numerical result on the same tape. -/
theorem AutomaticProfile.run_eq_scheduled (F : AutomaticProfile) (M : Machine ℝ)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (round : ℝ → ℝ) {n : ℕ} (A : StoredMatrix round n) (δ : ℚ) (p : ℝ) (τ : Tape ℝ)
    (hS : IsScalar M I) (hL : DimensionLiterals M I) (hC : IsCmp id I)
    [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm I) (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr I)
    (hQ : IndexQueries id I) (hSample : IsSample I) (hLit : IsExactNatLit id M (max n 4))
    (hn : 0 < n) (hp : 0 < p) (hpMax : p ≤ 1)
    (hlCap : (relativeBisectionSchedule n δ p round).depth ≤ n + F.accuracyExponent + 20)
    (hcCap : ⌈(relativeBisectionSchedule n δ p round).steps⌉₊ ≤
      8 * F.accuracyExponent + 16 * n + 4 * F.failureExponent + 200) :
    ((F.run I round A δ p τ).bind fun st => automaticResult n st.mem) =
      scheduledRelativeBisection I (Dense.resources F.matrixWork F.matrixSpace)
        τ round A.decode δ p := by
  obtain ⟨out, hrun, _, hresult⟩ := wp_total_iff.mp
    (F.writes_scheduled M mm qr I round A δ p τ hS hL hC hMM hQR hQ hSample
      hLit hn hp hpMax hlCap hcCap)
  have h := exec_mem automaticDenseProgram (automaticInterp I round) F.resources
    (fun _ => .cell) τ (F.dims n) (automaticMemory A.decode δ p)
  have ht := automaticDenseProgram_wellTyped F.matrixWork F.matrixSpace F.parameterWork
    F.parameterSpace
  change automaticDenseProgram.wellTyped F.resources _ = true at ht
  have hl : (automaticMemory A.decode δ p).store.length = 5 := rfl
  simp only [Ops.run, ht, hl, and_self, if_true, hrun] at h
  change (F.run I round A δ p τ).map St.mem = some out at h
  cases hr : F.run I round A δ p τ with
  | none => simp [hr] at h
  | some st =>
    obtain rfl : st.mem = out := by simpa [hr] using h
    exact hresult

end NLAlib.SpectralBisection
