/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomatic
public import NLAlib.Eigensolvers.SpectralBisection.AutomaticTransforms
public import NLAlib.Eigensolvers.SpectralBisection.Solve

/-!
# Checked index conversion and the returned eigenpairs

The limits are the floors of the computed, nonnegative real words.
The solver and its output pass share a tape and a store.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.limitsFit_iff`
  characterizes when both bounded index reads succeed.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops

/-- The precise domain of the two index reads in the automatic driver's suffix. -/
def LimitsFit (n a b : ℕ) (depth steps : ℝ) : Prop :=
  0 ≤ depth ∧ ⌊depth⌋₊ ≤ n + a + 32 ∧ 0 ≤ steps ∧ ⌊steps⌋₊ ≤ 16*a + 32*n + 8*b + 512

/-- For nonnegative words the index guards are strict comparisons with the next integer.
Equality to the integer capacity is allowed. -/
theorem limitsFit_iff {n a b : ℕ} {l c : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) :
    LimitsFit n a b l c ↔ l < ((n + a + 32 + 1 : ℕ) : ℝ) ∧
      c < ((16*a + 32*n + 8*b + 512 + 1 : ℕ) : ℝ) := by
  simp only [LimitsFit, hl, hc, true_and, ← Nat.lt_succ_iff,
    Nat.floor_lt' (Nat.succ_ne_zero (n+a+32))]
  rw [Nat.floor_lt' (Nat.succ_ne_zero (16*a+32*n+8*b+512))]

/-- Under the local primitive contracts the actual suffix returns the basis of the
word-level bisection and the componentwise machine products with the stored scale. -/
theorem solveAndRescale_writes (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    {I : Interp DenseOp ScalarIndex.Queries ℝ} (hS : IsScalar M I)
    (hL : DimensionLiterals M I) (hC : IsCmp id I)
    [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm I) (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr I)
    (hQ : IndexQueries id I) (hSample : IsSample I) {n a b : ℕ} {m : Mem ℝ} {τ : Tape ℝ}
    (B : Matrix (Fin n) (Fin n) (ℝ × ℝ)) {radius ε β l c s : ℝ}
    (hLit : IsExactNatLit id M (max n 4)) (live : 9 < m.store.length)
    (mat : m.store.readBlock 7 0 (2 * (n * n)) = some ((EntryCodec.pair ℝ).packFinMatrix B))
    (par : m.store.readBlock 8 0 3 = some [radius, ε, β])
    (depth : m.store.get 9 0 = some l) (steps : m.store.get 9 1 = some c)
    (fits : LimitsFit n a b l c) (scale : m.store.get 6 0 = some s)
    (hq : 2 * (n * n) ≤ m.store.len 3) (he : n ≤ m.store.len 4) :
    let H := tapeMachine M id mm qr n m.pos τ
    let result := eigh H ⌊c⌋₊ ⌊l⌋₊ B radius ε β
      (eighSlotTree H n ⌊c⌋₊ radius β 0 0 ⟨n, B, radius, ε, ⌊l⌋₊⟩)
    Writes .total I τ solveAndRescale
      (Env.frame [n,a,b] [(7,0),(8,0),(9,0),(6,0),(3,0),(4,0)])
      (Fp.blocks [(3,0),(4,0)] [2 * (n * n),n])
      (fun ν => automaticResult n ν = some (decodeMatrix id result.1, fun i => M.mul (result.2 i) s)
        ∧ ν.pos = m.pos + (⌊l⌋₊ + 1) * levelSampleSize n) m := by
  dsimp only
  obtain ⟨hl, lcap, hc, ccap⟩ := fits
  unfold solveAndRescale
  apply writes_bindIdx (show Operand.evalList _ _ = some [(9,0)] from rfl) rfl
    (hQ.unsigned.index_eq depth hl) lcap
  apply writes_bindIdx (show Operand.evalList _ _ = some [(9,1)] from rfl) rfl
    (hQ.unsigned.index_eq steps hc) ccap
  have hw := allocatedSolve_writes M id mm qr radius ε β B (τ := τ)
    (L := ⌊l⌋₊) (fuel := ⌊c⌋₊) (a := (7,0)) (par := (8,0)) (u := (3,0)) (dv := (4,0))
    hS hL hC hMM hQR hQ hSample hLit (by simp [Mem.Live]; omega) mat par
    (by simpa [Mem.Room] using And.intro hq he) (Fp.disj_inBlock_of_ne (by decide))
  refine (hw.in_frame rfl rfl (by simp [Mem.Live]; omega)).seq_le le_rfl fun μ hfr h => ?_
  obtain ⟨pos, stored⟩ := h
  have hs : μ.store.get 6 0 = some s :=
    (hfr.get_eq (by simp [Fp.blocks, Store.inBlock])).trans scale
  have hv := stored.values_read
  simp only [Nat.mul_zero, Nat.add_zero] at hv
  have mult := scalarBroadcast_writes_readBlock (o := DenseOp.scalar .mul) (f := M.mul)
    (hS .mul) (τ := τ) (x := (4,0)) (a := (6,0)) (y := (4,0)) hv hs
    (by simpa [hfr.len_eq]) (Or.inr rfl) (Fp.disj_inBlock_of_ne (by decide))
  refine (mult.in_frame rfl rfl (by simp [Mem.Live, hfr.length_eq]; omega)).mono (by fp_sub) ?_
  intro ν hf ⟨tp, vals⟩
  refine ⟨automaticResult_of_stored ?_ ?_, tp.trans pos⟩
  · exact (hf.readBlock_eq (by simp [Store.inBlock])).trans (by simpa using stored.matrix_read)
  · simpa only [List.map_ofFn, Function.comp_def] using vals

end NLAlib.SpectralBisection.RelativeAutomatic
