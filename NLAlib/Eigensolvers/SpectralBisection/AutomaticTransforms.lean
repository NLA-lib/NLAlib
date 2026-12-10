/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.AutomaticProgram

/-!
# Entrywise transformations of the automatic bisection program

## Main results

* `NLAlib.SpectralBisection.parameterMapWithWord_writes` gives the in-place
  semantics of dividing the loaded matrix and multiplying the returned eigenvalues.
* `NLAlib.SpectralBisection.automaticResult_of_stored` reads the two reported blocks.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops

/-- Applying the scalar loading function to each packed word gives the packed loaded matrix.
[Shah2024, Section 4] -/
theorem matrixWords_load {n : ℕ} (round : ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixWords (FrobeniusScaling.load round A) = (matrixWords A).map round := by
  simp only [matrixWords, EntryCodec.packFinMatrix, List.map_ofFn]
  congr 1
  funext q
  let z := (finProdFinEquiv.symm q).2
  change EntryCodec.words (EntryCodec.pair ℝ) _ z =
    round (EntryCodec.words (EntryCodec.pair ℝ) _ z)
  by_cases h : z = 0 <;> simp [EntryCodec.pair, h, FrobeniusScaling.load]

/-- The fixed scalar is read before each update, so the result is the entrywise binary
function on the original vector and the scalar, in the indicated operand order. -/
theorem parameterMapWithWord_writes {Op Tst : Type} [Has ParameterOp Op]
    {f : ParameterBinary} {g : ℝ → ℝ → ℝ} {I : Interp Op Tst ℝ}
    (hI : I.IsFn .total (Has.inj (ParameterOp.binary f))
      (.bin fun u v => some (g u v)) AnyOperands)
    {τ : Tape ℝ} {m : Mem ℝ} {n : ℕ} {x scalar : ℕ × ℕ}
    {v : ℕ → ℝ} {s : ℝ} (wordFirst : Bool)
    (hxs : x.1 ≠ scalar.1) (hx : m.store.HoldsVec x.1 x.2 n v)
    (hs : m.store.get scalar.1 scalar.2 = some s) (hr : x.2 + n ≤ m.store.len x.1) :
    Writes .total I τ (parameterMapWithWord f wordFirst) (Env.frame [n] [x, scalar])
      (Store.inBlock x.1 x.2 n)
      (fun m' => m'.store.HoldsVec x.1 x.2 n
        (fun i => if wordFirst then g s (v i) else g (v i) s) ∧ m'.pos = m.pos) m := by
  have readRound (i : ℕ) (hi : i < n) (m' : Mem ℝ)
      (hfr : m.store.EqOff (Store.inBlock x.1 x.2 i) m'.store) :
      m'.store.get x.1 (x.2 + i) = some (v i) ∧
      m'.store.get scalar.1 scalar.2 = some s ∧ x.2 + i < m'.store.len x.1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hfr.get_eq ?_]
      · exact hx i hi
      · rintro ⟨_, _, hb⟩
        omega
    · rw [hfr.get_eq ?_]
      · exact hs
      · exact fun h => hxs h.1.symm
    · rw [hfr.len_eq]
      omega
  cases wordFirst
  · simp only [parameterMapWithWord, Bool.false_eq_true, ↓reduceIte]
    refine writes_fill rfl _ (fun _ => m.pos) rfl fun i hi m' hfr _ hp => ?_
    obtain ⟨hvi, hsi, hri⟩ := readRound i hi m' hfr
    refine wp_call_bin hI rfl rfl rfl trivial hvi hsi rfl hri ?_
    exact ⟨(Store.EqOff.refl _ _).upd ⟨rfl, le_rfl, by omega⟩ _,
      Store.get_upd_self hri _, hp⟩
  · simp only [parameterMapWithWord, ↓reduceIte]
    refine writes_fill rfl _ (fun _ => m.pos) rfl fun i hi m' hfr _ hp => ?_
    obtain ⟨hvi, hsi, hri⟩ := readRound i hi m' hfr
    refine wp_call_bin hI rfl rfl rfl trivial hsi hvi rfl hri ?_
    exact ⟨(Store.EqOff.refl _ _).upd ⟨rfl, le_rfl, by omega⟩ _,
      Store.get_upd_self hri _, hp⟩

/-- Entrywise division by the scale in the Ops driver packs the normalized matrix.
[Shah2024, Section 4] -/
theorem matrixWords_normalized {n : ℕ} (scale : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixWords (FrobeniusScaling.normalized scale A) =
      (matrixWords A).map (· / scale) := by
  simp only [matrixWords, EntryCodec.packFinMatrix, List.map_ofFn]
  congr 1
  funext q
  let z := (finProdFinEquiv.symm q).2
  change EntryCodec.words (EntryCodec.pair ℝ) _ z =
    (EntryCodec.words (EntryCodec.pair ℝ) _ z) / scale
  have h (i j : Fin n) : FrobeniusScaling.normalized scale A i j =
      ((scale⁻¹ : ℝ) : ℂ) * A i j := by
    rw [Complex.ofReal_inv]
    rfl
  have hinv : scale * (scale⁻¹ * scale⁻¹) = scale⁻¹ := by
    by_cases hs : scale = 0
    · simp [hs]
    · field_simp
  by_cases hz : z = 0 <;> simp [EntryCodec.pair, hz, h, Complex.mul_re, Complex.mul_im,
    div_eq_mul_inv, mul_comm, hinv]

/-- Read the reported packed basis and eigenvalue vector of the automatic solver. -/
noncomputable def automaticResult (n : ℕ) (m : Mem ℝ) :
    Option (Matrix (Fin n) (Fin n) ℂ × (Fin n → ℝ)) := do
  let q ← m.store.readBlock 3 0 (2 * (n * n))
  let e ← m.store.readBlock 4 0 n
  return (matrixOfWords n q, fun i => e[i.val]?.getD 0)

/-- The result observation decodes the basis and the entries written by the solve. -/
theorem automaticResult_of_stored {n : ℕ} {m : Mem ℝ}
    {q : Matrix (Fin n) (Fin n) (ℝ × ℝ)} {e : Fin n → ℝ}
    (hq : m.store.readBlock 3 0 (2 * (n * n)) = some ((EntryCodec.pair ℝ).packFinMatrix q))
    (he : m.store.readBlock 4 0 n = some (List.ofFn e)) :
    automaticResult n m = some (decodeMatrix id q, e) := by
  unfold automaticResult
  rw [hq, he]
  change some (matrixOfWords n ((EntryCodec.pair ℝ).packFinMatrix q), _) = _
  simp only [matrixOfWords, EntryCodec.matrix_packFinMatrix]
  congr 2
  funext i
  simp [i.isLt]


/-- The parameter operations extend the dense machine while preserving all its numerical
and sampling contracts. -/
theorem automaticInterp_denseLaws (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ))
    (qr : QRMap (ℝ × ℝ)) (round : ℝ → ℝ) (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (hS : IsScalar M I) (hL : DimensionLiterals M I) (hC : IsCmp id I)
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm I)
    (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr I)
    (hQ : IndexQueries id I) (hSample : IsSample I) :
    IsScalar M (automaticInterp I round) ∧ DimensionLiterals M (automaticInterp I round) ∧
      IsCmp id (automaticInterp I round) ∧
      IsMatrixMul (EntryCodec.pair ℝ) mm (automaticInterp I round) ∧
      IsMatrixQR (EntryCodec.pair ℝ) qr (automaticInterp I round) ∧
      IndexQueries id (automaticInterp I round) ∧ IsSample (automaticInterp I round) := by
  exact ⟨hS, ⟨hL.index, hL.scalar⟩, hC, hMM, hQR, ⟨hQ.unsigned, hQ.scalar⟩, hSample⟩

end NLAlib.SpectralBisection
