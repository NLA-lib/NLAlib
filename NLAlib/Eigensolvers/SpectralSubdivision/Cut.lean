/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Shift
public import NLAlib.Eigensolvers.SpectralSubdivision.Projector
public import NLAlib.Eigensolvers.SpectralSubdivision.Rank
public import NLAlib.Eigensolvers.SpectralSubdivision.Range

/-!
# A spectral subdivision cut on the native tape

A cut executes the shifted matrix sign, accepts the rank from its trace, and, for an
interior rank, samples and factors the projector sketch. The two empty-side branches
retain the initialized identity and consume no sketch words.

## Main results

* `NLAlib.SpectralSubdivision.splitBlock_writes` identifies the basis, rank, status, and tape
  position of the actual cut with the word calculation.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

-- The positive-rank branch multiplies the projector by a fresh sketch and factors it.
private def sketchBasis : Stmt DenseOp (CmpTst ⊕ IdxTst) :=
  match splitBlock.splitAllocations.2 with
  | .seq _ (.seq _ (.seq _ (.seq _ (.ite _ _ _ (.seq _ (.bindIdx _ _ _ (.loop _ body))) _)))) =>
    body
  | _ => .abort

private theorem sketchBasis_writes {K : Type} [Inhabited K] {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {τ : Tape K} (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (hSample : IsSample I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    {n lo k axis c r b : ℕ} {s center bad z rank : ℕ × ℕ} {m : Mem K}
    (length : m.store.length = b + 2) (hzL : z.1 < b) (hcap : z.2 + 2 * (k * k) ≤ m.store.len z.1)
    (Ps : Matrix (Fin k) (Fin k) (K × K)) :
    let C := EntryCodec.pair K
    let Z := (qr (mm Ps (rangeSketchWords τ m.pos k r))).1
    m.store.readBlock (b + 1) 0 (2 * (k * k)) = some (C.packFinMatrix Ps) →
    Writes .total I τ sketchBasis
      ((Env.mk (Env.frame [n, lo, k, axis, c] [s, center, bad, z, rank]).idx
        [s.1, center.1, bad.1, z.1, rank.1, b, b + 1]).pushIdx r |>.pushIdx 0)
      (Store.inBlock z.1 z.2 (2 * (k * k))) (fun out => out.pos = m.pos + 2 * k * r ∧
        out.store.readBlock z.1 z.2 (2 * (k * k)) = some (C.packFinMatrix Z)) m := by
  intro C Z hword
  refine writes_allocs_preserving_post
    (lens := List.replicate 3 (.const 2 * .var 2 * .var 10)) (ns := [2*k*r,2*k*r,2*k*r])
    rfl (fun old ⟨pos,words⟩ => ⟨pos, (old.readBlock (by omega) _ _).trans words⟩) ?_
  intro st' hl' hcap' ha'
  have capG := hcap' 0 (by simp)
  have capB := hcap' 1 (by simp)
  have capR := hcap' 2 (by simp)
  change st'.length = m.store.length + 3 at hl'
  change st'.len m.store.length = 2*k*r at capG
  change st'.len (m.store.length+1) = 2*k*r at capB
  change st'.len (m.store.length+2) = 2*k*r at capR
  rw [length] at capB capR
  let g := (m.store.length, 0)
  have hlG : (Mem.mk st' m.pos).Live [g] := by simp [g, Mem.Live, hl']
  have hcG : (Mem.mk st' m.pos).Room [g] [2*k*r] := by simp [g, Mem.Room, capG]
  call (sampleRoutine_meets hSample Stream.gauss) [2*k*r] (g) as m₆ fr₆ hp₆ (G) hG
  obtain rfl := hG
  let sketch := rangeSketchWords τ m.pos k r
  have hgr : m₆.store.readBlock g.1 g.2 (r*k*C.width) = some (C.packFinMatrix sketch) := by
    have ha : (τ.window Stream.gauss m.pos (2*k*r)).length = r*k*C.width := by
      rw [Tape.length_window]; change _ = r*k*2; ring
    change _ = some (C.packFinMatrix (C.matrix k r (τ.window Stream.gauss m.pos (2*k*r))))
    rw [C.packFinMatrix_matrix _ _ _ ha, ← ha, Tape.length_window]
    simpa only [Tape.window_shift, Nat.add_zero] using hG
  have projectorLive : b+1 < m.store.length := by room
  have hps₀ := ha'.readBlock_of projectorLive hword
  change st'.EqOff (Store.inBlock m.store.length 0 (2*k*r) ⊔ ⊥) m₆.store at fr₆
  have hps := fr₆.readBlock_of hps₀ (fun _ _ h => h.elim (fun h => projectorLive.ne h.1) False.elim)
  have hw : r*k*C.width = 2*k*r := by change r*k*2 = _; ring
  have hwk : k*k*C.width = 2*(k*k) := Nat.mul_comm _ 2
  refine (writes_matrixMul_packFinMatrix C mm hMM Ps sketch
    (x := (b+1,0)) (y := g) (z := (m.store.length+1,0)) rfl rfl rfl (by room [g])
    (by simpa only [hwk] using hps) hgr (by room [hw])).seq_le (by fp_sub) ?_
  intro m₇ fr₇ ⟨hp₇, hprod⟩
  refine (writes_matrixQR_packFinMatrix C qr hQR (mm Ps sketch)
    (x := (m.store.length+1,0)) (q := z) (z := (m.store.length+2,0)) rfl rfl rfl (by room)
    hprod (by disjoint) (by room [hwk]) (by room [hw])).mono ?_ ?_
  · have hwidth : k*k*C.width = 2*(k*k) := Nat.mul_comm _ 2
    rw [hwidth]; fp_sub
  · intro out _ ⟨pos,word,_⟩
    exact ⟨pos.trans (hp₇.trans hp₆), by simpa only [Z,sketch,C,Nat.mul_comm] using word⟩

/-- Execution of one native cut with a successful word-level Newton sequence and the
unique trace rank. The returned basis on an interior split is exactly the full QR of the
product with the fresh sketch at the incoming tape position. Endpoint ranks return the
identity basis without sampling. -/
theorem splitBlock_writes {K : Type} [Inhabited K] {M : Machine K} {dec : K → ℝ}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K}
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (solve : RightUpperSolve K (K × K))
    (hS : IsScalar M I) (hCmp : IsCmp dec I) (hL : IsIndexLit M I)
    (hCast : IsDimensionCast M I) (hNat : IsToNat dec I) (hSample : IsSample I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    (hTR : IsMatrixTrsm (EntryCodec.pair K) solve I)
    {n lo k axis c r : ℕ} (hfit : lo + k ≤ n) (hr : r ≤ k)
    (a : K) (A : ℕ → ℕ → K × K) (Y : ℕ → Matrix (Fin k) (Fin k) (K × K))
    {m : Mem K} {s center bad z rank : ℕ × ℕ} {flag : K}
    (hl : m.Live [s, center, bad, z, rank])
    (hsz : s.1 ≠ z.1) (hsr : s.1 ≠ rank.1) (hcz : center.1 ≠ z.1)
    (hcr : center.1 ≠ rank.1) (hbz : bad.1 ≠ z.1) (hbr : bad.1 ≠ rank.1) (hzr : z.1 ≠ rank.1)
    (hA : m.store.HoldsEntries (EntryCodec.pair K) ⟨s.1, s.2, n, n, n⟩ A)
    (hc : m.store.get center.1 center.2 = some a)
    (hf : m.store.get bad.1 bad.2 = some flag) (hf₀ : dec flag = 0)
    (hcap : z.2 + 2 * (k * k) ≤ m.store.len z.1) (hRank : rank.2 < m.store.len rank.1)
    (hnat : dec (M.lit (r : ℚ)) = r) :
    let C := EntryCodec.pair K
    let Id := Matrix.of fun i j : Fin k => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
    let D := fun i j => if axis = 0 then A (lo + i) (lo + j) else
      ((A (lo + i) (lo + j)).2, M.neg (A (lo + i) (lo + j)).1)
    let Ps := halfCombine M M.sub (M.lit (1 / 2)) Id (Y c)
    let t := PairMatrix.traceReF M k (vec (C.packFinMatrix Ps)) k
    Y 0 = (Matrix.of fun i j : Fin k =>
      (if i = j then M.sub (D i j).1 a else (D i j).1, (D i j).2)) →
    (∀ j < c, signNewtonWordStep M (fun v => decide (dec v = 0)) qr solve mm Id (Y j) =
      some (Y (j+1))) →
    (∀ j ≤ k, (dec (M.neg (M.lit (1/3))) ≤ dec (M.sub t (M.lit (j : ℚ))) ∧
      dec (M.sub t (M.lit (j : ℚ))) ≤ dec (M.lit (1/3))) ↔ r = j) →
    let interior := 0 < r * (k - r)
    let Z := if interior then (qr (mm Ps (rangeSketchWords τ m.pos k r))).1 else Id
    Writes .total I τ splitBlock (Env.frame [n, lo, k, axis, c] [s, center, bad, z, rank])
      (Store.inBlock z.1 z.2 (2 * (k * k)) ⊔ Store.inBlock rank.1 rank.2 1 ⊔
        Store.inBlock bad.1 bad.2 1)
      (fun out => out.pos = m.pos + (if interior then 2 * k * r else 0) ∧
        out.store.get bad.1 bad.2 = some (M.lit 0) ∧
        out.store.get rank.1 rank.2 = some (M.lit (r : ℚ)) ∧
        out.store.readBlock z.1 z.2 (2 * (k*k)) = some (C.packFinMatrix Z)) m := by
  intro C Id D Ps t hY hstep hgate interior Z
  have hsL := hl s (by simp)
  have hcL := hl center (by simp)
  have hbL := hl bad (by simp)
  have hzL := hl z (by simp)
  have hrL := hl rank (by simp)
  have hbad := Store.lt_len_of_get hf
  refine writes_allocs_preserving_post (lens := List.replicate 2 (.const 2 * .var 2 * .var 2))
    (ns := [2*k*k,2*k*k]) rfl ?_ ?_
  · rintro _ _ _ h ⟨hp, hb, hr, hz⟩
    exact ⟨hp, ((h _ hbL).2 _).trans hb, ((h _ hrL).2 _).trans hr, (h.readBlock hzL _ _).trans hz⟩
  intro st hlen hcaps habove
  have hycap := hcaps 0 (by simp)
  have hpcap := hcaps 1 (by simp)
  change st.length = m.store.length + 2 at hlen
  change st.len m.store.length = 2*k*k at hycap
  change st.len (m.store.length+1) = 2*k*k at hpcap
  have hA₀ := habove.keep (Store.readsOnly_holdsEntries C _ A le_rfl)
    (fun _ _ h => h.1 ▸ hsL) hA
  refine (writes_frame rfl rfl (by room) (PairMatrix.identity_writes hS (by room))).seq_le
    (by fp_sub) ?_
  intro m₁ fr₁ ⟨hid, hp₁⟩
  have hId : m₁.store.readBlock z.1 z.2 (2 * (k*k)) = some (C.packFinMatrix Id) := by
    simpa only [C, Id, EntryCodec.pair, Nat.mul_comm, Fin.val_inj] using
      (PairMatrix.holdsEntries_of_holdsVec hid).readBlock_packFinMatrix rfl
  refine (writes_indexLit hL rfl rfl (by room)).seq_le (by fp_sub) ?_
  intro m₂ fr₂ ⟨hp₂, _⟩
  have hA₁ := fr₁.keep (Store.readsOnly_holdsEntries C _ A le_rfl)
    (Fp.disj_inBlock_of_ne hsz.symm) hA₀
  have hA₂ := fr₂.keep (Store.readsOnly_holdsEntries C _ A le_rfl)
    (Fp.disj_inBlock_of_ne hsr.symm) hA₁
  refine (writes_frame rfl rfl (by room) (shiftedBlock_writes hS a A hfit (by room)
    (show s.1 ≠ m.store.length from hsL.ne) (show center.1 ≠ m.store.length from hcL.ne)
    hA₂ (by kept) (by room [Nat.mul_assoc]))).seq_le (by fp_sub) ?_
  intro m₃ fr₃ ⟨hp₃, hy⟩
  rw [← hY] at hy
  refine (writes_frame rfl rfl (by room) (signProjector_writes dec mm qr solve hS hCmp hMM hQR hTR
    Y (by room) (show m.store.length ≠ bad.1 from hbL.ne')
    (show m.store.length ≠ m.store.length+1 by omega) (show bad.1 ≠ m.store.length+1 by omega)
    hy (by kept) hf₀ (by room [Nat.mul_assoc]) hstep)).seq_le (by fp_sub) ?_
  intro m₄ fr₄ ⟨hp₄, ⟨v, hv, hv0⟩, hPs⟩
  refine writes_ite rfl rfl (hCmp.test_isZero hv) ?_
  simp only [hv0, decide_true, if_true]
  refine (writes_frame rfl rfl (by room) (projectorRank_writes hS hL hCast hCmp Ps hr hgate
    (by room) hbr.symm hPs (by room) (by room))).seq_le (by fp_sub) ?_
  intro m₅ fr₅ ⟨hp₅, hr₅, hb₅⟩
  have hp : m₅.pos = m.pos := hp₅.trans (hp₄.trans (hp₃.trans (hp₂.trans hp₁)))
  refine writes_bindIdx_of_decode_nat hNat rfl rfl hr₅ hnat hr ?_
  refine writes_ifPos (n := r*(k-r)) rfl ?_
  by_cases hint : 0 < r*(k-r)
  · rw [if_pos hint]
    have hword : m₅.store.readBlock (m.store.length+1) 0 (2*(k*k)) = some (C.packFinMatrix Ps) :=
      fr₅.readBlock_of hPs (by
        intro _ _ h
        rcases h with h | h <;> have := h.1 <;> dsimp only at * <;> omega)
    refine (sketchBasis_writes (n := n) (lo := lo) (axis := axis) (c := c) (r := r)
      (s := s) (center := center) (bad := bad) (z := z) (rank := rank)
      mm qr hSample hMM hQR (by room) hzL (by room) Ps hword).mono (by fp_sub) ?_
    intro out fr ⟨pos,word⟩
    refine ⟨?_,(fr.get_eq (fun h => hbz h.1)).trans hb₅,
      (fr.get_eq (fun h => hzr h.1.symm)).trans hr₅,?_⟩
    · simpa only [interior,if_pos hint,hp] using pos
    · simpa only [Z,interior,if_pos hint,hp] using word
  · rw [if_neg hint]
    refine ⟨by simpa [interior, hint] using hp, hb₅, hr₅, ?_⟩
    simp only [Z, interior, if_neg hint]
    kept

end NLAlib.SpectralSubdivision
