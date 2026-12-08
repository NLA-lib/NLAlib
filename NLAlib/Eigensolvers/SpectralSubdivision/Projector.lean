/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Inverse

/-!
# Stored matrix-sign projector in spectral subdivision

The componentwise updates read the previous value of each word before overwriting it.
The same calculation is used for a Newton average and for the final half-projector.

## Main results

* `NLAlib.SpectralSubdivision.signProjector_writes_of_kernel_bounds` bounds the returned projector.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- An in-place addition or subtraction followed by scaling computes the packed
componentwise result, including both the real and imaginary words. The original
left operand can be overwritten because each iteration reads its own cell first. -/
theorem halfCombine_writes {K : Type} [Inhabited K] {M : Machine K}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} (hS : IsScalar M I)
    {o : ScalarOp} {f : K → K → K} (ho : M.fn o = .bin (fun a b => some (f a b)))
    {ρ : Env} {μ : Mem K} {n : ℕ} (Y X : Matrix (Fin n) (Fin n) (K × K)) {half : K}
    {y x h : ℕ × ℕ} {yo xo so : Operand} {bound : IExp}
    (hn : bound.eval ρ.idx = some (2 * (n * n)))
    (hy : ∀ i, yo.eval (ρ.pushIdx i) = some (y.1, y.2 + i))
    (hx : ∀ i, xo.eval (ρ.pushIdx i) = some (x.1, x.2 + i))
    (hs : ∀ i, so.eval (ρ.pushIdx i) = some h)
    (hY : μ.store.readBlock y.1 y.2 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix Y))
    (hX : μ.store.readBlock x.1 x.2 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix X))
    (hh : μ.store.get h.1 h.2 = some half)
    (hxy : Fp.Disj (Store.inBlock x.1 x.2 (2 * (n * n))) (Store.inBlock y.1 y.2 (2 * (n * n))))
    (hhy : Fp.Disj (Store.inBlock h.1 h.2 1) (Store.inBlock y.1 y.2 (2 * (n * n)))) :
    Writes .total I τ (.loop bound (.seq (.call (Has.inj o) [] [yo, xo] [yo])
        (.call (Has.inj ScalarOp.mul) [] [yo, so] [yo]))) ρ
      (Store.inBlock y.1 y.2 (2 * (n * n))) (fun m => m.pos = μ.pos ∧
        m.store.readBlock y.1 y.2 (2 * (n * n)) =
          some ((EntryCodec.pair K).packFinMatrix (halfCombine M f half Y X))) μ := by
  let C := EntryCodec.pair K
  let Z := halfCombine M f half Y X
  have hw (i : ℕ) (hi : i < 2 * (n * n)) : vec (C.packFinMatrix Z) i =
      M.mul (f (vec (C.packFinMatrix Y) i) (vec (C.packFinMatrix X) i)) half := by
    have hi' : i < n * n * C.width := by simpa only [C, Nat.mul_comm] using hi
    let p : Fin (n * n) × Fin C.width := finProdFinEquiv.symm ⟨i, hi'⟩
    let e : Fin n × Fin n := finProdFinEquiv.symm p.1
    have hc : ∀ t : Fin 2, C.words (Z e.2 e.1) t =
        M.mul (f (C.words (Y e.2 e.1) t) (C.words (X e.2 e.1) t)) half := by
      intro t
      fin_cases t <;> rfl
    simpa [EntryCodec.packFinMatrix, vec, List.getD_eq_getElem?_getD, hi', p, e] using hc p.2
  have hop := hS o
  rw [ho] at hop
  refine (writes_fill hn (vec (C.packFinMatrix Z)) (fun _ => μ.pos) rfl ?_).mono le_rfl ?_
  · intro i hi m fr _ hp
    have hg := Store.holdsVec_of_readBlock hY i hi
    have hg' : m.store.get y.1 (y.2 + i) = some (vec (C.packFinMatrix Y) i) :=
      (fr.get_eq (fun hn => (Nat.lt_irrefl _ hn.2.2))).trans hg
    have hpre := Fp.inBlock_le_inBlock (b := y.1) (o := y.2) (o' := y.2)
      le_rfl (Nat.add_le_add_left hi.le y.2)
    have hx' := (fr.mono hpre).keep (Store.readsOnly_holdsVec _ _ _ _) hxy.symm
      (Store.holdsVec_of_readBlock hX)
    have hh' := (fr.mono hpre).keep (Store.readsOnly_get _ _ _) hhy.symm hh
    have hv := hy i
    have ha := hx i
    have hb := hs i
    have hz := Store.lt_len_of_get hg'
    refine (writes_call_bin hop (x := (y.1, y.2 + i)) (y := (x.1, x.2 + i))
      (z := (y.1, y.2 + i)) (by simp [Operand.evalList, hv, ha]) (by simp [Operand.evalList, hv])
      trivial hg' (hx' i hi) rfl (fun _ => ⟨by
        simp [Mem.Live, Store.lt_length_of_get hg', Store.lt_length_of_get (hx' i hi)], hz⟩)).seq_le
      le_rfl ?_
    intro m' fr' ⟨hp', hsum⟩
    have hcell : Store.inBlock y.1 (y.2 + i) 1 ≤ Store.inBlock y.1 y.2 (2 * (n * n)) :=
      Fp.inBlock_le_inBlock (by omega) (by omega)
    have hhalf := (fr'.mono hcell).keep (Store.readsOnly_get _ _ _) hhy.symm hh'
    refine (writes_call_bin (hS .mul) (x := (y.1, y.2+i)) (y := h) (z := (y.1, y.2+i))
      (by simp [Operand.evalList, hv, hb])
      (by simp [Operand.evalList, hv]) trivial hsum hhalf rfl (fun _ => ⟨by
        simp [Mem.Live, Store.lt_length_of_get hsum, Store.lt_length_of_get hhalf],
        Store.lt_len_of_get hsum⟩)).mono le_rfl ?_
    intro _ _ ⟨hpos, hout⟩
    exact ⟨(hw i hi).symm ▸ hout, hpos.trans (hp'.trans hp)⟩
  · intro m _ ⟨hvec, hp⟩
    have hlen : (C.packFinMatrix Z).length = 2 * (n * n) := by
      simp only [C, EntryCodec.length_packFinMatrix, Nat.mul_comm]
    refine ⟨hp, Store.readBlock_eq_some_iff.mpr ⟨hlen, ?_⟩⟩
    intro i hi
    have hi' : i < (C.packFinMatrix Z).length := hlen.symm ▸ hi
    change m.store.get y.1 (y.2 + i) = (C.packFinMatrix Z)[i]?
    simpa only [vec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      Option.getD_some] using hvec i hi

private theorem solve_of_newtonWordStep {K : Type} {M : Machine K} (dec : K → ℝ)
    (qr : QRMap (K × K)) (solve : RightUpperSolve K (K × K)) (mm : MatMulMap (K × K))
    {k : ℕ} (Id Y Y' : Matrix (Fin k) (Fin k) (K × K))
    (h : signNewtonWordStep M (fun v => decide (dec v = 0)) qr solve mm Id Y = some Y') :
    ∃ U f, dec f = 0 ∧ solve (qr Y).2 Id = some (U,f) ∧
      halfCombine M M.add (M.lit (1/2)) Y (mm U (adjointWords M (qr Y).1)) = Y' := by
  cases eq : solve (qr Y).2 Id with
  | none => simp [signNewtonWordStep,eq] at h
  | some pair =>
    obtain ⟨U,f⟩ := pair
    by_cases hz : dec f = 0
    · exact ⟨U,f,hz,rfl,by simpa [signNewtonWordStep,eq,hz] using h⟩
    · simp [signNewtonWordStep,eq,hz] at h

/-- The allocated matrix-sign tree executes every successful step of the supplied word
sequence. It then stores the rounded half-projector and retains a decoded zero status.
The sequence can be obtained from `exists_signProjector_of_kernel_bounds`. -/
theorem signProjector_writes {K : Type} [Inhabited K] {M : Machine K} (dec : K → ℝ)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K}
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (solve : RightUpperSolve K (K × K))
    (hS : IsScalar M I) (hCmp : IsCmp dec I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    (hTR : IsMatrixTrsm (EntryCodec.pair K) solve I)
    {k c : ℕ} (Y : ℕ → Matrix (Fin k) (Fin k) (K × K))
    {μ : Mem K} {y b p : ℕ × ℕ} {flag : K}
    (hl : μ.Live [y, b, p]) (hyb : y.1 ≠ b.1) (hyp : y.1 ≠ p.1) (hbp : b.1 ≠ p.1)
    (hY : μ.store.readBlock y.1 y.2 (2 * (k * k)) = some ((EntryCodec.pair K).packFinMatrix (Y 0)))
    (hf : μ.store.get b.1 b.2 = some flag) (hz : dec flag = 0)
    (hpCap : p.2 + 2 * (k * k) ≤ μ.store.len p.1)
    (hstep : ∀ i < c, signNewtonWordStep M (fun v => decide (dec v = 0)) qr solve mm
      (Matrix.of fun i j : Fin k => (if i = j then M.lit 1 else M.lit 0, M.lit 0)) (Y i) =
      some (Y (i+1))) :
    let Id := Matrix.of fun i j : Fin k => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
    let Z := halfCombine M M.sub (M.lit (1/2)) Id (Y c)
    Writes .total I τ signProjector (Env.frame [k, c] [y, b, p])
      (Store.inBlock y.1 y.2 (2 * (k * k)) ⊔ Store.inBlock b.1 b.2 1 ⊔
        Store.inBlock p.1 p.2 (2 * (k * k)))
      (fun m => m.pos = μ.pos ∧ (∃ v, m.store.get b.1 b.2 = some v ∧ dec v = 0) ∧
        m.store.readBlock p.1 p.2 (2 * (k * k)) = some ((EntryCodec.pair K).packFinMatrix Z))
      μ := by
  intro Id Z
  have hyL := hl y (by simp)
  have hbL := hl b (by simp)
  have hpL := hl p (by simp)
  let C := EntryCodec.pair K
  let F := Store.inBlock y.1 y.2 (2 * (k * k)) ⊔ Store.inBlock b.1 b.2 1 ⊔
    Store.inBlock μ.store.length 0 (2 * (k * k))
  refine writes_allocs_preserving_post (lens := [.const 2 * .var 0 * .var 0, .const 1])
    (ns := [2 * k * k, 1]) rfl ?_ ?_
  · rintro s s' pos hBelow ⟨hpos, ⟨v, hv, hz⟩, hP⟩
    exact ⟨hpos, ⟨v, ((hBelow b.1 hbL).2 b.2).trans hv, hz⟩,
      (hBelow.readBlock hpL p.2 _).trans hP⟩
  intro s hs hlen hBelow
  have hXlen := hlen 0 (by simp)
  have hHlen := hlen 1 (by simp)
  simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.add_zero, Nat.reduceAdd] at hs hXlen hHlen
  refine (writes_call_const (hS (.lit (1/2))) rfl trivial (by room)).seq_le (by fp_sub) ?_
  intro m₀ fr₀ ⟨pos₀, hhalf⟩
  let state := fun (i : ℕ) (m : Mem K) => m.pos = μ.pos ∧
    (∃ v, m.store.get b.1 b.2 = some v ∧ dec v = 0) ∧
    m.store.readBlock y.1 y.2 (2 * (k * k)) = some (C.packFinMatrix (Y i))
  have init : state 0 m₀ := ⟨pos₀, ⟨flag, by kept, hz⟩, by kept⟩
  refine (writes_loop rfl (fun _ => F) (fun _ _ => le_rfl) state init ?_).seq_le ?_ ?_
  · intro i hi m fr ⟨hpos, ⟨v, hv, hv0⟩, hy⟩
    refine writes_ite rfl rfl (hCmp.test_isZero hv) ?_
    simp only [hv0, decide_true, if_true]
    obtain ⟨U,v',hz',hsU,he⟩ := solve_of_newtonWordStep dec qr solve mm Id (Y i) (Y (i+1))
      (hstep i hi)
    refine (writes_frame rfl rfl (by room)
      (inverseStep_writes dec mm qr solve hS hCmp hMM hQR hTR (Y i) U v' hz' hsU
        (by room) hy (Store.lt_len_of_get hv)
        (by room [Nat.mul_assoc]) (by disjoint))).seq_le (by dsimp [F]; fp_sub) ?_
    intro m' fr' ⟨hp', hv', hu⟩
    refine writes_ite rfl rfl (hCmp.test_isZero hv') ?_
    simp only [hz', decide_true, if_true]
    have hy' := fr'.readBlock_of hy (by
      intro j hj hin
      rcases hin with hin | hin <;> have := hin.1 <;> dsimp only at * <;> omega)
    have hh := (fr.mono (show F ≤ F by rfl)).keep
      (Store.readsOnly_get (μ.store.length+1) 0 (M.lit (1/2))) (by
        dsimp [F]
        simp only [Fp.disj_sup_left]
        exact ⟨⟨by disjoint, by disjoint⟩, by disjoint⟩)
      hhalf
    have hh' := fr'.keep (Store.readsOnly_get _ _ _) (by
      simp only [Fp.disj_sup_left]; exact ⟨by disjoint, by disjoint⟩) hh
    refine (halfCombine_writes hS (o := .add) rfl (Y i) _ (by
      simp [IExp.eval, Env.pushIdx, Env.frame, Nat.mul_assoc])
      (fun _ => rfl) (fun j => by change some (_, j) = some (_, 0+j); rw [Nat.zero_add])
      (fun _ => rfl) hy' hu hh' (by disjoint) (by disjoint)).mono (by dsimp [F]; fp_sub) ?_
    intro out frm ⟨hpos', hout⟩
    exact ⟨hpos'.trans (hp'.trans hpos),
      ⟨v', frm.keep (Store.readsOnly_get _ _ _) (by disjoint) hv', hz'⟩, he ▸ hout⟩
  · dsimp [F]; fp_sub
  · intro m fr ⟨hpos, ⟨v, hv, hv0⟩, hy⟩
    refine (writes_frame rfl rfl (by room) (PairMatrix.identity_writes hS (by room))).seq_le
      (by fp_sub) ?_
    intro m' fr' ⟨hid, hp'⟩
    have hId : m'.store.readBlock p.1 p.2 (2 * (k * k)) = some (C.packFinMatrix Id) := by
      simpa only [C, Id, EntryCodec.pair, Nat.mul_comm, Fin.val_inj] using
        (PairMatrix.holdsEntries_of_holdsVec hid).readBlock_packFinMatrix rfl
    have hy' := fr'.readBlock_of hy (by disjoint)
    have hh := fr.keep (Store.readsOnly_get (μ.store.length+1) 0 (M.lit (1/2))) (by
      dsimp [F]; simp only [Fp.disj_sup_left]; exact ⟨⟨by disjoint, by disjoint⟩, by disjoint⟩)
      hhalf
    have hh' := fr'.keep (Store.readsOnly_get _ _ _) (by disjoint) hh
    have hv' := fr'.keep (Store.readsOnly_get _ _ _) (by disjoint) hv
    refine (halfCombine_writes hS (o := .sub) rfl Id (Y c) (by
      simp [IExp.eval, Env.frame, Nat.mul_assoc])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hId hy' hh'
      (by disjoint) (by disjoint)).mono (by fp_sub) ?_
    intro out frm ⟨hpos', hout⟩
    exact ⟨hpos'.trans (hp'.trans hpos),
      ⟨v, frm.keep (Store.readsOnly_get _ _ _) (by disjoint) hv', hv0⟩, hout⟩

/-- At a separated cut the native matrix-sign routine returns its projector and a zero
status. Its accuracy includes the initial shift, finite Newton cap, triangular solves
and final rounded subtraction and scaling. Every hypothesis concerns the input, the
machine, or the requested precision. [Colbrook2026, Section 3]. -/
theorem signProjector_writes_of_kernel_bounds {K : Type} [Inhabited K] {M : Machine K}
    {dec : K → ℝ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K}
    {mm : MatMulMap (K × K)} {qr : QRMap (K × K)} {solve : RightUpperSolve K (K × K)}
    {u Ω S : ℝ} {μ : ℕ → ℝ} (hM : StdModel u dec M) (hone : dec (M.lit 1) = 1)
    (hhalf : dec (M.lit (1 / 2)) = 1 / 2) (hS : IsScalar M I) (hCmp : IsCmp dec I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    (hTR : IsMatrixTrsm (EntryCodec.pair K) solve I)
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω μ mm)
    (hqr : IsQRErr (decodeComplex dec) u 0 Ω μ qr)
    (htr : IsTrsmErr (decodeComplex dec) (fun f => dec f = 0) u 0 Ω μ solve)
    {k c : ℕ} {m : Mem K} {y b p : ℕ × ℕ} (Y₀ : Matrix (Fin k) (Fin k) (K × K))
    {flag : K} (hl : m.Live [y, b, p]) (hyb : y.1 ≠ b.1) (hyp : y.1 ≠ p.1) (hbp : b.1 ≠ p.1)
    (hY : m.store.readBlock y.1 y.2 (2 * (k * k)) = some ((EntryCodec.pair K).packFinMatrix Y₀))
    (hf : m.store.get b.1 b.2 = some flag) (hz : dec flag = 0)
    (hpCap : p.2 + 2 * (k * k) ≤ m.store.len p.1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hq : 0 ≤ μ k * u) (hSn : 1 ≤ S)
    (hinv : μ k * u * S ^ 2 ≤ 1 / 8) (hΩ : 16 * S ≤ Ω)
    {A V : Matrix (Fin k) (Fin k) ℂ} {d : Fin k → ℂ}
    (hV : IsUnit V) (hd : A * V = V * Matrix.diagonal d) {g B η e₀ : ℝ}
    (hg : 0 < g) (hB : 0 ≤ B) (hη : 0 < η) (hm : ∀ i, g ≤ |(d i).re|)
    (hsize : ∀ i, ‖d i‖ ≤ B)
    (hsteps : (B + 1) ^ 2 * Real.log (1 + pseudoConditionNumber V / η) ≤ 2 * g * 2 ^ c)
    (hshift : specNorm (decodeMatrix dec Y₀ - A) ≤ e₀)
    (hstart : specNorm (decodeMatrix dec Y₀) ≤ S) :
    let H := pseudoConditionNumber V / g
    let J := 4 ^ c * (2 * H)
    let e := 36 * k * u * S + 25 * (μ k * u) * S ^ 3
    let P := V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹
    H * e₀ ≤ 1/2 → J + 2*e ≤ S → 2*J*e ≤ 1/2 →
    Writes .total I τ signProjector (Env.frame [k, c] [y, b, p])
      (Store.inBlock y.1 y.2 (2 * (k * k)) ⊔ Store.inBlock b.1 b.2 1 ⊔
        Store.inBlock p.1 p.2 (2 * (k * k)))
      (fun out => out.pos = m.pos ∧ (∃ v, out.store.get b.1 b.2 = some v ∧ dec v = 0) ∧
        ∃ X : Matrix (Fin k) (Fin k) (K × K), out.store.readBlock p.1 p.2 (2 * (k * k)) =
          some ((EntryCodec.pair K).packFinMatrix X) ∧
          specNorm (P - decodeMatrix dec X) ≤
            η + (c * (2 ^ c * (max 1 (2 * J ^ 2) * e)) +
              2 ^ c * (max 1 (2 * H ^ 2) * e₀)) / 2 + k * (4 * u * (1 + S))) m := by
  intro H J e P he₀ hroom hsmall
  let Id := Matrix.of fun i j : Fin k => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
  have hId : decodeMatrix dec Id = 1 := by
    ext i j : 1
    by_cases h : i = j <;>
      simp [Id, h, Matrix.one_apply, decodeMatrix, decodeComplex, hM.zero, hone, Complex.ext_iff]
  let ok := fun f => decide (dec f = 0)
  have ht : IsTrsmErr (decodeComplex dec) (fun f => ok f = true) u 0 Ω μ solve := by
    simp only [ok, decide_eq_true_eq]
    exact @htr
  obtain ⟨Y, h₀, hword, herr⟩ := exists_signProjector_of_kernel_bounds ok hM hqr ht hmul
    Id Y₀ hId hhalf hu hu1 hq hSn hinv hΩ hV hd hg hB hη hm hsize c hsteps hshift hstart
    he₀ hroom hsmall
  exact (signProjector_writes dec mm qr solve hS hCmp hMM hQR hTR Y hl hyb hyp hbp
    (h₀.symm ▸ hY) hf hz hpCap hword).mono le_rfl fun _ _ ⟨hp, hflag, hout⟩ =>
    ⟨hp, hflag, _, hout, herr⟩

end NLAlib.SpectralSubdivision
