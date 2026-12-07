/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Split
public import NLAlib.Eigensolvers.SpectralSubdivision.NewtonKernels
public import NLAlib.Matrix.FinitePrecision.OpsMatrix
public import NLAlib.Ops.Logic.MatrixPacked
public import NLAlib.Ops.Logic.Allocation
public import NLAlib.Ops.Logic.Step

/-!
# Stored inverse in a spectral subdivision cut

The QR, identity, in-place solve and final product use the actual block operands of the
Newton tree. Both the inverse and the zero status are available after scratch cleanup.

## Main results

* `NLAlib.SpectralSubdivision.inverseStep_writes` identifies the result of the allocated tree.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- On a successful word-level solve of the triangular factor against the literal identity,
the native tree stores the product with the adjoint QR basis and the same status word.
The QR and solve scratch can be discarded without changing either output. -/
theorem inverseStep_writes {K : Type} [Inhabited K] {M : Machine K} (dec : K → ℝ)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K}
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (solve : RightUpperSolve K (K × K))
    (hS : IsScalar M I) (hCmp : IsCmp dec I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    (hTR : IsMatrixTrsm (EntryCodec.pair K) solve I)
    {μ : Mem K} {k : ℕ} {y bad x : ℕ × ℕ} (Y U : Matrix (Fin k) (Fin k) (K × K))
    (flag : K) (hflag : dec flag = 0)
    (hsolve : solve (qr Y).2 (Matrix.of fun i j : Fin k =>
      (if i = j then M.lit 1 else M.lit 0, M.lit 0)) = some (U, flag))
    (hl : μ.Live [y, bad, x])
    (hY : μ.store.readBlock y.1 y.2 (2 * (k * k)) = some ((EntryCodec.pair K).packFinMatrix Y))
    (hb : bad.2 + 1 ≤ μ.store.len bad.1) (hx : x.2 + 2 * (k * k) ≤ μ.store.len x.1)
    (hdis : Fp.Disj (Store.inBlock x.1 x.2 (2 * (k * k))) (Store.inBlock bad.1 bad.2 1)) :
    Writes .total I τ inverseStep (Env.frame [k] [y, bad, x])
      (Store.inBlock x.1 x.2 (2 * (k * k)) ⊔ Store.inBlock bad.1 bad.2 1)
      (fun m => m.pos = μ.pos ∧ m.store.get bad.1 bad.2 = some flag ∧
        m.store.readBlock x.1 x.2 (2 * (k * k)) =
          some ((EntryCodec.pair K).packFinMatrix (mm U (adjointWords M (qr Y).1)))) μ := by
  have hyL := hl y (by simp)
  have hbL := hl bad (by simp)
  have hxL := hl x (by simp)
  let C := EntryCodec.pair K
  let Id := Matrix.of fun i j : Fin k => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
  refine writes_allocs_preserving_post
    (lens := List.replicate 4 (.const 2 * .var 0 * .var 0))
    (ns := List.replicate 4 (2 * k * k)) rfl (fun hB hp =>
      ⟨hp.1, ((hB bad.1 hbL).2 bad.2).trans hp.2.1,
        (hB.readBlock hxL x.2 _).trans hp.2.2⟩) ?_
  intro s hs hlen hBelow
  have hQlen := hlen 0 (by simp)
  have hRlen := hlen 1 (by simp)
  have hUlen := hlen 2 (by simp)
  have hHlen := hlen 3 (by simp)
  simp only [List.length_replicate, List.getElem_replicate, Nat.add_zero] at *
  have hwidth : k * k * C.width = 2 * (k * k) := Nat.mul_comm _ 2
  rw [Nat.mul_assoc] at hQlen hRlen hUlen hHlen
  have hY₀ := hBelow.readBlock_of hyL hY
  refine (writes_matrixQR_packFinMatrix C qr hQR Y rfl rfl rfl (by room)
    (by simpa only [hwidth] using hY₀) (by disjoint) (by room [hwidth, Nat.mul_assoc])
    (by room [hwidth, Nat.mul_assoc])).seq_le (by fp_sub) ?_
  intro m₁ fr₁ ⟨p₁, hQ, hR⟩
  refine (writes_frame rfl rfl (by room) (PairMatrix.identity_writes hS
    (b := μ.store.length + 2) (off := 0) (n := k) (by room [Nat.mul_assoc]))).seq_le (by fp_sub) ?_
  intro m₂ fr₂ ⟨hid, p₂⟩
  have hId : m₂.store.readBlock (μ.store.length + 2) 0 (k * k * C.width) =
      some (C.packFinMatrix Id) := by
    simpa only [C, Id, EntryCodec.pair, Fin.val_inj] using
      (PairMatrix.holdsEntries_of_holdsVec hid).readBlock_packFinMatrix rfl
  refine (writes_matrixTrsm_packFinMatrix C solve hTR (qr Y).2 Id U flag hsolve
    rfl rfl rfl (by room) (by kept) hId (by disjoint) (by room [hwidth, Nat.mul_assoc])
    (by room)).seq_le (by fp_sub) ?_
  intro m₃ fr₃ ⟨p₃, hU, hf⟩
  have hQ₂ := fr₂.readBlock_of hQ (by disjoint)
  have hQ₃ := fr₃.readBlock_of hQ₂ (by
    intro i hi hin
    rcases hin with hin | hin <;> dsimp only at hin <;> have hh := hin.1 <;> omega)
  refine writes_ite rfl rfl (hCmp.test_isZero hf) ?_
  simp only [hflag, decide_true, if_true]
  refine (writes_frame rfl rfl (by room) (PairMatrix.conjTranspose_writes_packed
    (dec := dec) (mm := mm) (qr := qr) (unif := fun (a : K) (_ : Unit) => a)
    (normal := fun (_ : Unit) => (M.lit 0, M.lit 0)) hS (qr Y).1
    (by disjoint) (by simpa only [hwidth, Nat.add_zero] using hQ₃)
    (by room [Nat.mul_assoc]) (by room))).seq_le
    (by fp_sub) ?_
  intro m₄ fr₄ ⟨p₄, hH⟩
  have heq : (M.toFloatMachine dec mm qr (fun (a : K) (_ : Unit) => a)
      (fun (_ : Unit) => (M.lit 0, M.lit 0))).conjTransposeMat (qr Y).1 =
      adjointWords M (qr Y).1 := by ext i j : 1; rfl
  rw [heq] at hH
  refine (writes_matrixMul_packFinMatrix C mm hMM U (adjointWords M (qr Y).1)
    rfl rfl rfl (by room) (by kept) (by simpa only [hwidth, C] using hH)
    (by room [hwidth, Nat.mul_assoc])).mono (by rw [hwidth]; exact le_sup_left.trans le_sup_left) ?_
  intro m₅ fr₅ ⟨p₅, hX⟩
  have hf₄ := fr₄.keep (Store.readsOnly_get bad.1 bad.2 flag) (by disjoint) hf
  rw [hwidth] at fr₅ hX
  exact ⟨p₅.trans (p₄.trans (p₃.trans (p₂.trans p₁))),
    fr₅.keep (Store.readsOnly_get _ _ _) hdis hf₄, hX⟩

/-- From a priori bounds on the norm and inverse norm of the stored input, the
allocated inverse step succeeds, preserves the tape position, and writes an inverse
with spectral-norm error at most $49\mu(k)uH^3$. The numerical contracts apply directly
to the QR, right solve and product on their stored operands. [Colbrook2026, Section 3]. -/
theorem inverseStep_writes_of_kernel_bounds {K : Type} [Inhabited K] {M : Machine K}
    {dec : K → ℝ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K}
    {mm : MatMulMap (K × K)} {qr : QRMap (K × K)} {solve : RightUpperSolve K (K × K)}
    {u Ω H : ℝ} {price : ℕ → ℝ} (hstd : StdModel u dec M) (hone : dec (M.lit 1) = 1)
    (hS : IsScalar M I) (hCmp : IsCmp dec I) (hMM : IsMatrixMul (EntryCodec.pair K) mm I)
    (hQR : IsMatrixQR (EntryCodec.pair K) qr I) (hTR : IsMatrixTrsm (EntryCodec.pair K) solve I)
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω price mm)
    (hqr : IsQRErr (decodeComplex dec) u 0 Ω price qr)
    (htr : IsTrsmErr (decodeComplex dec) (fun f => dec f = 0) u 0 Ω price solve)
    {k : ℕ} (Y : Matrix (Fin k) (Fin k) (K × K))
    (hH : 1 ≤ H) (hi : IsUnit (decodeMatrix dec Y)) (hn : specNorm (decodeMatrix dec Y) ≤ H)
    (hin : specNorm (decodeMatrix dec Y)⁻¹ ≤ H) (hq : 0 ≤ price k * u)
    (hsmall : price k * u * H ^ 2 ≤ 1 / 8) (hΩ : 16 * H ≤ Ω)
    {μ : Mem K} {y bad x : ℕ × ℕ} (hl : μ.Live [y, bad, x])
    (hY : μ.store.readBlock y.1 y.2 (2 * (k * k)) = some ((EntryCodec.pair K).packFinMatrix Y))
    (hb : bad.2 + 1 ≤ μ.store.len bad.1) (hx : x.2 + 2 * (k * k) ≤ μ.store.len x.1)
    (hdis : Fp.Disj (Store.inBlock x.1 x.2 (2 * (k * k))) (Store.inBlock bad.1 bad.2 1)) :
    Writes .total I τ inverseStep (Env.frame [k] [y, bad, x])
      (Store.inBlock x.1 x.2 (2 * (k * k)) ⊔ Store.inBlock bad.1 bad.2 1)
      (fun m => m.pos = μ.pos ∧ ∃ (f : K) (Z : Matrix (Fin k) (Fin k) (K × K)),
        m.store.get bad.1 bad.2 = some f ∧ dec f = 0 ∧
        m.store.readBlock x.1 x.2 (2 * (k * k)) = some ((EntryCodec.pair K).packFinMatrix Z) ∧
        specNorm (decodeMatrix dec Z - (decodeMatrix dec Y)⁻¹) ≤ 49 * (price k * u) * H ^ 3)
      μ := by
  let Id := Matrix.of fun i j : Fin k => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
  have hId : Id.map (decodeComplex dec) = 1 := by
    ext i j : 1
    by_cases h : i = j <;>
      simp [Id, h, Matrix.one_apply, decodeComplex, hstd.zero, hone, Complex.ext_iff]
  have hadj : (adjointWords M (qr Y).1).map (decodeComplex dec) =
      ((qr Y).1.map (decodeComplex dec)).conjTranspose := by
    ext i j : 1
    exact Complex.ext rfl (hstd.neg _)
  obtain ⟨U, f, hs, hf, he⟩ := inverseStep_kernel_accuracy (decodeComplex dec)
    (fun f => dec f = 0) hqr htr hmul Y Id _ hId hadj hH hi hn hin hq hsmall hΩ
  exact (inverseStep_writes dec mm qr solve hS hCmp hMM hQR hTR Y U f hf hs hl hY hb hx
    hdis).mono le_rfl fun _ _ ⟨hp, hf', hz⟩ => ⟨hp, f, _, hf', hf, hz, he⟩

end NLAlib.SpectralSubdivision
