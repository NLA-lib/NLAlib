/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryPrograms
public import NLAlib.Eigensolvers.SpectralBisection.BinaryPrescaling
public import NLAlib.Ops.Logic.ViewBlock
public import NLAlib.Ops.Profiles.NearestMachine

/-!
# Stored-word execution of bisection's sign-symmetric binary scaling

The signed component routine is used to prepare the norm input, to normalize the
original matrix and to restore eigenvalues. Its proof allows the exact output alias
used by the last pass and requires the stored exponent to survive the write.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.scaleComponent_writes`: exact word written by a call.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

/-- The finite scalar scale operation requires an integer-valued exponent and rounds once. -/
noncomputable def scaleWord {K : Type} (F : WordFormat K) (x e : K) : Option K :=
  if F.decode e = (⌊F.decode e⌋ : ℤ) then F.round (F.decode x * (2 : ℝ) ^ ⌊F.decode e⌋) else none

/-- The sign convention used in every component pass of the automatic program. -/
noncomputable def signedScaleWord {K : Type} (F : WordFormat K) (x e : K) : Option K :=
  if 0 < F.decode x then scaleWord F x e else (scaleWord F (F.neg x) e).map F.neg

/-- On readable inputs and a representable result, the signed-scaling Ops program writes
its named word result. It preserves the tape and all cells outside that one output. -/
theorem scaleComponent_writes {K : Type} (F : WordFormat K) {τ : Tape K}
    {m : Mem K} {x k y : ℕ × ℕ} {v e w : K} (hx : m.store.get x.1 x.2 = some v)
    (hk : m.store.get k.1 k.2 = some e) (hy : y.2 < m.store.len y.1) (hne : k.1 ≠ y.1)
    (hs : signedScaleWord F v e = some w) :
    Writes .total (SampledBinary.interp F) τ scaleComponent (Env.frame [] [x, k, y])
      (Store.inBlock y.1 y.2 1)
      (fun μ => μ.pos = m.pos ∧ μ.store.get y.1 y.2 = some w) m := by
  let I := SampledBinary.interp F
  have neg : I.IsFn .total (base .neg) (.un fun a => some (F.neg a)) AnyOperands :=
    Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (SampledBinary.functions F) .total
      (base .neg) AnyOperands
  have scaleLaw : I.IsFn .total (binOp .scaleB) (.bin (scaleWord F)) AnyOperands :=
    Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (SampledBinary.functions F) .total
      (binOp .scaleB) AnyOperands
  have cmp : IsCmp F.decode I := by
    intro c d args μ xs hr
    change (μ.readBlocks args c.lens).map _ = _
    rw [hr]; rfl
  let ρ := Env.frame [] [x, k, y]
  have hpos := cmp.test_isPos (d := []) hx
  unfold scaleComponent
  apply writes_ite (ρ := ρ) rfl rfl hpos
  by_cases hp : 0 < F.decode v
  · simp only [signedScaleWord, hp, if_true] at hs
    simp only [hp, decide_true, ite_true]
    apply wp_call_bin scaleLaw rfl rfl rfl trivial hx hk hs hy
    exact ⟨(Store.EqOff.refl _ _).upd ⟨rfl, le_rfl, by omega⟩ _,
      rfl, Store.get_upd_self hy _⟩
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp
      (by simpa [signedScaleWord, hp] using hs : (scaleWord F (F.neg v) e).map F.neg = some w)
    refine (writes_call_un (ρ := ρ) (τ := τ) (md := .total) neg rfl rfl trivial hx rfl hy).seq_le
      le_rfl fun μ hm ⟨hμ, hneg⟩ => ?_
    have hk' : μ.store.get k.1 k.2 = some e := by
      rw [hm.get_eq (fun h => hne h.1)]
      exact hk
    have hy' : y.2 < μ.store.len y.1 := by rwa [hm.len_eq]
    refine Writes.seq_le (writes_call_bin (ρ := ρ) (τ := τ) (md := .total)
      scaleLaw rfl rfl trivial hneg hk' hu ?_) le_rfl fun ν hν ⟨hνp, hscaled⟩ => ?_
    · intro _
      exact ⟨by
        have yl := Store.lt_length_of_get hneg
        have kl := Store.lt_length_of_get hk'
        simpa [Mem.Live] using And.intro yl (And.intro kl yl), hy'⟩
    · apply (writes_call_un (ρ := ρ) (τ := τ) (md := .total) neg rfl rfl trivial hscaled rfl
        (by rwa [hν.len_eq])).mono le_rfl
      exact fun _ _ ⟨hpos', hy''⟩ => ⟨hpos'.trans (hνp.trans hμ), hy''⟩

/-- The componentwise pass scales all words and preserves the tape. The source block may
be disjoint from the output or coincide with it, including in-place eigenvalue scaling. -/
theorem scaleComponents_writes {K : Type} (F : WordFormat K) {τ : Tape K} {m : Mem K}
    {n : ℕ} {x k y : ℕ × ℕ} {v w : ℕ → K} {e : K}
    (hx : m.store.HoldsVec x.1 x.2 n v) (hk : m.store.get k.1 k.2 = some e)
    (hy : y.2 + n ≤ m.store.len y.1) (hxy : x.1 ≠ y.1 ∨ x = y) (hky : k.1 ≠ y.1)
    (hs : ∀ i < n, signedScaleWord F (v i) e = some (w i)) :
    Writes .total (SampledBinary.interp F) τ scaleComponents (Env.frame [n] [x, k, y])
      (Store.inBlock y.1 y.2 n)
      (fun μ => μ.store.HoldsVec y.1 y.2 n w ∧ μ.pos = m.pos) m := by
  apply writes_fill rfl w (fun _ => m.pos) rfl
  intro i hi μ hf _ hpos
  have hx' : μ.store.get x.1 (x.2 + i) = some (v i) := by
    rw [hf.get_eq ?_]
    · exact hx i hi
    · rintro ⟨hb, _, hlt⟩
      rcases hxy with h | rfl
      · exact h hb
      · omega
  have hk' : μ.store.get k.1 k.2 = some e := by
    rw [hf.get_eq (fun h => hky h.1)]
    exact hk
  have hy' : y.2 + i < μ.store.len y.1 := by rw [hf.len_eq]; omega
  have sc := scaleComponent_writes F (τ := τ) (x := (x.1, x.2 + i)) (k := k)
    (y := (y.1, y.2 + i)) hx' hk' hy' hky (hs i hi)
  apply (sc.in_frame rfl rfl ?_).mono le_rfl
  · exact fun _ _ ⟨hp, hw⟩ => ⟨hw, hp.trans hpos⟩
  · simp [Mem.Live, Store.lt_length_of_get hx', Store.lt_length_of_get hk',
      Store.lt_length_of_lt_len hy']

/-- The component loop returns the original memory with the scaled output block replaced.
This exact store equation also applies when the source is the output. -/
theorem scaleComponents_eval {K : Type} (F : WordFormat K) {τ : Tape K} {m : Mem K}
    {n : ℕ} {x k y : ℕ × ℕ} {v w : ℕ → K} {e : K}
    (hx : m.store.HoldsVec x.1 x.2 n v) (hk : m.store.get k.1 k.2 = some e)
    (hy : y.2 + n ≤ m.store.len y.1) (hxy : x.1 ≠ y.1 ∨ x = y) (hky : k.1 ≠ y.1)
    (hs : ∀ i < n, signedScaleWord F (v i) e = some (w i)) :
    eval (SampledBinary.interp F) τ scaleComponents (Env.frame [n] [x, k, y]) m =
      some (m.updBlock y ((List.range n).map w)) := by
  obtain ⟨t, run, fr, words, pos⟩ := scaleComponents_writes F (τ := τ) hx hk hy hxy hky hs
  have hstore := fr.eq_updBlock (Store.holdsVec_iff_readBlock.mp words)
  have ht : t = m.updBlock y ((List.range n).map w) := congrArg₂ Mem.mk hstore pos
  rwa [ht] at run

/-- For an integral exponent, the decoded finite result is the sign-preserving
nearest rounding of the exact scaled value used by the normalization error theorem. -/
theorem signedScaleWord_decode {K : Type} (F : WordFormat K) {x k w : K} {e : ℤ}
    (he : F.decode k = e) (h : signedScaleWord F x k = some w) :
    F.decode w = signedNearest F (F.decode x * (2 : ℝ) ^ e) := by
  have powpos : (0 : ℝ) < 2 ^ e := zpow_pos two_pos _
  have round_word {a : ℝ} {v : K} (hr : F.round a = some v) : v = F.nearest a := by
    unfold WordFormat.round at hr
    split at hr
    · exact Option.some.inj hr.symm
    · contradiction
  by_cases hx : 0 < F.decode x
  · have hs : F.round (F.decode x * (2 : ℝ) ^ e) = some w := by
      simpa [signedScaleWord, hx, scaleWord, he] using h
    rw [round_word hs, signedNearest, if_neg (not_lt.mpr (mul_pos hx powpos).le),
      abs_of_pos (mul_pos hx powpos)]
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp (show
        (F.round (-(F.decode x) * 2 ^ e)).map F.neg = some w by
      simpa [signedScaleWord, hx, scaleWord, he, F.decode_neg] using h)
    rw [F.decode_neg, round_word hv, neg_mul]
    have hnn : 0 ≤ -(F.decode x * 2 ^ e) := by
      have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) powpos.le
      linarith
    rw [← neg_neg (signedNearest F _), ← signedNearest_odd]
    congr 1
    rw [signedNearest, if_neg (not_lt.mpr hnn), abs_of_nonneg hnn]

/-- Every finite-range scaled value has a stored output. The exponent is an exact
integer word and the bound permits ordinary and subnormal rounded results. -/
theorem signedScaleWord_exists {K : Type} (F : WordFormat K) {x k : K} {e : ℤ}
    (hk : F.decode k = e)
    (room : ∃ w, |F.decode x * (2 : ℝ) ^ e| ≤ |F.decode w|) :
    ∃ w, signedScaleWord F x k = some w := by
  obtain ⟨u, hu⟩ := room
  have pos : ∃ w, |F.decode x * (2 : ℝ) ^ e| ≤ |F.decode w| := ⟨u, hu⟩
  have neg : ∃ w, |F.decode (F.neg x) * (2 : ℝ) ^ e| ≤ |F.decode w| := by
    refine ⟨u, ?_⟩
    simpa only [F.decode_neg, neg_mul, abs_neg] using hu
  by_cases hx : 0 < F.decode x
  · simp [signedScaleWord, hx, scaleWord, hk, WordFormat.round]
    simpa only [abs_mul, abs_of_pos (zpow_pos (two_pos : (0 : ℝ) < 2) e)] using pos
  · simp [signedScaleWord, hx, scaleWord, hk, WordFormat.round]
    simpa only [abs_mul, abs_of_pos (zpow_pos (two_pos : (0 : ℝ) < 2) e)] using neg

/-- The scalar-linked maximum-absolute-value routine computes the exact component maximum
on finite words. Only zero, copy, negation and comparisons need to return a word. -/
theorem maxAbs_meets {K : Type} [Inhabited K] (F : WordFormat K) :
    ((maxAbsValue (Op := ScalarOp) (Tst := ScalarIndex.Queries)).link basicTable).Meets
      (SampledBinary.interp F) (maxAbsValueSpec F.decode) := by
  apply Routine.Meets.of_link
  let I := (SampledBinary.interp F).link basicTable
  let M := F.machine
  have hr : F.round 0 = some (F.nearest 0) := by
    have hz : ∃ w, |(0 : ℝ)| ≤ |F.decode w| := ⟨F.zero, by simp⟩
    exact dif_pos hz
  have hzero := F.nearest_le 0 F.zero
  simp only [F.decode_zero, sub_zero, abs_zero, abs_nonpos_iff] at hzero
  apply maxAbsValue_meets_of_primitives (M := M) (I := I) (dec := F.decode) _ _ _ _ F.decode_neg
    (by simpa [M, WordFormat.machine] using hzero)
  · have h := Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (SampledBinary.functions F)
      .total (base (.lit 0)) AnyOperands
    change I.IsFn .total _ (.const (F.nearest ((0 : ℚ) : ℝ))) AnyOperands
    have eqfn : SampledBinary.functions F (base (.lit 0)) = .const (F.nearest 0) := by
      change (WordFn.literal (F.round ((0 : ℚ) : ℝ))).toBlockFn = _
      rw [Rat.cast_zero, hr]; rfl
    rw [eqfn] at h
    rw [Rat.cast_zero]
    exact h
  · exact Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (SampledBinary.functions F)
      .total (base .copy) AnyOperands
  · exact Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (SampledBinary.functions F)
      .total (base .neg) AnyOperands
  · intro c d args μ xs h
    change (μ.readBlocks args c.lens).map _ = _
    rw [h]; rfl

/-- At unit stride the first pass reports the maximum decoded component magnitude.
The input is a packed block and all writes are confined to the peak cell. -/
theorem maxMagnitude_writes {K : Type} [Inhabited K] (F : WordFormat K)
    {τ : Tape K} {m : Mem K} {n : ℕ} {x z : ℕ × ℕ} {xs : List K}
    (hl : m.Live [x, z]) (hz : z.2 < m.store.len z.1) (sep : x.1 ≠ z.1)
    (hx : m.store.readBlock x.1 x.2 n = some xs) :
    Writes .total (SampledBinary.interp F) τ maxMagnitude (Env.frame [n] [x, z])
      (Store.inBlock z.1 z.2 1) (fun μ => μ.pos = m.pos ∧ ∃ peak,
        μ.store.get z.1 z.2 = some peak ∧
          F.decode peak = ‖fun i : Fin n => F.decode (vec xs i.val)‖) m := by
  unfold maxMagnitude
  call (maxAbs_meets F) [n, 1] (x, z) as μ fr pos (vs) hvalue
  case' hcall => exact [xs]
  case' hr =>
    apply Mem.readViews_of_cons _ rfl
    exact (Store.readView_unitStride ..).trans hx
  obtain ⟨w, hw, rfl⟩ := Store.readBlock_one_eq_some.mp hvs
  exact ⟨pos, w, hw, hvalue⟩

end NLAlib.SpectralBisection.BinaryPrograms
