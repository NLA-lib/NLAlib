/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticGuarantee
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticComposition

/-!
# Inputs at the automatic solver's inner call

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.tailEntry_inputs` identifies the
  normalized matrix and computed parameters in the live caller buffers.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic

open Ops

/-- The two doublings, normalization and parameter selection inside the nonzero branch. -/
def setupStages : Stmt DenseOp ScalarIndex.Queries :=
  match nonzeroBody with
  | .seq s (.seq t (.seq v (.seq w _))) => .seq s (.seq t (.seq v w))
  | _ => .abort

/-- Evaluate the actual deterministic prefix and retain the live buffers at the
entrance to the solver suffix. Zero-branch executions have no such entry. -/
def tailEntry (I : Interp DenseOp ScalarIndex.Queries ℝ) (τ : Tape ℝ)
    (n a b : ℕ) (m : Mem ℝ) : Option (Mem ℝ) := do
  let v ← eval I τ (Schur.frobNormStage (O := DenseOp) (Q := ScalarIndex.Queries))
    (Env.frame [n] [(0, 0), (5, 0)]) ⟨m.store.push 1, m.pos⟩
  let zero ← I.test (Has.inj CmpTst.isZero) [] [(5, 0)] v
  if zero then none else
    eval I τ setupStages ⟨[n, a, b, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩
      ⟨(((v.store.push 1).push (2*n*n)).push 3).push 2, v.pos⟩

private theorem setupStages_writes {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) {n a b : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    {δ p z : ℝ} {par lim : List ℝ} {τ : Tape ℝ} {m : Mem ℝ}
    (hlen : m.store.length = 10) (hA : HoldsMatrix (0, 0) A m.store)
    (hd : m.store.get 1 0 = some δ) (hp : m.store.get 2 0 = some p)
    (hz : m.store.get 5 0 = some z) (sroom : 1 ≤ m.store.len 6)
    (broom : 2 * n * n ≤ m.store.len 7)
    (proom : 3 ≤ m.store.len 8) (lroom : 2 ≤ m.store.len 9)
    (norm : ∀ t : Mem ℝ, HoldsMatrix (0, 0) A t.store →
      t.store.get 6 0 = some (M.add (M.add z z) (M.add z z)) → 2 * n * n ≤ t.store.len 7 →
      Writes .total I τ normalize (Env.frame [2 * n * n] [(0, 0), (6, 0), (7, 0)])
        (Store.inBlock 7 0 (2 * n * n))
        (fun v => HoldsMatrix (7, 0) B v.store ∧ v.pos = t.pos) t)
    (parameters : ∀ t : Mem ℝ, t.store.length = 10 → t.store.get 1 0 = some δ →
      t.store.get 2 0 = some p → 3 ≤ t.store.len 8 → 2 ≤ t.store.len 9 →
      Writes .total I τ schedule
        (Env.frame [n, 32 * (n + a + b + 16)] [(1, 0), (2, 0), (8, 0), (9, 0), (9, 1)])
        (Store.inBlock 8 0 3 ⊔ Store.inBlock 9 0 2)
        (fun v => v.store.readBlock 8 0 3 = some par ∧
          v.store.readBlock 9 0 2 = some lim ∧ v.pos = t.pos) t)
    : Writes .total I τ setupStages ⟨[n, a, b, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩
        (Fp.above 3) (fun t => t.store.length = 10 ∧ HoldsMatrix (7, 0) B t.store ∧
          t.store.readBlock 8 0 3 = some par ∧ t.store.readBlock 9 0 2 = some lim) m := by
  let ρ : Env := ⟨[n, a, b, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩
  have le6 : Store.inBlock 6 0 1 ≤ Fp.above 3 := fun i j h => by
    rcases h with ⟨rfl, _, _⟩; norm_num [Fp.above]
  unfold setupStages nonzeroBody
  refine (writes_call_bin (ρ := ρ) (τ := τ) (md := .total) (hS .add)
    (x := (5, 0)) (y := (5, 0)) (z := (6, 0)) rfl rfl trivial hz hz rfl
    (fun _ => ⟨by simp [Mem.Live, hlen], sroom⟩)).seq_le le6 fun t ht ⟨pt, rt⟩ => ?_
  refine (writes_call_bin (ρ := ρ) (τ := τ) (md := .total) (hS .add)
    (x := (6, 0)) (y := (6, 0)) (z := (6, 0)) rfl rfl trivial rt rt rfl
    (fun _ => ⟨by simp [Mem.Live, ht.length_eq, hlen], by rw [ht.len_eq]; exact sroom⟩)).seq_le
      le6 fun v hv ⟨pv, scale⟩ => ?_
  have ha := (hA.of_eqOff ht (Fp.disj_inBlock_of_ne (by decide))).of_eqOff hv
    (Fp.disj_inBlock_of_ne (by decide))
  have vn := norm v ha scale (by rwa [hv.len_eq, ht.len_eq])
  refine (vn.in_frame rfl rfl (by simp [Mem.Live, hv.length_eq, ht.length_eq, hlen])).seq_le
    (fun i j h => by rcases h with ⟨rfl, _, _⟩; norm_num [Fp.above]) fun w hw ⟨Bwords, pw⟩ => ?_
  have wl : w.store.length = 10 := hw.length_eq.trans (hv.length_eq.trans (ht.length_eq.trans hlen))
  have pr := parameters w wl
    (by rw [hw.get_eq (by simp [Store.inBlock]), hv.get_eq (by simp [Store.inBlock]),
            ht.get_eq (by simp [Store.inBlock])]; exact hd)
    (by rw [hw.get_eq (by simp [Store.inBlock]), hv.get_eq (by simp [Store.inBlock]),
            ht.get_eq (by simp [Store.inBlock])]; exact hp)
    (by rwa [hw.len_eq, hv.len_eq, ht.len_eq]) (by rwa [hw.len_eq, hv.len_eq, ht.len_eq])
  refine (pr.in_frame rfl rfl (by simp [Mem.Live, wl])).mono
    (fun i j h => by rcases h with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> norm_num [Fp.above])
    fun t' ht' ⟨params, limits, pt'⟩ => ?_
  exact ⟨ht'.length_eq.trans wl, Bwords.of_eqOff ht' (by
    rw [Fp.disj_sup_left]; constructor <;> apply Fp.disj_inBlock_of_ne <;> decide), params, limits⟩

/-- A visit to the inner solver starts with a packed matrix, three parameter
words, and the two limits actually produced by the schedule. -/
theorem tailEntry_inputs {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) (hC : IsCmp id I) {n a b : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {δ p ε β l c : ℝ} {τ : Tape ℝ} {entry : Mem ℝ}
    (par : ScheduleWrites I n a b δ p ε β l c)
    (hit : tailEntry I τ n a b (memory A δ p) = some entry) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, entry.store.length = 10 ∧
      HoldsMatrix (7, 0) B entry.store ∧ entry.store.readBlock 8 0 3 = some [1, ε, β] ∧
      entry.store.readBlock 9 0 2 = some [l, c] := by
  let m := memory A δ p
  let ms : Mem ℝ := ⟨m.store.push 1, m.pos⟩
  have hms : ms.store.length = 6 := rfl
  have live : ms.Live [(0, 0), (5, 0)] := by simp [Mem.Live, hms]
  have hA := (memory_holdsMatrix A δ p).of_below (Store.below_push _ 1) (by change 0 < 5; decide)
  have hz : 0 < ms.store.len 5 := by change 0 < 1; decide
  obtain ⟨v, ran, fr, _, read⟩ := FrobeniusScaling.frobNormStage_writes_word
    (τ := τ) (a := (0, 0)) (z := (5, 0)) hS live hA hz
  let t : Mem ℝ := ⟨(((v.store.push 1).push (2*n*n)).push 3).push 2, v.pos⟩
  have len : v.store.length = 6 := fr.length_eq.trans hms
  have tl : t.store.length = 10 := by simp [t, Store.length_push, len]
  have keep : Store.Below 6 v.store t.store := by
    apply (Store.below_push _ 1).mono (by omega : 6 ≤ v.store.length) |>.trans
    apply (Store.below_push _ (2*n*n)).mono (by simp [Store.length_push, len]) |>.trans
    apply (Store.below_push _ 3).mono (by simp [Store.length_push, len]) |>.trans
    exact (Store.below_push _ 2).mono (by simp [Store.length_push, len])
  let z := FrobeniusScaling.normWord M A
  let scale := M.add (M.add z z) (M.add z z)
  let B := normalizedMatrix M scale A
  have size (k : ℕ) (hk : k < 4) :
      t.store.len (6+k) = [1, 2*n*n, 3, 2][k]'(by simpa using hk) := by
    interval_cases k <;>
      simp [t, Store.len, Store.push, len]
  have whole := setupStages_writes (A := A) (B := B) (z := z) hS tl
    ((hA.of_eqOff fr (Fp.disj_inBlock_of_ne (by decide))).of_below keep (by decide))
    ((keep.get_of (by decide : 1 < 6)) (by rw [fr.get_eq (by simp [Store.inBlock])]; rfl))
    ((keep.get_of (by decide : 2 < 6)) (by rw [fr.get_eq (by simp [Store.inBlock])]; rfl))
    (keep.get_of (by decide : 5 < 6) read)
    (size 0 (by decide)).ge (size 1 (by decide)).ge (size 2 (by decide)).ge (size 3 (by decide)).ge
    (fun t' mat scale' room => by
      simpa only [Nat.mul_assoc, Nat.zero_add] using
        normalize_writes (τ := τ) hS hC (k := (6, 0)) (y := (7, 0)) mat scale'
          (by simpa only [Nat.mul_assoc, Nat.zero_add] using room) (by decide) (by decide))
    (par τ)
  obtain ⟨out, ho, _, hout⟩ := wp_total_iff.mp whole
  unfold tailEntry at hit
  rw [ran] at hit
  dsimp only [Bind.bind, Option.bind] at hit
  cases hh : I.test (Has.inj CmpTst.isZero) [] [(5, 0)] v with
  | none => simp [hh] at hit
  | some ztest =>
    cases ztest <;> simp only [hh] at hit <;> try contradiction
    cases Option.some.inj (hit.symm.trans ho)
    exact ⟨B, hout⟩

private def afterNorm : SingleCall DenseOp ScalarIndex.Queries :=
  match Composition.denseContext with
  | .alloc _ _ (.before _ (.otherwise _ _ _ _ c)) => c
  | _ => .hole

private def afterSetup : SingleCall DenseOp ScalarIndex.Queries :=
  match afterNorm with
  | .alloc _ _ (.alloc _ _ (.alloc _ _ (.alloc _ _
      (.before _ (.before _ (.before _ (.before _ c))))))) => c
  | _ => .hole

private def beforeSetup : SingleCall DenseOp ScalarIndex.Queries :=
  match afterNorm with
  | .alloc _ _ (.alloc _ _ (.alloc _ _ (.alloc _ _ c))) => c
  | _ => .hole

private theorem setup_assoc (I : Interp DenseOp ScalarIndex.Queries ℝ) (τ : Tape ℝ)
    (ρ : Env) (m : Mem ℝ) :
    beforeSetup.firstEntry I τ ρ m =
      (eval I τ setupStages ρ m).bind (afterSetup.firstEntry I τ ρ) := by
  have assoc (w x y z : Stmt DenseOp ScalarIndex.Queries) (c : SingleCall _ _) :
      (SingleCall.before w (.before x (.before y (.before z c)))).firstEntry I τ ρ m =
        (eval I τ (.seq w (.seq x (.seq y z))) ρ m).bind (c.firstEntry I τ ρ) := by
    simp only [SingleCall.firstEntry, eval, Option.bind_assoc]
  apply assoc

private theorem afterNorm_entry (I : Interp DenseOp ScalarIndex.Queries ℝ) (τ : Tape ℝ)
    (n a b : ℕ) (v : Mem ℝ) (hlen : v.store.length = 6) :
    let ρ : Env := ⟨[n, a, b, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩
    let t : Mem ℝ := ⟨(((v.store.push 1).push (2*n*n)).push 3).push 2, v.pos⟩
    afterNorm.firstEntry I τ ⟨[n, a, b, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5]⟩ v =
      (eval I τ setupStages ρ t).bind (afterSetup.firstEntry I τ ρ) := by
  let ρ : Env := ⟨[n, a, b, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5]⟩
  let t : Mem ℝ := ⟨(((v.store.push 1).push (2*n*n)).push 3).push 2, v.pos⟩
  change beforeSetup.firstEntry I τ ((((ρ.pushBuf v.store.length).pushBuf
    (v.store.push 1).length).pushBuf ((v.store.push 1).push (2*n*n)).length).pushBuf
    (((v.store.push 1).push (2*n*n)).push 3).length) t = _
  simp only [Store.length_push, hlen]
  apply setup_assoc

private theorem afterSetup_entry {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hQ : IndexQueries id I) (τ : Tape ℝ) {n a b : ℕ} {l c : ℝ} {m : Mem ℝ}
    (length : m.store.length = 10) (lims : m.store.readBlock 9 0 2 = some [l, c])
    (fits : LimitsFit n a b l c) :
    afterSetup.firstEntry I τ ⟨[n, a, b, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩ m =
      some (Env.frame [n, ⌊l⌋₊, ⌊c⌋₊] [(7, 0), (8, 0), (3, 0), (4, 0)], m) := by
  have hreadL := (Store.readBlock_eq_some_iff.mp lims).2 0 (by decide)
  have hreadC := (Store.readBlock_eq_some_iff.mp lims).2 1 (by decide)
  obtain ⟨hl, lb, hc, cb⟩ := fits
  have left := hQ.unsigned.index_eq (m := m) (x := (9, 0)) hreadL hl
  have right := hQ.unsigned.index_eq (m := m) (x := (9, 1)) hreadC hc
  change (if m.Live [(7, 0), (8, 0), (9, 0), (6, 0), (3, 0), (4, 0)] then
    (I.index (Has.inj IdxTst.toNat) [(9, 0)] m).bind (fun l =>
      if l ≤ n+a+32 then (I.index (Has.inj IdxTst.toNat) [(9, 1)] m).bind (fun c =>
        if c ≤ 16*a+32*n+8*b+512 then
          if m.Live [(7, 0), (8, 0), (3, 0), (4, 0)] then
            some (Env.frame [n, l, c] [(7, 0), (8, 0), (3, 0), (4, 0)], m)
          else none
        else none) else none) else none) = _
  simp [Mem.Live, length, left, right, lb, cb]

private theorem entry_prefix (I : Interp DenseOp ScalarIndex.Queries ℝ) (τ : Tape ℝ)
    {n : ℕ} (a b : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (δ p : ℝ) :
    let m := memory A δ p
    let ms : Mem ℝ := ⟨m.store.push 1, m.pos⟩
    Composition.denseContext.firstEntry I τ (Program.environment (b := 5) ![n, a, b]) m =
    ((eval I τ (Schur.frobNormStage (O := DenseOp) (Q := ScalarIndex.Queries))
    (Env.frame [n] [(0, 0), (5, 0)]) ms).bind (fun v =>
      (I.test (Has.inj CmpTst.isZero) [] [(5, 0)] v).bind (fun zero =>
        if zero then none else afterNorm.firstEntry I τ
          ⟨[n, a, b, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5]⟩ v))) := by rfl

private theorem through_setup {X Y Z : Type} {pre : Option X} {v : X}
    {test : X → Option Bool} {branch : X → Option Z} {setup : X → Option Y}
    {finish : Y → Option Z} {result : Z} (ran : pre = some v)
    (split : branch v = (setup v).bind finish)
    (hit : (pre.bind fun x => (test x).bind fun z => if z then none else branch x) = some result) :
    ∃ y, (pre.bind fun x => (test x).bind fun z => if z then none else setup x) = some y ∧
      finish y = some result := by
  subst pre
  cases ht : test v with
  | none => simp [ht] at hit
  | some z =>
    cases z <;> simp only [ht, Option.bind_some] at hit <;> try contradiction
    obtain ⟨y, hs, hf⟩ := Option.bind_eq_some_iff.mp (split.symm.trans hit)
    exact ⟨y, by simp [ht, hs], hf⟩

/-- On reaching bisection, the driver uses the two computed floors and passes the
normalized matrix and the three stored solver parameters at their actual offsets. -/
theorem firstEntry_inputs {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) (hC : IsCmp id I) (hQ : IndexQueries id I) {n a b : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {δ p ε β l c : ℝ} {τ : Tape ℝ} {ρ : Env} {entry : Mem ℝ}
    (par : ScheduleWrites I n a b δ p ε β l c) (fits : LimitsFit n a b l c)
    (hit : Composition.denseContext.firstEntry I τ (Program.environment (b := 5) ![n, a, b])
      (memory A δ p) = some (ρ, entry)) :
    ρ = Env.frame [n, ⌊l⌋₊, ⌊c⌋₊] [(7, 0), (8, 0), (3, 0), (4, 0)] ∧
      ∃ B : Matrix (Fin n) (Fin n) ℂ, entry.store.length = 10 ∧
        HoldsMatrix (7, 0) B entry.store ∧ entry.store.readBlock 8 0 3 = some [1, ε, β] := by
  let m := memory A δ p
  let ms : Mem ℝ := ⟨m.store.push 1, m.pos⟩
  have hms : ms.store.length = 6 := rfl
  have live : ms.Live [(0, 0), (5, 0)] := by simp [Mem.Live, hms]
  have hA := (memory_holdsMatrix A δ p).of_below (Store.below_push _ 1) (by change 0 < 5; decide)
  have hz : 0 < ms.store.len 5 := by change 0 < 1; decide
  obtain ⟨v, ran, fr, _, _⟩ := FrobeniusScaling.frobNormStage_writes_word
    (τ := τ) (a := (0, 0)) (z := (5, 0)) hS live hA hz
  have len : v.store.length = 6 := fr.length_eq.trans hms
  let ρs : Env := ⟨[n, a, b, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩
  obtain ⟨out, he, hr⟩ := through_setup
    (setup := fun v : Mem ℝ => eval I τ setupStages ρs
      ⟨(((v.store.push 1).push (2*n*n)).push 3).push 2, v.pos⟩)
    (finish := afterSetup.firstEntry I τ ρs) (test := fun v =>
    I.test (Has.inj CmpTst.isZero) [] [(5, 0)] v) ran (afterNorm_entry I τ n a b v len)
    ((entry_prefix I τ a b A δ p).symm.trans hit)
  obtain ⟨B, length, mat, pars, lims⟩ :=
    tailEntry_inputs hS hC A par (show tailEntry I τ n a b (memory A δ p) = some out from he)
  have eq := (afterSetup_entry hQ τ length lims fits).symm.trans hr
  obtain ⟨envEq, memEq⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨envEq.symm, B, memEq ▸ length, memEq ▸ mat, memEq ▸ pars⟩

end NLAlib.SpectralBisection.RelativeAutomatic
