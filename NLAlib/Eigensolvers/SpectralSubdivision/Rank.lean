/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Subspaces.Oblique
public import NLAlib.Matrix.FinitePrecision.EntrywiseRounding
public import NLAlib.Matrix.FinitePrecision.OpsMatrix
public import NLAlib.Eigensolvers.SpectralSubdivision.Split
public import NLAlib.Ops.Logic.IndexLiteral
public import NLAlib.Ops.Logic.Allocation
public import NLAlib.Ops.Logic.Step

/-!
# Rank recovery at a complex spectral cut

The spectral projector for a nonnormal matrix can be oblique. Its trace still equals its
rank. This gives a sufficient precision margin for the rounded real-trace gate used in
`NLAlib.SpectralSubdivision.projectorRank`, including its last rounded subtraction.

## Main results

* `NLAlib.SpectralSubdivision.abs_rank_sub_traceRe_le` bounds the error of the accumulated trace.
* `NLAlib.SpectralSubdivision.rankGate_iff_of_trace_error` gives uniqueness of the accepted rank.
* `NLAlib.SpectralSubdivision.packed_rankGate_iff` applies the gate to the native packed trace.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

variable {F : Type*} {M : FloatMachine F ℝ ℂ} {dec : F → ℝ} {u τ Ω : ℝ} {μM : ℕ → ℝ}

/-- Error of the rounded trace relative to the rank of an oblique projector. The first term
accounts for the approximate projector and the second for left-to-right summation. -/
theorem abs_rank_sub_traceRe_le (hM : M.IsArithAccurate dec u τ Ω μM) (hu : 0 ≤ u)
    (hτ : 0 ≤ τ) {n : ℕ} (hnu : n * u ≤ 1 / 2) {P : Matrix (Fin n) (Fin n) ℂ}
    (hp : IsIdempotentElem P) (X : Matrix (Fin n) (Fin n) (F × F))
    (hΩ : 2 * (∑ i, |dec (X i i).1| + n * τ) ≤ Ω) :
    |(P.rank : ℝ) - dec (M.traceRe X)| ≤ n * specNorm (P - decodeMatrix dec X) +
      2 * n * u * (∑ i, |dec (X i i).1| + n * τ) := by
  have htr : (P.rank : ℝ) = ∑ i, (P i i).re := by
    simpa [Matrix.trace] using (congrArg Complex.re hp.trace_eq_rank).symm
  have hs : |(P.rank : ℝ) - ∑ i, dec (X i i).1| ≤ n * specNorm (P - decodeMatrix dec X) := by
    rw [htr, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, specNorm (P - decodeMatrix dec X) := Finset.sum_le_sum fun i _ =>
        (Complex.abs_re_le_norm ((P - decodeMatrix dec X) i i)).trans
          (norm_apply_le_specNorm _ i i)
      _ = _ := by simp
  exact (abs_sub_le _ _ _).trans
    (add_le_add hs (hM.abs_sum_sub_traceRe_le hu hτ hnu X hΩ))

/-- The comparison used by the rank scan accepts exactly the true rank when the errors in
the trace and the final subtraction fit inside the stored threshold, and that threshold
plus the errors is less than one. The integer candidate must be stored exactly. -/
theorem rankGate_iff_of_trace_error (hM : M.IsArithAccurate dec u τ Ω μM)
    {t w θ : F} {r k : ℕ} {e : ℝ} (ht : |(r : ℝ) - dec t| ≤ e) (hw : dec w = k)
    (hΩ : |dec t - dec w| ≤ Ω)
    (hpass : e + u * max |dec t - dec w| τ ≤ dec θ)
    (hsep : dec θ + (e + u * max |dec t - dec w| τ) < 1) :
    (M.le (M.neg θ) (M.sub t w) = true ∧ M.le (M.sub t w) θ = true) ↔ r = k := by
  have hs := hM.sub t w hΩ
  have ha := abs_le.mp ht
  have hb := abs_le.mp hs
  rw [hM.le_iff, hM.le_iff, hM.dec_neg]
  rw [hw] at hb hpass hsep
  constructor
  · intro h
    rcases lt_trichotomy r k with hlt | he | hgt
    · have hk : (r : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      linarith
    · exact he
    · have hr : (k : ℝ) + 1 ≤ r := by exact_mod_cast hgt
      linarith
  · rintro rfl
    constructor <;> linarith

open Ops

/-- **Rank comparison on stored Ops words.** If projector approximation and trace rounding
together cost at most one eighth, the two comparisons used in the scan accept precisely
the true rank. The subtraction has another eighth of error available, and the stored
one-third threshold may lie anywhere from one quarter to one half.
[Colbrook2026, Section 5.4], for the native left-to-right trace and rounded subtraction. -/
theorem packed_rankGate_iff {K : Type} [Inhabited K] (M : Machine K) (dec : K → ℝ)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (unif : K → ℝ → K) (normal : ℂ → K × K)
    {u τ Ω : ℝ} {μM : ℕ → ℝ} (hM : (M.toFloatMachine dec mm qr unif normal).IsArithAccurate
      dec u τ Ω μM) {n : ℕ} (hu : 0 ≤ u) (hτ : 0 ≤ τ) (hnu : n * u ≤ 1 / 2)
    {P : Matrix (Fin n) (Fin n) ℂ} (hp : IsIdempotentElem P)
    (X : Matrix (Fin n) (Fin n) (K × K))
    (hΩ : 2 * (∑ i, |dec (X i i).1| + n * τ) ≤ Ω)
    (herr : n * specNorm (P - decodeMatrix dec X) +
      2 * n * u * (∑ i, |dec (X i i).1| + n * τ) ≤ 1 / 8)
    (hroom : (n : ℝ) + 1 ≤ Ω) (hsub : u * max ((n : ℝ) + 1) τ ≤ 1 / 8)
    (hθ : 1 / 4 ≤ dec (M.lit (1 / 3)) ∧ dec (M.lit (1 / 3)) ≤ 1 / 2)
    (hnat : IsExactNatLit dec M n) {k : ℕ} (hk : k ≤ n) :
    let t := PairMatrix.traceReF M n (vec ((EntryCodec.pair K).packFinMatrix X)) n
    let diff := dec (M.sub t (M.lit (k : ℚ)))
    (dec (M.neg (M.lit (1 / 3))) ≤ diff ∧ diff ≤ dec (M.lit (1 / 3))) ↔ P.rank = k := by
  let F := M.toFloatMachine dec mm qr unif normal
  let t := F.traceRe X
  have ht : |(P.rank : ℝ) - dec t| ≤ 1 / 8 :=
    (abs_rank_sub_traceRe_le hM hu hτ hnu hp X hΩ).trans herr
  have hRank : (P.rank : ℝ) ≤ n := by exact_mod_cast P.rank_le_width
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hmag : |dec t - dec (M.lit (k : ℚ))| ≤ (n : ℝ) + 1 := by
    rw [hnat k hk]
    have hh := abs_le.mp ht
    apply abs_le.mpr
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) P.rank, Nat.cast_nonneg (α := ℝ) k]
  have hop := (mul_le_mul_of_nonneg_left (max_le_max_right τ hmag) hu).trans hsub
  have hg := rankGate_iff_of_trace_error (M := F) hM (t := t) (θ := M.lit (1 / 3))
    ht (hnat k hk) (hmag.trans hroom) (by linarith [hθ.1]) (by linarith [hθ.2])
  dsimp only
  rw [PairMatrix.traceReF_packFinMatrix (dec := dec) (mm := mm) (qr := qr)
    (unif := unif) (normal := normal)]
  simpa only [t, F, Machine.toFloatMachine, decide_eq_true_eq] using hg

/-- The packed rank scan with budgets fixed before the cut. An ideal idempotent of norm at
most $B$ and stored projector error $\beta$ give a diagonal absolute sum at most
$n(B+\beta)$. The rounding bound for the scalar literal $1/3$ supplies the threshold
interval. Under the displayed bounds precisely the true rank passes.
[Colbrook2026, Section 5.4]. -/
theorem packed_rankGate_iff_of_projector_bound {K : Type} [Inhabited K] {M : Machine K}
    {dec : K → ℝ} {u Ω : ℝ} {μ : ℕ → ℝ} (hstd : StdModel u dec M)
    (hone : dec (M.lit 1) = 1) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω μ mm) (hu : 0 ≤ u) {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℂ} (hp : IsIdempotentElem P) {B β : ℝ}
    (hB : specNorm P ≤ B) (X : Matrix (Fin n) (Fin n) (K × K))
    (hβ : specNorm (P - decodeMatrix dec X) ≤ β) (hΩ : 2 * (n * (B + β)) ≤ Ω)
    (herr : n * β + 2 * n * u * (n * (B + β)) ≤ 1 / 8)
    (hroom : (n : ℝ) + 1 ≤ Ω) (hsub : u * ((n : ℝ) + 1) ≤ 1 / 8)
    (hnat : IsExactNatLit dec M n) {k : ℕ} (hk : k ≤ n) :
    let t := PairMatrix.traceReF M n (vec ((EntryCodec.pair K).packFinMatrix X)) n
    let diff := dec (M.sub t (M.lit (k : ℚ)))
    (dec (M.neg (M.lit (1 / 3))) ≤ diff ∧ diff ≤ dec (M.lit (1 / 3))) ↔ P.rank = k := by
  let unif := fun (w : K) (_ : ℝ) => w
  let normal := fun (_ : ℂ) => (M.lit 0, M.lit 0)
  have hM := hstd.isArithAccurate_toFloatMachine hone mm qr unif normal μ hmul
  have hn := specNorm_add_le P (decodeMatrix dec X - P)
  rw [add_sub_cancel, specNorm_sub_comm (decodeMatrix dec X)] at hn
  have hs : ∑ i, |dec (X i i).1| ≤ n * (B + β) := by
    calc
      _ ≤ ∑ _ : Fin n, (B + β) := Finset.sum_le_sum fun i _ =>
        (Complex.abs_re_le_norm (decodeMatrix dec X i i)).trans
          ((norm_apply_le_specNorm _ i i).trans (hn.trans (add_le_add hB hβ)))
      _ = _ := by simp [mul_add]
  have hθ := hstd.lit (1 / 3)
  norm_num at hθ
  have hu1 : u ≤ 1 / 8 := by
    nlinarith only [hsub, mul_nonneg hu (Nat.cast_nonneg (α := ℝ) n)]
  apply packed_rankGate_iff M dec mm qr unif normal hM hu le_rfl (by nlinarith) hp X
  · simpa only [mul_zero, add_zero] using (mul_le_mul_of_nonneg_left hs (by norm_num)).trans hΩ
  · simp only [mul_zero, add_zero]
    exact (add_le_add (mul_le_mul_of_nonneg_left hβ (by positivity))
      (mul_le_mul_of_nonneg_left hs (by positivity))).trans herr
  · exact hroom
  · simpa only [max_eq_left (by positivity : (0:ℝ) ≤ n + 1)] using hsub
  · constructor <;> linarith [abs_le.mp hθ]
  · exact hnat
  · exact hk

private theorem rankScratch_disjoint {rank bad : ℕ × ℕ} {T i : ℕ}
    (hr : rank.1 < T) (hb : bad.1 < T) (hi : i < 3) :
    Fp.Disj (Store.inBlock rank.1 rank.2 1 ⊔ Store.inBlock bad.1 bad.2 1 ⊔ Store.inBlock T 3 2)
      (Store.inBlock T i 1) := by
  simp only [Fp.disj_sup_left]
  exact ⟨⟨Fp.disj_inBlock_of_ne hr.ne, Fp.disj_inBlock_of_ne hb.ne⟩,
    fun _ _ h₁ h₂ => by have := h₁.2.1; have := h₂.2.2; omega⟩

/-- The packed real-trace routine and the complete candidate scan write the unique
accepted rank and a zero flag. The uniqueness hypothesis is about arithmetic on the
input words and follows from the projector error estimate. -/
theorem projectorRank_writes {K : Type} [Inhabited K] {M : Machine K} {dec : K → ℝ}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K}
    (hS : IsScalar M I) (hL : IsIndexLit M I) (hCast : IsDimensionCast M I) (hCmp : IsCmp dec I)
    {n r : ℕ} (X : Matrix (Fin n) (Fin n) (K × K)) (hr : r ≤ n)
    (hgate : ∀ k ≤ n,
      let t := PairMatrix.traceReF M n (vec ((EntryCodec.pair K).packFinMatrix X)) n
      let d := dec (M.sub t (M.lit (k : ℚ)))
      (dec (M.neg (M.lit (1 / 3))) ≤ d ∧ d ≤ dec (M.lit (1 / 3))) ↔ r = k)
    {m : Mem K} {p rank bad : ℕ × ℕ} (hl : m.Live [p, rank, bad]) (hne : rank.1 ≠ bad.1)
    (hP : m.store.readBlock p.1 p.2 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix X))
    (hrCap : rank.2 < m.store.len rank.1) (hbCap : bad.2 < m.store.len bad.1) :
    Writes .total I τ projectorRank (Env.frame [n] [p, rank, bad])
      (Store.inBlock rank.1 rank.2 1 ⊔ Store.inBlock bad.1 bad.2 1)
      (fun out => out.pos = m.pos ∧ out.store.get rank.1 rank.2 = some (M.lit (r : ℚ)) ∧
        out.store.get bad.1 bad.2 = some (M.lit 0)) m := by
  have hpL := hl p (by simp)
  have hrL := hl rank (by simp)
  have hbL := hl bad (by simp)
  let T := m.store.length
  let F := Store.inBlock rank.1 rank.2 1 ⊔ Store.inBlock bad.1 bad.2 1 ⊔ Store.inBlock T 3 2
  let t := PairMatrix.traceReF M n (vec ((EntryCodec.pair K).packFinMatrix X)) n
  let θ := M.lit (1/3)
  refine writes_allocs_preserving_post (lens := [.const 5]) (ns := [5]) rfl ?_ ?_
  · rintro s s' pos h ⟨hp, h₁, h₂⟩
    exact ⟨hp, ((h _ hrL).2 _).trans h₁, ((h _ hbL).2 _).trans h₂⟩
  intro s hs hlen hBelow
  have htlen : s.len T = 5 := by simpa [T] using hlen 0 (by decide)
  have hP₀ := hBelow.readBlock_of hpL hP
  have hT : T < s.length := by simp [T, hs]
  have hl₀ : (Mem.mk s m.pos).Live [p, (T, 0)] := by simp [Mem.Live, hs]; omega
  have hc₀ : (Mem.mk s m.pos).Room [(T, 0)] [1] := by simp [Mem.Room, htlen]
  have hdis : Fp.Disj (Store.inBlock T 0 1) (Store.inBlock p.1 p.2 (2 * (n * n))) :=
    Fp.disj_inBlock_of_ne (by dsimp [T]; omega)
  call (PairMatrix.traceReRoutine_meets hS) [n] (p, (T, 0)) as m₁ fr₁ hp₁ (words) hpost
  obtain rfl := hpost
  have htrace : m₁.store.get T 0 = some t := by
    simpa [t] using Store.get_of_readBlock hwords (j := 0) (by decide) (M.lit 0)
  refine (writes_call_const (hS (.lit (1/3))) rfl trivial (by room [T])).seq_le (by fp_sub) ?_
  intro m₂ fr₂ ⟨hp₂, hθ⟩
  refine (writes_call_un (hS .neg) rfl rfl trivial hθ rfl (by room [T])).seq_le (by fp_sub) ?_
  intro m₃ fr₃ ⟨hp₃, hnθ⟩
  refine (writes_indexLit hL rfl rfl (by room)).seq_le (by fp_sub) ?_
  intro m₄ fr₄ ⟨hp₄, _⟩
  refine (writes_call_const (hS (.lit 1)) rfl trivial (by room)).seq_le (by fp_sub) ?_
  intro m₅ fr₅ ⟨hp₅, _⟩
  have htrace₅ : m₅.store.get T 0 = some t := by kept [T]
  have hθ₅ : m₅.store.get T 1 = some θ := by kept [T, θ]
  have hnθ₅ : m₅.store.get T 2 = some (M.neg θ) := by kept [T, θ]
  let post := fun i (out : Mem K) => out.pos = m.pos ∧ (r < i →
    out.store.get rank.1 rank.2 = some (M.lit (r : ℚ)) ∧ out.store.get bad.1 bad.2 = some (M.lit 0))
  refine (writes_loop rfl (fun _ => F) (fun _ _ => le_rfl) post
    ⟨hp₅.trans (hp₄.trans (hp₃.trans (hp₂.trans hp₁))), by simp⟩ ?_).mono ?_ ?_
  · intro k hk m' fr ⟨hp, hprev⟩
    have hkeep (i : ℕ) (hi : i < 3) : Fp.Disj F (Store.inBlock T i 1) :=
      rankScratch_disjoint (by room [T]) (by room [T]) hi
    have ht := fr.keep (Store.readsOnly_get _ _ _) (hkeep 0 (by decide)) htrace₅
    have hθ' := fr.keep (Store.readsOnly_get _ _ _) (hkeep 1 (by decide)) hθ₅
    have hnθ' := fr.keep (Store.readsOnly_get _ _ _) (hkeep 2 (by decide)) hnθ₅
    refine (writes_dimensionCast hCast rfl rfl (by room [T])).seq_le (by dsimp [F, T]; fp_sub) ?_
    intro s₁ f₁ ⟨p₁, hword⟩
    refine (writes_call_bin (hS .sub) rfl rfl trivial (by kept [T]) hword rfl
      (fun _ => ⟨by room [T], by room [T]⟩)).seq_le (by dsimp [F, T]; fp_sub) ?_
    intro s₂ f₂ ⟨p₂, hd⟩
    have hpos := p₂.trans (p₁.trans hp)
    have hn₂ : s₂.store.get T 2 = some (M.neg θ) := by kept [T]
    have hθ₂ : s₂.store.get T 1 = some θ := by kept [T]
    have hskip (h : r ≠ k) : post (k+1) s₂ := by
      refine ⟨hpos, fun hlt => ?_⟩
      obtain ⟨hr₀, hb₀⟩ := hprev (by omega)
      exact ⟨by kept [T], by kept [T]⟩
    change s₂.store.get T 4 = some (M.sub t (M.lit (k : ℚ))) at hd
    have gate := hgate k (by omega)
    change (_ ≤ dec (M.sub t (M.lit (k : ℚ))) ∧ dec (M.sub t (M.lit (k : ℚ))) ≤ dec θ ↔ _) at gate
    refine writes_ite rfl rfl (hCmp.test_le hn₂ hd) ?_
    by_cases hlo : dec (M.neg θ) ≤ dec (M.sub t (M.lit (k : ℚ)))
    · simp only [hlo, decide_true, if_true]
      refine writes_ite rfl rfl (hCmp.test_le hd hθ₂) ?_
      by_cases hhi : dec (M.sub t (M.lit (k : ℚ))) ≤ dec θ
      · simp only [hhi, decide_true, if_true]
        obtain rfl := gate.mp ⟨hlo, hhi⟩
        refine (writes_indexLit hL rfl rfl (by room)).seq_le (by dsimp [F]; fp_sub) ?_
        intro s₃ f₃ ⟨p₃, hr₃⟩
        refine (writes_call_const (hS (.lit 0)) rfl trivial (by room)).mono
          (by dsimp [F]; fp_sub) ?_
        intro s₄ f₄ ⟨p₄, hb₄⟩
        exact ⟨p₄.trans (p₃.trans hpos), fun _ => ⟨by kept, hb₄⟩⟩
      · simp only [hhi, decide_false, Bool.false_eq_true, if_false]
        exact (Writes.skip (hskip (fun h => hhi (gate.mpr h).2))).mono bot_le fun _ _ h => h
    · simp only [hlo, decide_false, Bool.false_eq_true, if_false]
      exact (Writes.skip (hskip (fun h => hlo (gate.mpr h).1))).mono bot_le fun _ _ h => h
  · dsimp [F, T]; fp_sub
  · intro _ _ ⟨hp, hout⟩
    exact ⟨hp, hout (by omega)⟩

/-- At a separated cut, a rounded approximation to the ideal idempotent writes its exact
rank and the successful status. The precision and range budgets concern the projector
before the native trace and comparisons run. [Colbrook2026, Section 5.4]. -/
theorem projectorRank_writes_of_projector_bound {K : Type} [Inhabited K] {M : Machine K}
    {dec : K → ℝ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K}
    (hS : IsScalar M I) (hL : IsIndexLit M I) (hCast : IsDimensionCast M I) (hCmp : IsCmp dec I)
    {u Ω : ℝ} {μ : ℕ → ℝ} (hstd : StdModel u dec M)
    (hone : dec (M.lit 1) = 1) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω μ mm) (hu : 0 ≤ u)
    {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hp : IsIdempotentElem P) {B β : ℝ}
    (hB : specNorm P ≤ B) (X : Matrix (Fin n) (Fin n) (K × K))
    (hβ : specNorm (P - decodeMatrix dec X) ≤ β) (hΩ : 2 * (n * (B + β)) ≤ Ω)
    (herr : n * β + 2 * n * u * (n * (B + β)) ≤ 1 / 8)
    (hroom : (n : ℝ) + 1 ≤ Ω) (hsub : u * ((n : ℝ) + 1) ≤ 1 / 8)
    (hnat : IsExactNatLit dec M n)
    {m : Mem K} {p rank bad : ℕ × ℕ} (hl : m.Live [p, rank, bad]) (hne : rank.1 ≠ bad.1)
    (hP : m.store.readBlock p.1 p.2 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix X))
    (hrCap : rank.2 < m.store.len rank.1) (hbCap : bad.2 < m.store.len bad.1) :
    Writes .total I τ projectorRank (Env.frame [n] [p, rank, bad])
      (Store.inBlock rank.1 rank.2 1 ⊔ Store.inBlock bad.1 bad.2 1)
      (fun out => out.pos = m.pos ∧
        out.store.get rank.1 rank.2 = some (M.lit (P.rank : ℚ)) ∧
        out.store.get bad.1 bad.2 = some (M.lit 0)) m := by
  apply projectorRank_writes hS hL hCast hCmp X (by simpa using P.rank_le_width) _ hl hne hP
    hrCap hbCap
  exact fun _ hk => packed_rankGate_iff_of_projector_bound hstd hone mm qr hmul hu hp hB X
    hβ hΩ herr hroom hsub hnat hk

end NLAlib.SpectralSubdivision
