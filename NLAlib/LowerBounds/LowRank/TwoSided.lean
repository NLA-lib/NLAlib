/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowerBounds.LowRank.NuclearMinimax
public import NLAlib.LowerBounds.LowRank.SketchedLowRank

/-!
# Constant-pass low-rank approximation with forward and adjoint products

On symmetric inputs both products use the same matrix. Simulating each pair in two
consecutive slots preserves its pass because the second slot ignores the first response.
When one side is fixed to zero by the schedule, one slot suffices.

## Main results

* `NLAlib.div_lt_of_twoSidedMulVec_frobNorm_of_pass_lt` and
  `NLAlib.div_lt_of_twoSidedMulVec_nuclearNorm_of_pass_lt` transfer the Chebyshev
  minimax bounds to two-sided algorithms with matrix outputs and measurable seeds.
* `NLAlib.div_lt_of_forall_le_measureReal_frobNorm_sub_truncatedSVD_generalizedNystrom_sq_le`
  and `NLAlib.div_lt_of_forall_le_measureReal_frobNorm_sub_truncatedSVD_rsvd_sq_le`
  give sketch width lower bounds for one and two passes, respectively.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace NLAlib.QueryAlgorithm

variable {V β S : Type*} {q : ℕ}

/-- Read complete pairs from a prefix of a sequence of individual responses. -/
def pairHistory {i j : ℕ} (h : 2 * j ≤ i) (u : Fin i → V) : Fin j → V × V :=
  fun a => (u ⟨2 * a.val, by omega⟩, u ⟨2 * a.val + 1, by omega⟩)

/-- Simulate a pair query with two products by the same operator. -/
def splitPairs (alg : QueryAlgorithm (V × V) (V × V) q β) : QueryAlgorithm V V (2 * q) β where
  query i u :=
    let v := alg.query (i / 2) (pairHistory (by omega) u)
    if i % 2 = 0 then v.1 else v.2
  output u := alg.output (pairHistory le_rfl u)

/-- Splitting each pair retains the original pass of both products. -/
theorem IsPassStructured.splitPairs {alg : QueryAlgorithm (V × V) (V × V) q β}
    {pass : ℕ → ℕ} (h : alg.IsPassStructured pass) :
    alg.splitPairs.IsPassStructured (fun i => pass (i / 2)) := by
  refine ⟨fun i j hij => h.monotone (by omega), ?_⟩
  intro i hi u v huv
  have he := h.query_eq (i / 2) (by omega) (pairHistory (by omega) u)
    (pairHistory (by omega) v) (by
      intro a ha
      dsimp [pairHistory]
      exact Prod.ext (huv _ (by simpa using ha)) (huv _ (by
        dsimp
        rwa [show (2 * a.val + 1) / 2 = a.val by omega])))
  simp only [QueryAlgorithm.splitPairs, he]

/-- Joint measurability survives splitting a pair. -/
theorem IsMeasurableFamily.splitPairs [MeasurableSpace V] [MeasurableSpace β] [MeasurableSpace S]
    {alg : S → QueryAlgorithm (V × V) (V × V) q β} (h : IsMeasurableFamily alg) :
    IsMeasurableFamily (fun s => (alg s).splitPairs) := by
  have hm : ∀ {i j : ℕ} (hij : 2 * j ≤ i),
      Measurable fun z : S × (Fin i → V) => (z.1, pairHistory hij z.2) := by
    intro i j hij
    exact measurable_fst.prodMk (measurable_pi_iff.mpr fun a =>
      ((measurable_pi_apply _).comp measurable_snd).prodMk
        ((measurable_pi_apply _).comp measurable_snd))
  refine ⟨fun i hi => ?_, h.measurable_output.comp (hm le_rfl)⟩
  have hv := (h.measurable_query (i / 2) (by omega)).comp (hm (i := i) (by omega))
  simp only [QueryAlgorithm.splitPairs]
  split_ifs
  · exact hv.fst
  · exact hv.snd

private theorem pairHistory_history (alg : QueryAlgorithm (V × V) (V × V) q β)
    (f : V → V) (j : ℕ) :
    ∀ i (h : 2 * j ≤ i), pairHistory h (alg.splitPairs.history f i) =
      alg.history (Prod.map f f) j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro i h
    funext a
    unfold pairHistory
    rw [history_apply, history_apply, history_apply]
    have key (i : ℕ) (hi : i / 2 = a.val) :
        alg.splitPairs.queryAt f i =
          if i % 2 = 0 then (alg.queryAt (Prod.map f f) a).1
          else (alg.queryAt (Prod.map f f) a).2 := by
      have hh := ih (i / 2) (by omega) i (by omega)
      change (if i % 2 = 0 then
        (alg.query (i / 2) (pairHistory _ (alg.splitPairs.history f i))).1
        else (alg.query (i / 2) (pairHistory _ (alg.splitPairs.history f i))).2) = _
      rw [hh, hi]
      rfl
    rw [key _ (by dsimp; omega), key _ (by dsimp; omega)]
    simp [Prod.map, Nat.add_mod]

variable {n : Type*} [Fintype n]

/-- On a symmetric matrix, the split algorithm returns the two-sided output. -/
theorem run_splitPairs (alg : QueryAlgorithm ((n → ℝ) × (n → ℝ)) ((n → ℝ) × (n → ℝ)) q β)
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    alg.splitPairs.run A.mulVec = alg.run (twoSidedMulVec A) := by
  have he : twoSidedMulVec A = Prod.map A.mulVec A.mulVec := by
    funext x
    simp only [twoSidedMulVec, hA.eq, Prod.map]
  rw [he]
  exact congrArg alg.output (pairHistory_history alg A.mulVec q _ le_rfl)

end NLAlib.QueryAlgorithm

namespace NLAlib

variable {k n : Type*} [Fintype k] [Fintype n]

/-- Measurably choose a frame spanning the row space of the truncation, completing
it to exactly the target dimension even on rank-deficient inputs. -/
theorem exists_measurable_truncatedSVD_frame [DecidableEq k]
    (hk : Fintype.card k ≤ Fintype.card n) :
    ∃ Z : Matrix n n ℝ → Matrix n k ℝ, Measurable Z ∧ ∀ A,
      HasOrthonormalCols (Z A) ∧
      truncatedSVD A (Fintype.card k) * Z A * (Z A)ᴴ = truncatedSVD A (Fintype.card k) := by
  classical
  let X := {A : Matrix n n ℝ // A.rank ≤ Fintype.card k}
  let B : Set (X × Matrix n k ℝ) :=
    {z | HasOrthonormalCols z.2 ∧ z.1.val * z.2 * z.2ᴴ = z.1.val}
  have hc : IsClosed B := by
    refine (isClosed_setOf_hasOrthonormalCols.preimage continuous_snd).inter ?_
    exact isClosed_eq (((continuous_subtype_val.comp continuous_fst).matrix_mul
      continuous_snd).matrix_mul continuous_snd.matrix_conjTranspose)
        (continuous_subtype_val.comp continuous_fst)
  have hne : ∀ x, ∃ y, (x, y) ∈ B := by
    intro x
    obtain ⟨Z, hZ, he⟩ :=
      exists_hasOrthonormalCols_mul_mul_conjTranspose_eq_truncatedSVD x.val rfl hk
    exact ⟨Z, hZ, he.trans (truncatedSVD_of_rank_le _ x.property)⟩
  obtain ⟨Z, hZ, he⟩ := hc.exists_measurable_forall_prodMk_mem hne (fun _ =>
    ⟨Set.univ, Filter.univ_mem, _, isCompact_setOf_hasOrthonormalCols, fun _ _ _ h => h.1⟩)
  let T : Matrix n n ℝ → X := fun A => ⟨_, rank_truncatedSVD_le A (Fintype.card k)⟩
  have hT : Measurable T := (measurable_truncatedSVD _).subtype_mk
  exact ⟨Z ∘ T, hZ.comp hT, fun A => he (T A)⟩

private theorem exists_measurable_factors (hk : Fintype.card k ≤ Fintype.card n) :
    ∃ g : Matrix n n ℝ → Matrix n k ℝ × Matrix k n ℝ,
      Measurable g ∧ ∀ A, (g A).1 * (g A).2 = truncatedSVD A (Fintype.card k) := by
  classical
  obtain ⟨Z, hZ, he⟩ := exists_measurable_truncatedSVD_frame hk
  refine ⟨fun A => (truncatedSVD A (Fintype.card k) * Z A, (Z A)ᴴ), ?_, fun A => (he A).2⟩
  exact ((measurable_truncatedSVD _).matrix_mul hZ).prodMk
    (continuous_id.matrix_conjTranspose.measurable.comp hZ)

end NLAlib

namespace NLAlib.QueryAlgorithm

variable {V β S : Type*} [Zero V] {q : ℕ}

/-- At each index the schedule specifies whether the forward component is active.
The other component must vanish for every possible history. -/
def UsesSide {W : Type*} [Zero W] (alg : QueryAlgorithm (V × W) (W × V) q β)
    (forward : ℕ → Bool) : Prop :=
  ∀ i < q, ∀ u, if forward i then (alg.query i u).2 = 0 else (alg.query i u).1 = 0

/-- Restore the inactive zero responses in a scheduled transcript. -/
def restore (forward : ℕ → Bool) {i : ℕ} (u : Fin i → V) : Fin i → V × V :=
  fun j => if forward j then (u j, 0) else (0, u j)

/-- Make one product per index, choosing the component specified by the schedule. -/
def scheduled (alg : QueryAlgorithm (V × V) (V × V) q β) (forward : ℕ → Bool) :
    QueryAlgorithm V V q β where
  query i u := if forward i then (alg.query i (restore forward u)).1
    else (alg.query i (restore forward u)).2
  output u := alg.output (restore forward u)

/-- A fixed choice of sides does not increase the pass count. -/
theorem IsPassStructured.scheduled {alg : QueryAlgorithm (V × V) (V × V) q β}
    {pass : ℕ → ℕ} (h : alg.IsPassStructured pass) (forward : ℕ → Bool) :
    (alg.scheduled forward).IsPassStructured pass := by
  refine ⟨h.monotone, fun i hi u v huv => ?_⟩
  have he := h.query_eq i hi (restore forward u) (restore forward v) (by
    intro j hj
    simp only [restore, huv j hj])
  simp only [QueryAlgorithm.scheduled, he]

/-- A seed-independent schedule preserves joint measurability. -/
theorem IsMeasurableFamily.scheduled [MeasurableSpace V] [MeasurableSpace β] [MeasurableSpace S]
    {alg : S → QueryAlgorithm (V × V) (V × V) q β} (h : IsMeasurableFamily alg)
    (forward : ℕ → Bool) : IsMeasurableFamily (fun s => (alg s).scheduled forward) := by
  have hm (i : ℕ) : Measurable fun z : S × (Fin i → V) => (z.1, restore forward z.2) := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun j => ?_)
    simp only [restore]
    split_ifs
    · exact ((measurable_pi_apply j).comp measurable_snd).prodMk measurable_const
    · exact measurable_const.prodMk ((measurable_pi_apply j).comp measurable_snd)
  refine ⟨fun i hi => ?_, h.measurable_output.comp (hm q)⟩
  have hv := (h.measurable_query i hi).comp (hm i)
  simp only [QueryAlgorithm.scheduled]
  split_ifs
  · exact hv.fst
  · exact hv.snd

/-- Scheduled queries give exactly the same result on a symmetric input. -/
theorem UsesSide.run_scheduled {n : Type*} [Fintype n]
    {alg : QueryAlgorithm ((n → ℝ) × (n → ℝ)) ((n → ℝ) × (n → ℝ)) q β}
    {forward : ℕ → Bool} (h : alg.UsesSide forward) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (alg.scheduled forward).run A.mulVec = alg.run (twoSidedMulVec A) := by
  have he (i : ℕ) (hi : i ≤ q) :
      restore forward ((alg.scheduled forward).history A.mulVec i) =
        alg.history (twoSidedMulVec A) i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      funext j
      have hj := ih j.val j.isLt (by omega)
      have hz := h j.val (by omega) (alg.history (twoSidedMulVec A) j.val)
      simp only [scheduled] at hj
      unfold restore
      rw [history_apply, history_apply]
      simp only [queryAt, scheduled, hj, twoSidedMulVec, hA.eq]
      split_ifs at hz ⊢ <;> simp [hz]
  exact congrArg alg.output (he q le_rfl)

/-- Both sketch algorithms have one active side per index. -/
theorem usesSide_sketchedLowRank {n : Type*} [Fintype n] {l p : ℕ}
    (Ω : Matrix n (Fin l) ℝ) (B : Matrix n (Fin l) ℝ → Matrix n (Fin p) ℝ) :
    (sketchedLowRank Ω B).UsesSide (fun i => if i < l then true else false) := by
  intro i hi u
  by_cases h : i < l
  · simp [sketchedLowRank, SketchedLowRank.probe, h]
  · simp [sketchedLowRank, SketchedLowRank.probe, h, show i - l < p by omega]

end NLAlib.QueryAlgorithm

namespace NLAlib

open QueryAlgorithm

variable {n S : Type*} [Fintype n] [MeasurableSpace S] {q r : ℕ}

private theorem exists_symmetric_simulation
    {alg : S → QueryAlgorithm ((n → ℝ) × (n → ℝ)) ((n → ℝ) × (n → ℝ)) q (Matrix n n ℝ)}
    (halg : IsMeasurableFamily alg) {pass : S → ℕ → ℕ}
    (hpass : ∀ s, (alg s).IsPassStructured (pass s)) (hp : ∀ s, ∀ i < q, pass s i < r)
    {t : ℕ} (ht : t = 2 * q ∨ (t = q ∧ ∃ forward, ∀ s, (alg s).UsesSide forward)) :
    ∃ (sim : S → QueryAlgorithm (n → ℝ) (n → ℝ) t (Matrix n n ℝ)) (p : S → ℕ → ℕ),
      IsMeasurableFamily sim ∧ (∀ s, (sim s).IsPassStructured (p s)) ∧
      (∀ s, ∀ i < t, p s i < r) ∧ ∀ A : Matrix n n ℝ, A.IsHermitian →
        ∀ s, (sim s).run A.mulVec = (alg s).run (twoSidedMulVec A) := by
  rcases ht with rfl | ⟨rfl, forward, h⟩
  · exact ⟨_, _, halg.splitPairs, fun s => (hpass s).splitPairs,
      fun s i hi => hp s (i / 2) (by omega), fun _ hA s => run_splitPairs (alg s) hA⟩
  · exact ⟨_, pass, halg.scheduled forward, fun s => (hpass s).scheduled forward, hp,
      fun _ hA s => (h s).run_scheduled hA⟩

variable {k m : Type*} [Fintype k] [Nonempty k] [Fintype m]

local notation "D" => k ⊕ (Fin (r + 1) × m)

/-- Two-sided Frobenius lower bound for constant passes. On positive semidefinite
inputs of size $k+(r+1)m$ with $m=\lfloor k/(16\varepsilon(r+1)^3)\rfloor$,
suppose the rank-$k$ truncation of a matrix estimate
achieves relative error $1+\varepsilon$ in squared Frobenius norm with probability at least
one half. For $r$ passes and $0<\varepsilon\le 1/(25088(r+1)^3(r+2))$, the product budget
exceeds
$k/(12544(r+1)^3\varepsilon)$. Count two slots per pair or one when the active side
is fixed by the index. For fixed $r$, $\Omega(k/\varepsilon)$ is necessary. -/
theorem div_lt_of_twoSidedMulVec_frobNorm_of_pass_lt
    {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ chebyshevAccuracyBound r)
    (hm : Fintype.card m = ⌊(Fintype.card k : ℝ) / (16 * ε * ((r : ℝ) + 1) ^ 3)⌋₊)
    {alg : S → QueryAlgorithm ((D → ℝ) × (D → ℝ)) ((D → ℝ) × (D → ℝ)) q (Matrix D D ℝ)}
    (halg : IsMeasurableFamily alg) {pass : S → ℕ → ℕ}
    (hpass : ∀ s, (alg s).IsPassStructured (pass s)) (hp : ∀ s, ∀ i < q, pass s i < r)
    {t : ℕ} (ht : t = 2 * q ∨ (t = q ∧ ∃ forward, ∀ s, (alg s).UsesSide forward))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hsucc : ∀ A : Matrix D D ℝ, A.PosSemidef → 1 / 2 ≤ ρ.real {s |
      frobNorm (A - truncatedSVD ((alg s).run (twoSidedMulVec A)) (Fintype.card k)) ^ 2 ≤
        (1 + ε) * frobNorm (A - truncatedSVD A (Fintype.card k)) ^ 2}) :
    Fintype.card k / (chebyshevQueryFactor r * ε) < t := by
  obtain ⟨sim, p, hsim, hps, hpr, he⟩ := exists_symmetric_simulation halg hpass hp ht
  obtain ⟨g, hg, hprod⟩ := exists_measurable_factors (k := k) (n := D) (by simp)
  refine div_chebyshevQueryFactor_mul_lt_of_forall_le_measureReal_frobNorm_sub_mul_sq_le_of_pass_lt
    hε hεr hm (hsim.mapOutput hg) (fun s => (hps s).mapOutput g) hpr ρ ?_
  intro A hA
  simpa only [run_mapOutput, hprod, he A hA.isHermitian] using hsucc A hA

/-- Two-sided nuclear lower bound for constant passes. On positive semidefinite
inputs of size $k+(r+1)m$ with $m=\lfloor k/(16\varepsilon(r+1)^3)\rfloor$,
suppose the rank-$k$ truncation of a matrix estimate
achieves relative error $1+\varepsilon$ in nuclear norm with probability at least
one half. For $r$ passes and $0<\varepsilon\le 1/(25088(r+1)^3(r+2))$, the product budget
exceeds
$k/(12544(r+1)^3\varepsilon)$. Count two slots per pair or one when the active side
is fixed by the index. For fixed $r$, $\Omega(k/\varepsilon)$ is necessary. -/
theorem div_lt_of_twoSidedMulVec_nuclearNorm_of_pass_lt
    {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ chebyshevAccuracyBound r)
    (hm : Fintype.card m = ⌊(Fintype.card k : ℝ) / (16 * ε * ((r : ℝ) + 1) ^ 3)⌋₊)
    {alg : S → QueryAlgorithm ((D → ℝ) × (D → ℝ)) ((D → ℝ) × (D → ℝ)) q (Matrix D D ℝ)}
    (halg : IsMeasurableFamily alg) {pass : S → ℕ → ℕ}
    (hpass : ∀ s, (alg s).IsPassStructured (pass s)) (hp : ∀ s, ∀ i < q, pass s i < r)
    {t : ℕ} (ht : t = 2 * q ∨ (t = q ∧ ∃ forward, ∀ s, (alg s).UsesSide forward))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hsucc : ∀ A : Matrix D D ℝ, A.PosSemidef → 1 / 2 ≤ ρ.real {s |
      nuclearNorm (A - truncatedSVD ((alg s).run (twoSidedMulVec A)) (Fintype.card k)) ≤
        (1 + ε) * nuclearNorm (A - truncatedSVD A (Fintype.card k))}) :
    Fintype.card k / (chebyshevQueryFactor r * ε) < t := by
  obtain ⟨sim, p, hsim, hps, hpr, he⟩ := exists_symmetric_simulation halg hpass hp ht
  obtain ⟨g, hg, hprod⟩ := exists_measurable_factors (k := k) (n := D) (by simp)
  refine div_chebyshevQueryFactor_mul_lt_of_forall_le_measureReal_nuclearNorm_sub_mul_le_of_pass_lt
    hε hεr hm (hsim.mapOutput hg) (fun s => (hps s).mapOutput g) hpr ρ ?_
  intro A hA
  simpa only [run_mapOutput, hprod, he A hA.isHermitian] using hsucc A hA

local notation "D₁" => k ⊕ (Fin 2 × m)
local notation "D₂" => k ⊕ (Fin 3 × m)

/-- For rank-$k$ truncated generalized Nyström, a uniform squared Frobenius relative
guarantee with probability at least one half on positive semidefinite inputs forces a
lower bound on the sum of the two sketch widths. The tests may be dependent. -/
theorem div_lt_of_forall_le_measureReal_frobNorm_sub_truncatedSVD_generalizedNystrom_sq_le
    {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ chebyshevAccuracyBound 1)
    (hm : Fintype.card m = ⌊(Fintype.card k : ℝ) / (16 * ε * ((1 : ℝ) + 1) ^ 3)⌋₊)
    {l p : ℕ} {X : S → Matrix D₁ (Fin l) ℝ} {P : S → Matrix D₁ (Fin p) ℝ}
    (hX : Measurable X) (hP : Measurable P) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hsucc : ∀ A : Matrix D₁ D₁ ℝ, A.PosSemidef → 1 / 2 ≤ ρ.real {s |
      frobNorm (A - truncatedSVD (generalizedNystrom A (X s) (P s)) (Fintype.card k)) ^ 2 ≤
        (1 + ε) * frobNorm (A - truncatedSVD A (Fintype.card k)) ^ 2}) :
    Fintype.card k / (chebyshevQueryFactor 1 * ε) < (l : ℝ) + p := by
  rw [← Nat.cast_add]
  refine div_lt_of_twoSidedMulVec_frobNorm_of_pass_lt (r := 1) hε hεr (by simpa using hm)
    (isMeasurableFamily_generalizedNystromQueries hX hP) (pass := fun _ _ => 0)
    (fun s => (isPassStructured_zero_iff_isNonAdaptive _).mpr
      (isNonAdaptive_generalizedNystromQueries (X s) (P s))) (fun _ _ _ => Nat.zero_lt_one)
    (Or.inr ⟨rfl, _, fun s => usesSide_sketchedLowRank (X s) (fun _ => P s)⟩) ρ ?_
  intro A hA
  simpa only [run_generalizedNystromQueries] using hsucc A hA

/-- For rank-$k$ truncated randomized SVD, a uniform squared Frobenius relative guarantee
with probability at least one half on positive semidefinite inputs forces a lower bound
on twice the sketch width, counting the forward and adjoint passes. -/
theorem div_lt_of_forall_le_measureReal_frobNorm_sub_truncatedSVD_rsvd_sq_le
    {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ chebyshevAccuracyBound 2)
    (hm : Fintype.card m = ⌊(Fintype.card k : ℝ) / (16 * ε * ((2 : ℝ) + 1) ^ 3)⌋₊)
    {l : ℕ} {X : S → Matrix D₂ (Fin l) ℝ}
    (hX : Measurable X) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hsucc : ∀ A : Matrix D₂ D₂ ℝ, A.PosSemidef → 1 / 2 ≤ ρ.real {s |
      frobNorm (A - truncatedSVD (rsvd A (X s)) (Fintype.card k)) ^ 2 ≤
        (1 + ε) * frobNorm (A - truncatedSVD A (Fintype.card k)) ^ 2}) :
    Fintype.card k / (chebyshevQueryFactor 2 * ε) < 2 * (l : ℝ) := by
  rw [two_mul, ← Nat.cast_add]
  refine div_lt_of_twoSidedMulVec_frobNorm_of_pass_lt (r := 2) hε hεr (by simpa using hm)
    (isMeasurableFamily_rsvdQueries D₂ hX) (pass := fun _ i => if i < l then 0 else 1)
    (fun s => isPassStructured_sketchedLowRank (X s) id) (by intros; split <;> omega)
    (Or.inr ⟨rfl, _, fun s => usesSide_sketchedLowRank (X s) id⟩) ρ ?_
  intro A hA
  simpa only [run_rsvdQueries] using hsucc A hA

end NLAlib
