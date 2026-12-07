/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.NativeRounds

/-!
# Success probability of the complete traversal

All rounds operate on the matrices and metadata left by preceding rounds. The first
successful singleton partition supplies the final factors. At the cap every surviving
partition is a singleton partition.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_bad_traversal_le` bounds failure of the entire
  perturbation-to-completion traversal by its initialization exception and its sketch budget.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision
open Ops MeasureTheory ProbabilityTheory
open scoped Matrix

/-- The native buffers and numerical invariant, or an accurate completed return frozen
by subsequent flag tests. Spectral and grid data need only exist for a reached memory. -/
def ValidRound {K : Type} (M : Machine K) (dec : K → ℝ) {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s δ u : ℝ) (j : ℕ) (m : Mem K) : Prop :=
  (8 < m.store.length ∧ n + 1 ≤ m.store.len 5 ∧ 2 * (n + 1) ≤ m.store.len 6 ∧
    0 < m.store.len 8 ∧ ∃ root : SubdivisionRoot dec A s δ u,
      Nonempty (LevelState (M := M) root j m.store)) ∨ FinishedSchur M dec A δ m

private theorem finished_of_singletons {K : Type} {M : Machine K} {dec : K → ℝ} {n j : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {s u : ℝ} {δ p : ℚ} {m : Mem K}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2)
    (hs : s = (2 : ℝ) ^ schedule?.ceilLog (64 * (n + 1 : ℕ) / (δ * p)))
    (normA : specNorm A ≤ 1) (hz : dec (M.lit 0) = 0)
    (cap : j ≤ (conservativeSchedule (n + 1) δ p).depth)
    {root : SubdivisionRoot dec A s δ u} (D : LevelState (M := M) root j m.store)
    (singleton : ∀ a ∈ D.blocks, a.2 = 1) : FinishedSchur M dec A δ m := by
  have lim := conservativeSchedule_accuracy_budget (Nat.succ_pos n) hδ hδ' hp hp' cap
  change 34 * j * ((n + 1 : ℕ) : ℝ) / ((2:ℝ) ^ _) ^ 150 ≤ (δ:ℝ)/4 ∧ _ at lim
  refine ⟨D.completed singleton hz normA (by exact_mod_cast hδ.le)
    (by simpa using (Rat.cast_le (K := ℝ)).mpr hδ'.le) ?_ ?_ _,D.flag,?_⟩
  · rw [hs]; exact lim.2.1
  · rw [hs]; simpa only [Nat.cast_succ] using lim.1
  · simpa only [if_pos singleton] using D.doneFlag

/-- From the actual initialization and its root failure bound, all guarded levels and
the final completion branch together cost at most one additional `N/s^6` per level.
The original input is unrestricted apart from normalization. -/
theorem measureReal_bad_traversal_le {K W Ωs : Type} [Inhabited K] [Countable W]
    [MeasurableSpace Ωs] [MeasurableSpace W] [MeasurableSingletonClass W]
    {μ : Measure Ωs} {law : ℕ → Measure ℝ} {ξ : Ωs → Tape ℝ} (ht : IsTapeLaw law μ ξ)
    (gauss : law Stream.gauss = gaussianReal 0 1) (round : ℝ → W) (decode : W → K)
    (hr : Measurable round) {M : Machine K} {dec : K → ℝ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    (F : DenseOp → BlockFn K) (calls : I.call = (Interp.ofFns (Tst := CmpTst ⊕ IdxTst) F).call)
    {mm : MatMulMap (K × K)} {qr : QRMap (K × K)} {solve : RightUpperSolve K (K × K)}
    {u Ω : ℝ} {price : ℕ → ℝ} (hm : StdModel u dec M) (one : dec (M.lit 1) = 1)
    (half : dec (M.lit (1 / 2)) = 1 / 2) (hS : IsScalar M I) (cmp : IsCmp dec I)
    (lit : IsIndexLit M I) (copy : IsIndexCopy I) (cast : IsDimensionCast M I)
    (nat : IsToNat dec I) (sample : IsSample I) (mul : IsMatrixMul (EntryCodec.pair K) mm I)
    (qrOp : IsMatrixQR (EntryCodec.pair K) qr I) (tr : IsMatrixTrsm (EntryCodec.pair K) solve I)
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω price mm)
    (hqr : IsQRErr (decodeComplex dec) u 0 Ω price qr)
    (htr : IsTrsmErr (decodeComplex dec) (fun f => dec f = 0) u 0 Ω price solve)
    {n : ℕ} {δ p : ℚ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (normA : specNorm A ≤ 1)
    (m : Mem K) (exactN : IsExactNatLit dec M (n + 1)) (hu : 0 ≤ u)
    (hround : ∀ y, |y - dec (decode (round y))| ≤ u * |y|) (α : ℝ) :
    let N := n + 1
    let b := schedule?.ceilLog (64*N / (δ*p))
    let s : ℝ := 2 ^ b
    let L := (conservativeSchedule N δ p).depth
    let ρ := subdivisionEnv N L (110*b)
    let τ := fun ω i t => decode (round (ξ ω i t))
    let valid := ValidRound M dec A s δ u
    u ≤ 1 / s ^ 2500 → (∀ k ≤ N, 0 ≤ price k * u ∧ price k * u ≤ 1 / s ^ 2500) → s ^ 360 ≤ Ω →
    μ.real {ω | ¬∃ x, eval I (τ ω) subdivisionInit ρ m = some x ∧ valid 0 x} ≤ α →
    μ.real {ω | ¬∃ out, eval I (τ ω) (subdivideWith subdivideLevel).splitAllocations.2 ρ m =
      some out ∧ StoresApproxSchur dec A δ out} ≤ α + L * (N * (1 / s ^ 6)) := by
  intro N b s L ρ τ valid prec q hΩ start
  have := ht.isProbabilityMeasure
  have hs := (conservativeSchedule_scale_bounds (Nat.succ_pos n) hδ hδ' hp hp').1
  change 256 ≤ s at hs
  have skip {j} {x : Mem K} (complete : FinishedSchur M dec A δ x) (ω : Ωs) :=
    native_completed_guards cmp (τ ω) N L (110*b) j hm.zero
      (by rw [one]; norm_num) complete.2.1 complete.2.2
  have rounds := measureReal_bad_rounds_le F calls ρ m subdivisionInit subdivisionRound L valid
    round decode hr ht α (N * (1/s^6)) (by positivity) start
  apply (measureReal_mono ?_).trans (rounds ?_)
  · intro ω fail
    rintro ⟨x,run,hx⟩
    have finish : FinishedSchur M dec A δ x := by
      rcases hx with ⟨_,_,_,_,root,⟨D⟩⟩|done
      · exact finished_of_singletons hδ hδ' hp hp' rfl normA hm.zero le_rfl D
          (D.terminal_partition hs rfl)
      · exact done
    apply fail
    refine ⟨x,?_,finish.1⟩
    rw [eval_subdivision_stages,show eval I (τ ω) _ (subdivisionEnv N L (110*b)) m = _ from run]
    exact (skip (j := L) finish ω).2
  · intro j cap x hx E past
    let bad := {ω | ¬∃ y, eval I (τ ω) subdivisionRound (ρ.pushIdx j) x = some y ∧ valid (j+1) y}
    have skip_ok (done : FinishedSchur M dec A δ x) :
        μ.real (E ∩ bad) ≤ μ.real E * (N * (1 / s ^ 6)) := by
      have empty : E ∩ bad = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω h =>
        h.2 ⟨x,(skip (j := j) done ω).1,Or.inr done⟩
      rw [empty,measureReal_empty]; positivity
    rcases hx with ⟨hl,sz,ce,df,root,⟨D⟩⟩|done
    · by_cases singleton : ∀ a ∈ D.blocks, a.2 = 1
      · exact skip_ok (finished_of_singletons hδ hδ' hp hp' rfl normA hm.zero cap.le D singleton)
      · let ax : Fin 2 := ⟨j - 2 * (j / 2),by omega⟩
        have tail := measureReal_bad_state_advance_le ht gauss (decode ∘ round) hm one half hS cmp
          lit copy cast nat sample mul qrOp tr hmul hqr htr hδ hδ' hp hp' normA x hl sz ce df
          exactN hu hround past root D ax rfl cap prec q hΩ
        apply (measureReal_mono ?_).trans tail
        rintro ω ⟨inE,failed⟩
        refine ⟨inE,fun level => ?_⟩
        have active := native_round_of_active (n := N) (L := L) (c := 110*b) (j := j)
          cmp hm.zero D.flag (by simpa only [if_neg singleton] using D.doneFlag) hl level
        obtain ⟨y,run,fr,next⟩ := wp_total_iff.mp active
        exact failed ⟨y,run,Or.inl ⟨fr.length_eq ▸ hl,fr.len_eq 5 ▸ sz,fr.len_eq 6 ▸ ce,
          fr.len_eq 8 ▸ df,root,next⟩⟩
    · exact skip_ok done

end NLAlib.SpectralSubdivision
