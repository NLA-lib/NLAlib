/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.InitExecution
public import NLAlib.Eigensolvers.SpectralSubdivision.RootState
public import NLAlib.Eigensolvers.SpectralSubdivision.TraversalTail

/-!
# Probability of the initial native state

The Gaussian root event concerns the matrix actually written by the perturbation program.
The two following uniform coordinates determine the ideal grid and its two stored center
words. The first level therefore starts with a valid state except on the root and grid tails.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_not_subdivisionInit_le` bounds failure to establish
  the full traversal invariant at the actual initialized memory.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision
open Ops MeasureTheory ProbabilityTheory
open scoped Matrix

private theorem uniform_mem {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {law : ℕ → Measure ℝ} {ξ : Ω → Tape ℝ} (ht : IsTapeLaw law μ ξ)
    (unif : law Stream.unif = volume.restrict (Set.Ioc 0 1)) (i : ℕ) :
    ∀ᵐ ω ∂μ, ξ ω i Stream.unif ∈ Set.Ioc 0 1 := by
  apply (ae_map_iff (p := fun x : ℝ => x ∈ Set.Ioc 0 1)
    (ht.measurable i Stream.unif).aemeasurable measurableSet_Ioc).mp
  rw [ht.map,unif]
  exact ae_restrict_mem measurableSet_Ioc

private theorem root_grid_coordinate {h a x y : ℝ} (sep : ∀ k : ℤ, a < |h * (x-k) - y|) :
    ∀ k : ℤ, a < |y - (x*h + k*h)| := by
  intro k
  have old := sep (-k)
  rw [Int.cast_neg] at old
  rw [abs_sub_comm y]
  convert old using 2
  ring

private noncomputable def initializedRoot {n : ℕ} {M : Machine ℝ} {u s δ : ℝ}
    (hm : StdModel u id M) (hu : 0 ≤ u) (prec : u ≤ 1 / s ^ 2500) (hs : 256 ≤ s)
    (A S V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (values : Fin (n + 1) → ℂ)
    (herr : specNorm (S - A) ≤ δ / 4) (unit : IsUnit V) (diag : S * V = V * Matrix.diagonal values)
    (cond : pseudoConditionNumber V ≤ s ^ 31)
    (gaps : ∀ i j, i ≠ j → 1 / s ^ 101 ≤ ‖values i - values j‖)
    (x : Fin 2 → ℝ) (hx : ∀ z, x z ∈ Set.Ioc 0 1) (f : ℝ → ℝ)
    (rounded : ∀ y, |f y - y| ≤ u * |y|)
    (grid : ∀ i (k : ℤ), 2 / s ^ 105 < |(8 / s ^ 102) * (x 0 - k) - (values i).re| ∧
      2 / s ^ 105 < |(8 / s ^ 102) * (x 1 - k) - (values i).im|) :
    SubdivisionRoot id A s δ u := by
  let h := 8 / s ^ 102
  have h1 : 1 ≤ s := by linarith
  have hs' : s ≤ s ^ 102 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 102)
  have pos : 0 < s := by linarith
  have hh : |h| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ h by dsimp [h]; positivity),div_le_one (by positivity)]
    linarith
  have hx' z : |x z| ≤ 1 := by rw [abs_of_pos (hx z).1]; exact (hx z).2
  refine ⟨S,V,values,unit,diag,cond,gaps,by rw [specNorm_sub_comm]; exact herr,
    fun z => x z * h,fun z => M.mul (f (x z)) h,?_,?_,?_⟩
  · exact fun z => (abs_mul _ _).le.trans (mul_le_one₀ (hx' z) (abs_nonneg _) hh)
  · intro z
    exact gridOffset_roundoff hm hu (prec.trans (by
      simpa using one_div_le_one_div_of_le one_pos (one_le_pow₀ (n := 2500) h1))) (hx' z)
      (rounded _) hh
  · intro z i k
    have rg (axis : Fin 2) (y : ℝ)
        (e : ∀ l : ℤ, 2 / s ^ 105 < |h * (x axis-l) - y|) :
        2 / s ^ 105 < |y - (x axis * h + k*h)| := by
      exact root_grid_coordinate e k
    fin_cases z
    · simpa [axisMultiplier] using rg 0 _ (fun l => (grid i l).1)
    · simpa [axisMultiplier,Complex.mul_re] using rg 1 _ (fun l => (grid i l).2)

private def HasStoredRoot {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {s δ u : ℝ}
    (seed : Fin 2 → ℝ) (st : Store ℝ) : Prop :=
  ∃ root : SubdivisionRoot id A s δ u, root.seed = seed ∧ HoldsMatrix (3, 0) root.matrix st

private theorem reads_root {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {s δ u : ℝ}
    (seed : Fin 2 → ℝ) : Store.ReadsOnly (Store.inBuf 3) (HasStoredRoot (A := A) (s := s)
      (δ := δ) (u := u) seed) := by
  rintro a b eq ⟨root,h,stored⟩
  exact ⟨root,h,(readsOnly_holdsMatrix (3,0) root.matrix) a b (fun i k h => eq i k h.1) stored⟩

/-- The actual initialization prefix, starting at the allocated memory, establishes a valid
round from an arbitrary rounded normalized input. All randomness here is in the three
root exceptions. -/
theorem measureReal_not_subdivisionInit_le {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    [Countable W] [MeasurableSingletonClass W] {μ : Measure Ω} {law : ℕ → Measure ℝ}
    {ξ : Ω → Tape ℝ} (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (unif : law Stream.unif = volume.restrict (Set.Ioc 0 1))
    (M : Machine ℝ) {u : ℝ} (hm : StdModel u id M) (hu : 0 ≤ u)
    (round : ℝ → W) (hr : Measurable round) (decode : W → ℝ)
    (err : ∀ y, |decode (round y) - y| ≤ u * |y|)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ} (scalar : IsScalar M I) (lit : IsIndexLit M I)
    (cast : IsDimensionCast M I) (sample : IsSample I) {n : ℕ} (big : 1 < n + 1)
    {δ p : ℚ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (normA : specNorm A ≤ 1)
    (input : specNorm (B - A) ≤ 2 * (n + 1 : ℕ) * u)
    (m : Mem ℝ) (len : 8 < m.store.length) (sz : n + 1 ≤ m.store.len 5)
    (ce : 2 * (n + 1) ≤ m.store.len 6) (ra : 2 ≤ m.store.len 7) (df : 0 < m.store.len 8)
    (readB : HoldsMatrix (3, 0) B m.store) (flag : m.store.get 4 0 = some (M.lit 0))
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) (ℝ × ℝ)) (eye : decodeMatrix id Q = 1)
    (readQ : m.store.readBlock 2 0 (2 * ((n + 1) * (n + 1))) =
      some ((EntryCodec.pair ℝ).packFinMatrix Q)) :
    let N := n + 1
    let b := schedule?.ceilLog (64*N/(δ*p))
    let s : ℝ := 2^b
    let τ := fun ω i t => decode (round (ξ ω i t))
    u ≤ 1/s^2500 → m.store.get 1 0 = some (1/s^4) → m.store.get 1 1 = some (8/s^102) →
    μ.real {ω | ¬∃ x, eval I (τ ω) subdivisionInit (subdivisionEnv N (204*b) (110*b)) m = some x ∧
      ValidRound M id A s δ u 0 x} ≤ 2/s^40 + (p:ℝ)/8 + N/s^3 := by
  intro N b s τ prec gamma spacing
  have := ht.isProbabilityMeasure
  have hs := (conservativeSchedule_scale_bounds (Nat.succ_pos n) hδ hδ' hp hp').1
  change 256 ≤ s at hs
  let pos := m.pos + 2 * (N*N)
  have rb := measureReal_not_conservative_root_and_grid_le ht hg unif hδ hδ' hp hp' A normA B M
    hm hu round hr decode err scalar cast sample m (a := (3,0)) (q := (1,0)) (by room)
    readB input prec gamma
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) rb
  filter_upwards [uniform_mem ht unif pos,uniform_mem ht unif (pos+1)] with ω u₀ u₁ fail
  intro good
  apply fail
  let coords := fun z : Fin 2 => ξ ω (pos+z) Stream.unif
  let seed := fun z : Fin 2 => M.mul (τ ω (pos+z) Stream.unif) (8/s^102)
  have draws z : coords z ∈ Set.Ioc 0 1 := by
    fin_cases z
    · simpa [coords] using u₀
    · simpa [coords] using u₁
  have rootRun := good.mono le_rfl (P' := fun y => y.pos = pos ∧
    HasStoredRoot (A := A) (s := s) (δ := (δ:ℝ)) (u := u) seed y.store) (by
    rintro y _ ⟨py,S,hS,e,V,values,unit,diag,cond,gaps,grid⟩
    let r := initializedRoot hm hu prec hs A S V values e unit diag cond gaps coords draws
      (decode ∘ round) err (fun i k => grid i k)
    exact ⟨py,r,rfl,hS⟩)
  have run := subdivisionInit_writes (L := 204*b) (c := 110*b) scalar lit sample m
    (Nat.succ_pos n) len sz ce ra df spacing _ (reads_root seed) rootRun
  obtain ⟨x,eval,fr,_,⟨root,eqseed,stored⟩,sizes,axes,done⟩ := wp_total_iff.mp run
  have rt := root.error
  rw [specNorm_sub_comm] at rt
  have hδr : (δ:ℝ) < 1 / 2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hδ'
  have t := specNorm_add_le (root.matrix-A) A
  rw [sub_add_cancel] at t
  refine ⟨x,eval,Or.inl ⟨fr.length_eq ▸ len,fr.len_eq 5 ▸ sz,fr.len_eq 6 ▸ ce,
    fr.len_eq 8 ▸ df,root,LevelState.initial big root hs (by linarith) x.store Q
      (root.matrix.map fun z => (z.re,z.im)) eye ?_ ?_ stored sizes ?_ ?_ ?_ done⟩⟩
  · ext i k; apply Complex.ext <;> rfl
  · exact fr.keep (Store.readsOnly_readBlock _ _ _ _) (by rintro b i (e|h) h' <;> have := h'.1 <;>
      omega) readQ
  · intro z
    rw [eqseed]; exact (axes z z.isLt).1
  · exact fun z => (axes z z.isLt).2
  · exact (fr.get_eq (by rintro (e|h) <;> omega)).trans flag

end NLAlib.SpectralSubdivision
