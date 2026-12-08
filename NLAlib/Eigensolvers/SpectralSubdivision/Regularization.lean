/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SmallEig.Perturb
public import NLAlib.Matrix.FinitePrecision.OpsSampling
public import NLAlib.Matrix.Perturbation.EigenvalueBackward
public import NLAlib.RandomMatrix.Gaussian.Tape

/-!
# The stored root of a spectral subdivision

The perturbation draws paired real Gaussians. Rounding the samples changes their law.
The probability estimate uses the original Gaussian matrix and bounds both sampling and
arithmetic errors before transferring its spectral separation to the stored root.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_not_regularized_root_le` bounds the probability
  that the stored root misses its perturbation, eigenbasis condition or gap budget.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open MeasureTheory ProbabilityTheory
open scoped Matrix

private theorem rounded_gaussian_matrix_error (x round : ℕ → ℝ) (N : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hr : ∀ k, |round k - x k| ≤ u * |x k|) :
    let G := Computation.tapeComplexMatrix x N
    specNorm (Computation.tapeComplexMatrix round N - G) ≤ 2 * u * √(N : ℝ) * specNorm G := by
  intro G
  let E := Computation.tapeComplexMatrix round N - G
  have hpart (k : ℕ) : |round k / √2 - x k / √2| ≤ u * |x k / √2| := by
    rw [← sub_div, abs_div, abs_div]
    have h := div_le_div_of_nonneg_right (hr k) (abs_nonneg (√2))
    simpa only [mul_div_assoc] using h
  have hF : frobNorm E ≤ frobNorm ((2 * u : ℝ) • G) := by
    refine frobNorm_le_of_norm_apply_le fun i j => ?_
    rw [Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := hpart (2 * (i.val + N * j.val))
    have h2 := hpart (2 * (i.val + N * j.val) + 1)
    have ha := add_le_add h1 h2
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (ha.trans ?_)
    have hre := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (G i j)) hu
    have him := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (G i j)) hu
    change u * |(G i j).re| + u * |(G i j).im| ≤ _
    linarith
  rw [frobNorm_real_smul, abs_of_nonneg (by positivity)] at hF
  exact (specNorm_le_frobNorm E).trans (hF.trans (by
    simpa only [Fintype.card_fin, mul_assoc] using mul_le_mul_of_nonneg_left
      (frobNorm_le_sqrt_card_mul_specNorm G) (show 0 ≤ 2 * u by positivity)))

/-- The rounded perturbation inherits any gap and conditioning estimate for the ideal
Gaussian perturbation on the same tape. Explicit thresholds and inverted tail bounds
can therefore use the same perturbation and arithmetic proof. -/
theorem measureReal_not_rounded_input_root_of_ideal {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ} (htape : Ops.IsTapeLaw law ν ξ)
    {sG pos n : ℕ} (hlaw : law sG = gaussianReal 0 1) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {a e₀ : ℝ}
    (hB : specNorm B ≤ a) (hBA : specNorm (B - A) ≤ e₀) (M : Ops.Machine ℝ)
    {u : ℝ} (hM : Ops.StdModel u id M)
    (hu : 0 ≤ u) (hu1 : u ≤ 1 / 100) (round : ℝ → ℝ) (hr : ∀ y, |round y - y| ≤ u * |y|)
    {γ g K φ t : ℝ} (hγ : 0 < γ) (hg : 0 < g) (hK : 0 < K) (ht : 0 ≤ t) :
    let N := n + 1
    let β := γ / √(N : ℝ)
    let C := √2 * (√(N : ℝ) + √(N : ℝ) + t)
    let v := 2 * u * √(N : ℝ) * C
    let e := 20 * N * u * (a + β * (C + v)) + β * v + e₀
    let root := fun ω => M.perturbWords γ B (fun j => round (ξ ω (pos + j) sG))
    let G := fun ω => Computation.tapeComplexMatrix (fun j => ξ ω (pos + j) sG) N
    ν.real {ω | ¬∃ (V : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ), IsUnit V ∧
      (A + β • G ω) * V = V * Matrix.diagonal d ∧ pseudoConditionNumber V ≤ K ∧
      ∀ i j, i ≠ j → g ≤ ‖d i - d j‖} ≤ φ →
    e ≤ g / (16 * N * K) →
      ν.real {ω | ¬(specNorm (root ω - A) ≤ β * C + e ∧
        ∃ (V : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ), IsUnit V ∧
          root ω * V = V * Matrix.diagonal d ∧ pseudoConditionNumber V ≤ 2 * K ∧
          ∀ i j, i ≠ j → g / 2 ≤ ‖d i - d j‖)} ≤ φ + 2 * Real.exp (-t ^ 2 / 2) := by
  intro N β C v e root G hclass hsmall
  have := htape.isProbabilityMeasure
  have hG := Computation.hasLaw_complexGaussianMatrix_windowFn htape hlaw pos N
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hβ : 0 ≤ β := div_nonneg hγ.le (Real.sqrt_nonneg _)
  let bad := {ω | ¬∃ (V : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ), IsUnit V ∧
    (A + β • G ω) * V = V * Matrix.diagonal d ∧ pseudoConditionNumber V ≤ K ∧
    ∀ i j, i ≠ j → g ≤ ‖d i - d j‖}
  have hnorm := measureReal_specNorm_ge_le_of_hasLaw_complexGaussianMatrix hG ht
  simp only [Fintype.card_fin] at hnorm
  have hbad := (measureReal_union_le bad {ω | C ≤ specNorm (G ω)}).trans (add_le_add hclass hnorm)
  refine (measureReal_mono ?_).trans hbad
  intro ω hf
  by_contra hn
  have hc : ω ∉ bad := fun h => hn (Or.inl h)
  have hGn : specNorm (G ω) ≤ C := le_of_lt (lt_of_not_ge fun h => hn (Or.inr h))
  have hbase : ∃ (V : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ), IsUnit V ∧
      (A + β • G ω) * V = V * Matrix.diagonal d ∧ pseudoConditionNumber V ≤ K ∧
      ∀ i j, i ≠ j → g ≤ ‖d i - d j‖ := not_not.mp hc
  obtain ⟨V, d, hV, hAV, hVk, hgap⟩ := hbase
  let Gr := Computation.tapeComplexMatrix (fun j => round (ξ ω (pos + j) sG)) N
  have hdr : specNorm (Gr - G ω) ≤ v :=
    (rounded_gaussian_matrix_error _ _ N hu (fun i => hr _)).trans
      (mul_le_mul_of_nonneg_left hGn (by positivity))
  have hGr : specNorm Gr ≤ C + v := by
    have h := specNorm_add_le (Gr - G ω) (G ω)
    rw [sub_add_cancel] at h
    linarith
  have hop := hM.specNorm_perturbWords_sub_le hu hu1 hN hγ.le B (fun j => round (ξ ω (pos + j) sG))
  have hop' : specNorm (root ω - (B + β • Gr)) ≤ 20 * N * u * (a + β * (C + v)) :=
    hop.trans (mul_le_mul_of_nonneg_left (add_le_add hB (mul_le_mul_of_nonneg_left hGr hβ))
      (by positivity))
  have hsample : specNorm ((A + β • Gr) - (A + β • G ω)) ≤ β * v := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, specNorm_real_smul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left hdr hβ
  let E := root ω - (A + β • G ω)
  have he : specNorm E ≤ e := by
    have h := specNorm_add_le (root ω - (B + β • Gr)) ((A + β • Gr) - (A + β • G ω))
    have ht := specNorm_add_le ((root ω - (B + β • Gr)) + ((A + β • Gr) - (A + β • G ω))) (B - A)
    have eq : (root ω - (B + β • Gr)) + ((A + β • Gr) - (A + β • G ω)) + (B - A) = E := by
      dsimp only [E]; abel
    rw [eq] at ht
    exact ht.trans (add_le_add (h.trans (add_le_add hop' hsample)) hBA)
  obtain ⟨V', d', hV', hAV', hK', hgap'⟩ := exists_pseudoConditionNumber_le_and_le_norm_sub
    hV hAV hVk hg hgap (by simpa only [N, Nat.cast_succ] using he.trans hsmall)
  have hsum : A + β • G ω + E = root ω := add_sub_cancel _ _
  rw [hsum] at hAV'
  refine hf ⟨?_, V', d', hV', hAV', hK', fun i j hij => ?_⟩
  · have hβG : specNorm (β • G ω) ≤ β * C := by
      rw [specNorm_real_smul, abs_of_nonneg hβ]
      exact mul_le_mul_of_nonneg_left hGn hβ
    have h := (specNorm_add_le (β • G ω) E).trans (add_le_add hβG he)
    rwa [show β • G ω + E = root ω - A by dsimp [E]; abel] at h
  · apply le_trans _ (hgap' _ _ hij)
    have h := (le_div_iff₀ (show 0 < 16 * (N : ℝ) * K by positivity)).mp (he.trans hsmall)
    have hN' := mul_le_mul_of_nonneg_right hNr (mul_nonneg hK.le (specNorm_nonneg E))
    nlinarith only [h, hN', hg.le, mul_nonneg hK.le (specNorm_nonneg E)]

/-- The rounded perturbation inherits any gap and conditioning estimate for the ideal
Gaussian perturbation on the same tape. Explicit thresholds and inverted tail bounds
can therefore use the same perturbation and arithmetic proof. -/
theorem measureReal_not_regularized_root_of_ideal {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ} (htape : Ops.IsTapeLaw law ν ξ)
    {sG pos n : ℕ} (hlaw : law sG = gaussianReal 0 1) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hA : specNorm A ≤ 1) (M : Ops.Machine ℝ) {u : ℝ} (hM : Ops.StdModel u id M)
    (hu : 0 ≤ u) (hu1 : u ≤ 1 / 100) (round : ℝ → ℝ) (hr : ∀ y, |round y - y| ≤ u * |y|)
    {γ g K φ t : ℝ} (hγ : 0 < γ) (hg : 0 < g) (hK : 0 < K) (ht : 0 ≤ t) :
    let N := n + 1
    let β := γ / √(N : ℝ)
    let C := √2 * (√(N : ℝ) + √(N : ℝ) + t)
    let v := 2 * u * √(N : ℝ) * C
    let e := 20 * N * u * (1 + β * (C + v)) + β * v
    let root := fun ω => M.perturbWords γ A (fun j => round (ξ ω (pos + j) sG))
    let G := fun ω => Computation.tapeComplexMatrix (fun j => ξ ω (pos + j) sG) N
    ν.real {ω | ¬∃ (V : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ), IsUnit V ∧
      (A + β • G ω) * V = V * Matrix.diagonal d ∧ pseudoConditionNumber V ≤ K ∧
      ∀ i j, i ≠ j → g ≤ ‖d i - d j‖} ≤ φ →
    e ≤ g / (16 * N * K) →
      ν.real {ω | ¬(specNorm (root ω - A) ≤ β * C + e ∧
        ∃ (V : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ), IsUnit V ∧
          root ω * V = V * Matrix.diagonal d ∧ pseudoConditionNumber V ≤ 2 * K ∧
          ∀ i j, i ≠ j → g / 2 ≤ ‖d i - d j‖)} ≤ φ + 2 * Real.exp (-t ^ 2 / 2) := by
  simpa only [add_zero] using measureReal_not_rounded_input_root_of_ideal htape hlaw A A
    hA (show specNorm (A - A) ≤ 0 by simp) M hM hu hu1 round hr hγ hg hK ht

/-- **Gaussian regularization on stored words.** For an input of order $N=n+1$ and norm at
most one, use perturbation amplitude $γ>0$ and allocate failure probability $φ$ to each
of the gap and eigenbasis tails. On a Gaussian norm cutoff $C$, the initial sampling error is
at most $v=2u\sqrt N C$ and the total error relative to the ideal perturbation is at most
$e$. The output is near the original input and has a bounded eigenbasis condition number and
a positive eigenvalue gap simultaneously. The threshold functions depend only on $N,γ,φ$.
[Colbrook2026, Section 4], using the library's Ginibre tail bounds. -/
theorem measureReal_not_regularized_root_le {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ} (htape : Ops.IsTapeLaw law ν ξ)
    {sG pos n : ℕ} (hlaw : law sG = gaussianReal 0 1) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hA : specNorm A ≤ 1) (M : Ops.Machine ℝ) {u : ℝ} (hM : Ops.StdModel u id M)
    (hu : 0 ≤ u) (hu1 : u ≤ 1 / 100) (round : ℝ → ℝ) (hr : ∀ y, |round y - y| ≤ u * |y|)
    {γ φ t : ℝ} (hγ : 0 < γ) (hφ : 0 < φ) (hφ1 : φ ≤ 1) (ht : 0 ≤ t) :
    let N := n + 1
    let β := γ / √(N : ℝ)
    let C := √2 * (√(N : ℝ) + √(N : ℝ) + t)
    let v := 2 * u * √(N : ℝ) * C
    let e := 20 * N * u * (1 + β * (C + v)) + β * v
    let g := SmallEig.ginibreGapThreshold N 1 γ φ ginibreGapTail
    let K := (SmallEig.ginibreConditionThreshold N 1 γ φ ginibreConditionTail)⁻¹
    let root := fun ω => M.perturbWords γ A (fun j => round (ξ ω (pos + j) sG))
    e ≤ g / (16 * N * K) →
      ν.real {ω | ¬(specNorm (root ω - A) ≤ β * C + e ∧
        ∃ (V : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ), IsUnit V ∧
          root ω * V = V * Matrix.diagonal d ∧ pseudoConditionNumber V ≤ 2 * K ∧
          ∀ i j, i ≠ j → g / 2 ≤ ‖d i - d j‖)} ≤ 2 * φ + 2 * Real.exp (-t ^ 2 / 2) := by
  intro N β C v e g K root hsmall
  let G := fun ω => Computation.tapeComplexMatrix (fun j => ξ ω (pos + j) sG) N
  have hG := Computation.hasLaw_complexGaussianMatrix_windowFn htape hlaw pos N
  have hN : 1 ≤ N := by dsimp [N]; omega
  obtain ⟨hg, hgγ, hkp, hk1, htails, _, _⟩ := SmallEig.ginibreClass_spec ginibreGapTail_b_pos
    ginibreConditionTail_b_pos hN zero_le_one hγ hφ hφ1
  have hK : 0 < K := inv_pos.mpr hkp
  obtain ⟨hgap, hcond⟩ := htails N hN le_rfl
  let bad := {ω | ¬∃ (V : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ), IsUnit V ∧
    (A + β • G ω) * V = V * Matrix.diagonal d ∧ pseudoConditionNumber V ≤ K ∧
    ∀ i j, i ≠ j → g ≤ ‖d i - d j‖}
  have hclass : ν.real bad ≤ φ + φ := by
    have h := measureReal_not_exists_class_le_of_hasLaw_complexGaussianMatrix
      boundsGinibreGap_ginibreGapTail boundsGinibreCondition_ginibreConditionTail hG A
      hγ hg hgγ hkp hk1
    simp only [Fintype.card_fin] at h
    refine h.trans (add_le_add (le_trans ?_ hgap) (le_trans ?_ hcond))
    all_goals
      have hl₁ := Real.log_nonneg ((one_le_div hg).mpr hgγ)
      have hl₂ := Real.log_nonneg ((one_le_inv₀ hkp).mpr hk1)
      have hnorm0 := specNorm_nonneg A
      have hC₁ : 0 ≤ ginibreGapTail.normalize.C := le_trans zero_le_one (le_max_right _ _)
      have hC₂ : 0 ≤ ginibreConditionTail.normalize.C := le_trans zero_le_one (le_max_right _ _)
      have hc₁ : 0 ≤ ginibreGapTail.normalize.c := le_max_right _ _
      have hc₂ : 0 ≤ ginibreConditionTail.normalize.c := le_max_right _ _
      gcongr
  exact measureReal_not_regularized_root_of_ideal htape hlaw A hA M hM hu hu1 round hr
    hγ hg hK ht (hclass.trans_eq (by ring)) hsmall

/-- The two-parameter perturbation call at the start of subdivision writes a nearby,
separated root with the stated probability and advances past exactly its Gaussian draws.
The machine executes on the rounded tape. A missing return counts as failure.
[Colbrook2026, Section 4]. -/
theorem measureReal_not_ginibrePerturb_execution_le {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ} (htape : Ops.IsTapeLaw law ν ξ)
    {sG n : ℕ} (hlaw : law sG = gaussianReal 0 1) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hA : specNorm A ≤ 1) (M : Ops.Machine ℝ) {u : ℝ} (hM : Ops.StdModel u id M)
    (hu : 0 ≤ u) (hu1 : u ≤ 1 / 100) (round : ℝ → ℝ) (hr : ∀ y, |round y - y| ≤ u * |y|)
    {γ φ t : ℝ} (hγ : 0 < γ) (hφ : 0 < φ) (hφ1 : φ ≤ 1) (ht : 0 ≤ t)
    {O T : Type} [Ops.Has Ops.ScalarOp O] [Ops.Has Ops.IndexOp O] [Ops.Has Ops.SampleOp O]
    {I : Ops.Interp O T ℝ} (hscalar : Ops.IsScalar M I) (hcast : Ops.IsDimensionCast M I)
    (hsample : Ops.IsSample I) (m : Ops.Mem ℝ) {a q : ℕ × ℕ} (hlive : m.Live [a, q])
    (hinput : HoldsMatrix a A m.store) (hscale : m.store.get q.1 q.2 = some γ) :
    let N := n + 1
    let β := γ / √(N : ℝ)
    let C := √2 * (√(N : ℝ) + √(N : ℝ) + t)
    let v := 2 * u * √(N : ℝ) * C
    let e := 20 * N * u * (1 + β * (C + v)) + β * v
    let g := SmallEig.ginibreGapThreshold N 1 γ φ ginibreGapTail
    let K := (SmallEig.ginibreConditionThreshold N 1 γ φ ginibreConditionTail)⁻¹
    e ≤ g / (16 * N * K) →
      ν.real {ω | ¬Ops.Writes .total I (fun j k => round (ξ ω j k))
        (SmallEig.ginibrePerturb (O := O) (Q := T) sG) (Ops.Env.frame [N, 2] [a, q, a])
        (Ops.Store.inBlock a.1 a.2 (2 * (N * N))) (fun out =>
          out.pos = m.pos + 2 * (N * N) ∧ ∃ S : Matrix (Fin N) (Fin N) ℂ,
          HoldsMatrix a S out.store ∧ specNorm (S - A) ≤ β * C + e ∧
          ∃ (V : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ), IsUnit V ∧
            S * V = V * Matrix.diagonal d ∧ pseudoConditionNumber V ≤ 2 * K ∧
            ∀ i j, i ≠ j → g / 2 ≤ ‖d i - d j‖) m} ≤ 2 * φ + 2 * Real.exp (-t ^ 2 / 2) := by
  intro N β C v e g K hsmall
  have := htape.isProbabilityMeasure
  apply le_trans (measureReal_mono ?_) (measureReal_not_regularized_root_le htape
    (pos := m.pos) hlaw A hA M hM hu hu1 round hr hγ hφ hφ1 ht hsmall)
  intro ω hf hgood
  apply hf
  have hrun := SmallEig.ginibrePerturb_writes_word hscalar hcast hsample (sG := sG) (nq := 2)
    (τ := fun j k => round (ξ ω j k)) hlive hinput hscale
  refine hrun.mono le_rfl ?_
  intro out _ hw
  exact ⟨hw.1, _, hw.2, hgood⟩

end NLAlib.SpectralSubdivision
