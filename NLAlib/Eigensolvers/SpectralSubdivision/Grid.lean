/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import NLAlib.Eigensolvers.SpectralSubdivision.BlockSpectrum
public import NLAlib.Matrix.Spectral.EigenvalueListing
public import NLAlib.Ops.TapeLaw

/-!
# Probability of a close cut on the translated complex grid

Coordinates and errors are in units of the finest grid spacing. All levels use lines from
this same grid, so a union over the eigenvalues suffices for every level simultaneously.
The two coordinates need uniform marginals. The stored offsets can each incur a bounded error.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_close_grid_le` bounds the chance that either family
  of translated grid lines comes close to any point of a fixed spectrum.
* `NLAlib.SpectralSubdivision.measureReal_close_grid_tape_le` proves the all-tape bound
  when earlier tape positions determine the spectrum.
* `NLAlib.SpectralSubdivision.measureReal_exists_close_stored_spectrum_le` bounds the grid event
  for the spectrum of a matrix decoded from stored words.
* `NLAlib.SpectralSubdivision.measureReal_exists_close_block_spectrum_le` extends the same grid
  probability bound to the diagonal blocks after any admitted backward perturbation.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open MeasureTheory Set Metric

/-- In units of the grid spacing, an axis offset approaches a point modulo an integer. -/
def CloseGridAxis {n : ℕ} (points : Fin n → ℝ) (radius offset : ℝ) : Prop :=
  ∃ i, ∃ k : ℤ, |offset - (points i + k)| ≤ radius

private theorem measureReal_close_axis_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ideal stored : Ω → ℝ}
    (hlaw : MeasurePreserving ideal μ (volume.restrict (Ioc 0 1)))
    {n : ℕ} (points : Fin n → ℝ) {r e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e)
    (hoff : ∀ ω, |ideal ω - stored ω| ≤ e) :
    μ.real {ω | CloseGridAxis points r (stored ω)} ≤ n * (2 * (r + e)) := by
  let F : Ω → AddCircle (1 : ℝ) := fun ω => (ideal ω : AddCircle (1 : ℝ))
  have hmk := AddCircle.measurePreserving_mk (1 : ℝ) 0
  have hF : MeasurePreserving F μ volume := (by simpa using hmk : MeasurePreserving
    ((↑) : ℝ → AddCircle (1 : ℝ)) (volume.restrict (Ioc 0 1)) volume).comp hlaw
  let B := fun i => closedBall (points i : AddCircle (1 : ℝ)) (r + e)
  have hsub : {ω | CloseGridAxis points r (stored ω)} ⊆ ⋃ i, F ⁻¹' B i := by
    rintro ω ⟨i, k, hk⟩
    apply mem_iUnion.mpr ⟨i, ?_⟩
    change ideal ω ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' B i
    dsimp only [B]
    rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion]
    apply mem_iUnion.mpr ⟨k, ?_⟩
    simp only [mem_closedBall, Real.dist_eq, zsmul_eq_mul, mul_one]
    exact (abs_sub_le _ _ _).trans ((add_le_add (hoff ω) hk).trans_eq (add_comm _ _))
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  calc
    _ ≤ ∑ _ : Fin n, 2 * (r + e) := Finset.sum_le_sum fun i _ => by
      rw [measureReal_def, hF.measure_preimage isClosed_closedBall.measurableSet.nullMeasurableSet]
      simp only [AddCircle.volume_closedBall]
      rw [ENNReal.toReal_ofReal (le_min (by norm_num) (by positivity))]
      exact min_le_right _ _
    _ = _ := by simp

/-- **Separation from translated Schur grid lines.** For fixed complex points and two
uniform offsets, rounded with errors at most $e$ in
units of the finest spacing, the chance that a vertical or horizontal line lies within $r$
of any point is at most $4n(r+e)$. The two offsets can be dependent.
[Colbrook2026, Section 5.4], with uniform real offsets and an explicit rounding margin.
Result: spectral-subdivision-grid-separation -/
theorem measureReal_close_grid_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u v a b : Ω → ℝ}
    (hu : MeasurePreserving u μ (volume.restrict (Ioc 0 1)))
    (hv : MeasurePreserving v μ (volume.restrict (Ioc 0 1)))
    {n : ℕ} (z : Fin n → ℂ) {r e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e)
    (ha : ∀ ω, |u ω - a ω| ≤ e) (hb : ∀ ω, |v ω - b ω| ≤ e) :
    μ.real {ω | CloseGridAxis (fun i => (z i).re) r (a ω) ∨
      CloseGridAxis (fun i => (z i).im) r (b ω)} ≤ 4 * n * (r + e) := by
  refine (measureReal_union_le _ _).trans ?_
  exact (add_le_add (measureReal_close_axis_le hu (fun i => (z i).re) hr he ha)
    (measureReal_close_axis_le hv (fun i => (z i).im) hr he hb)).trans_eq (by ring)

private theorem measurableSet_closeGridAxis {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {x : Fin n → Ω → ℝ} {a : Ω → ℝ} (hx : ∀ i, Measurable (x i)) (ha : Measurable a)
    (r : ℝ) : MeasurableSet {ω | CloseGridAxis (fun i => x i ω) r (a ω)} := by
  simp only [CloseGridAxis, ofPred_exists]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k =>
    measurableSet_le (continuous_abs.measurable.comp (ha.sub ((hx i).add measurable_const)))
      measurable_const

private theorem CloseGridAxis.of_offset_error {n : ℕ} {z : Fin n → ℝ} {r e u a : ℝ}
    (h : CloseGridAxis z r a) (he : |u - a| ≤ e) : CloseGridAxis z (r + e) u := by
  obtain ⟨i, k, hk⟩ := h
  exact ⟨i, k, (abs_sub_le _ a _).trans ((add_le_add he hk).trans_eq (add_comm _ _))⟩

/-- **Fresh grid offsets separate a past-dependent spectrum on an Ops tape.** The two
consecutive uniform draws at position `pos` follow the perturbation. If each stored offset
is within $e$ finest-grid spacings of its draw, the chance that any grid line comes within
$r$ spacings of any of the $n$ points is at most $4n(r+e)$. This is a bound on the full
tape law, including the perturbation. [Colbrook2026, Section 5.4].
Result: spectral-subdivision-grid-separation -/
theorem measureReal_close_grid_tape_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ} (ht : Ops.IsTapeLaw law P ξ)
    {s pos n : ℕ} (hs : law s = volume.restrict (Ioc 0 1))
    {z : Ω → Fin n → ℂ} (hz : Measurable[Ops.Tape.past ξ pos] z)
    {a b : Ω → ℝ} {r e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e)
    (ha : ∀ ω, |ξ ω pos s - a ω| ≤ e) (hb : ∀ ω, |ξ ω (pos + 1) s - b ω| ≤ e) :
    P.real {ω | CloseGridAxis (fun i => (z ω i).re) r (a ω) ∨
      CloseGridAxis (fun i => (z ω i).im) r (b ω)} ≤ 4 * n * (r + e) := by
  let W := fun ω => (ξ ω pos s, ξ ω (pos + 1) s)
  have hW : Measurable[Ops.Tape.sigma ξ (Ici pos)] W :=
    (Ops.Tape.measurable_entry (mem_Ici.mpr le_rfl) s).prodMk
      (Ops.Tape.measurable_entry (mem_Ici.mpr (Nat.le_succ _)) s)
  have hmz := hz.mono (ht.sigma_le _) le_rfl
  have hmw := hW.mono (ht.sigma_le _) le_rfl
  have : IsProbabilityMeasure P := ht.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map z) := Measure.isProbabilityMeasure_map hmz.aemeasurable
  have : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hmw.aemeasurable
  have independent := ht.indepFun_of_measurable (Iio_disjoint_Ici le_rfl) hz hW
  have hj : MeasurePreserving (fun ω => (z ω, W ω)) P ((P.map z).prod (P.map W)) :=
    ⟨hmz.prodMk hmw, independent.map_prod_eq_prod_map_map hmz.aemeasurable hmw.aemeasurable⟩
  have hu : MeasurePreserving Prod.fst (P.map W) (volume.restrict (Ioc 0 1)) := by
    refine ⟨measurable_fst, ?_⟩
    rw [Measure.map_map measurable_fst hmw]
    exact (ht.map pos s).trans hs
  have hv : MeasurePreserving Prod.snd (P.map W) (volume.restrict (Ioc 0 1)) := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd hmw]
    exact (ht.map (pos + 1) s).trans hs
  let bad : Set ((Fin n → ℂ) × (ℝ × ℝ)) :=
    {w | CloseGridAxis (fun i => (w.1 i).re) (r + e) w.2.1 ∨
      CloseGridAxis (fun i => (w.1 i).im) (r + e) w.2.2}
  have hm : MeasurableSet bad :=
    (measurableSet_closeGridAxis (fun i => Complex.continuous_re.measurable.comp
      ((measurable_pi_apply i).comp measurable_fst)) (measurable_fst.comp measurable_snd) _).union
      (measurableSet_closeGridAxis (fun i => Complex.continuous_im.measurable.comp
        ((measurable_pi_apply i).comp measurable_fst)) (measurable_snd.comp measurable_snd) _)
  calc
    _ ≤ P.real ((fun ω => (z ω, W ω)) ⁻¹' bad) := measureReal_mono fun ω h =>
      h.imp (fun h' => h'.of_offset_error (ha ω)) (fun h' => h'.of_offset_error (hb ω))
    _ = ((P.map z).prod (P.map W)).real bad :=
      congrArg ENNReal.toReal (hj.measure_preimage hm.nullMeasurableSet)
    _ ≤ _ := by
      let c : ℝ := 4 * n * (r + e)
      have sectionBound (points : Fin n → ℂ) :
          P.map W (Prod.mk points ⁻¹' bad) ≤ ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map W) _)]
        apply ENNReal.ofReal_le_ofReal
        change (P.map W).real {w | CloseGridAxis (fun i => (points i).re) (r + e) w.1 ∨
          CloseGridAxis (fun i => (points i).im) (r + e) w.2} ≤ 4 * n * (r + e)
        simpa only [add_zero] using measureReal_close_grid_le hu hv points
          (add_nonneg hr he) (e := 0) le_rfl (fun _ => by simp) (fun _ => by simp)
      change (((P.map z).prod (P.map W)) bad).toReal ≤ c
      apply ENNReal.toReal_le_of_le_ofReal
          (show 0 ≤ c by dsimp [c]; positivity)
      rw [Measure.prod_apply hm]
      exact (lintegral_mono sectionBound).trans_eq (by simp)

/-- For a matrix decoded from a countable set of states stored before the two grid draws,
the chance that any eigenvalue of the decoded matrix lies within $g r$ of a grid line of
spacing $g$ is at most $4 n (r+e)$. Here $e$ bounds the offset errors in units of $g$.
The event refers to the spectrum itself, including repeated or nonreal eigenvalues.
[Colbrook2026, Section 5.4]. -/
theorem measureReal_exists_close_stored_spectrum_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ} (ht : Ops.IsTapeLaw law P ξ)
    {s pos n : ℕ} (hs : law s = volume.restrict (Ioc 0 1))
    {W : Type*} [Countable W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (decode : W → Matrix (Fin n) (Fin n) ℂ)
    {stored : Ω → W} (hA : Measurable[Ops.Tape.past ξ pos] stored)
    {a b : Ω → ℝ} {g r e : ℝ} (hg : 0 < g) (hr : 0 ≤ r) (he : 0 ≤ e)
    (ha : ∀ ω, |ξ ω pos s - a ω| ≤ e) (hb : ∀ ω, |ξ ω (pos + 1) s - b ω| ≤ e) :
    P.real {ω | ∃ z ∈ spectrum ℂ (decode (stored ω)), ∃ k : ℤ,
      |g * (a ω - k) - z.re| ≤ g * r ∨ |g * (b ω - k) - z.im| ≤ g * r} ≤
      4 * n * (r + e) := by
  classical
  have : IsProbabilityMeasure P := ht.isProbabilityMeasure
  choose roots hroots using fun w => exists_isEigenvalueListing (decode w)
  let points := fun (w : W) (i : Fin n) => roots w i / (g : ℂ)
  have hp := (measurable_of_countable points).comp hA
  have haxis (u x : ℝ) (k : ℤ) (h : |g * (u - k) - x| ≤ g * r) :
      |u - (x / g + k)| ≤ r := by
    calc
      _ = |(g * (u - k) - x) / g| := by
        congr 1
        field_simp
        ring
      _ = |g * (u - k) - x| / g := by rw [abs_div, abs_of_pos hg]
      _ ≤ r := (div_le_iff₀ hg).2 (by simpa [mul_comm] using h)
  apply le_trans (measureReal_mono ?_) (measureReal_close_grid_tape_le ht hs hp hr he ha hb)
  rintro ω ⟨z, hz, k, h⟩
  rw [(hroots (stored ω)).spectrum_eq_range] at hz
  obtain ⟨i, rfl⟩ := hz
  rcases h with h | h
  · exact Or.inl ⟨i, k, by simpa [points, Complex.div_ofReal_re] using haxis _ _ k h⟩
  · exact Or.inr ⟨i, k, by simpa [points, Complex.div_ofReal_im] using haxis _ _ k h⟩

/-- A single pair of grid draws separates the spectra of all admissible diagonal blocks at
all subdivision levels. The root matrix is stored before the draws. The partition and the
perturbed unitary similarity may depend on the entire tape. If the root has condition bound
$K$ and gap $g$, total backward error $e$ consumes $Ke$ of the root grid margin $hr$, where
$h$ is the grid spacing. With offset error $v$ in grid units the failure bound is
$4N(r+v)$, independent of the depth and number of visited blocks.
[Colbrook2026, Sections 5 and 8]. -/
theorem measureReal_exists_close_block_spectrum_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ} (ht : Ops.IsTapeLaw law P ξ)
    {s pos n : ℕ} (hs : law s = volume.restrict (Ioc 0 1))
    {W : Type*} [Countable W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (decode : W → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    {stored : Ω → W} (hA : Measurable[Ops.Tape.past ξ pos] stored)
    {a b : Ω → ℝ} {h r v K g e margin : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (ha : ∀ ω, |ξ ω pos s - a ω| ≤ v) (hb : ∀ ω, |ξ ω (pos + 1) s - b ω| ≤ v)
    (hg : 0 < g) (he : e ≤ g / (16 * (n + 1) * K)) (hm : margin + K * e ≤ h * r) :
    P.real {ω | IsConditionedDiagonalizable K g (decode (stored ω)) ∧
      ∃ (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (blocks : List (ℕ × ℕ)) (q : ℕ × ℕ),
        IsPerturbedUnitarySimilar (decode (stored ω)) S e ∧ IsRangePartition (n + 1) blocks ∧
        S.BlockTriangular (rangeLabel blocks) ∧ q ∈ blocks ∧
        ∃ z ∈ spectrum ℂ (subBlock S q), ∃ k : ℤ,
          |h * (a ω - k) - z.re| ≤ margin ∨ |h * (b ω - k) - z.im| ≤ margin} ≤
      4 * (n + 1 : ℕ) * (r + v) := by
  have := ht.isProbabilityMeasure
  refine (measureReal_mono ?_).trans
    (measureReal_exists_close_stored_spectrum_le ht hs decode hA hh hr hv ha hb)
  rintro ω ⟨⟨V, d, hV, hVd, hK, hgap⟩, S, blocks, q, htrack, hpart, htri, hq, z, hz, k, hline⟩
  obtain ⟨Z, dz, label, hZ, hZdz, -, hnear⟩ :=
    exists_subBlock_eigenbasis_and_labels htrack hV hVd hK hg hgap he hpart htri hq
  have hzlist := isEigenvalueListing_of_mul_eq_mul_diagonal
    ((Matrix.isUnit_iff_isUnit_det _).mp hZ) hZdz
  rw [hzlist.spectrum_eq_range] at hz
  obtain ⟨i, rfl⟩ := hz
  refine ⟨d (label i), mem_spectrum_of_mul_eq_mul_diagonal hV hVd _, k, ?_⟩
  rcases hline with hline | hline
  · left
    have hcoord := (Complex.abs_re_le_norm (dz i - d (label i))).trans (hnear i)
    exact (abs_sub_le _ (dz i).re _).trans ((add_le_add hline hcoord).trans hm)
  · right
    have hcoord := (Complex.abs_im_le_norm (dz i - d (label i))).trans (hnear i)
    exact (abs_sub_le _ (dz i).im _).trans ((add_le_add hline hcoord).trans hm)

end NLAlib.SpectralSubdivision
