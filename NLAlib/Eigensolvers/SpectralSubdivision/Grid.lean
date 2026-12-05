/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Probability of a close cut on the translated complex grid

Coordinates and errors are in units of the finest grid spacing. All levels use lines from
this same grid, so a union over the eigenvalues suffices for every level simultaneously.
The two coordinates need uniform marginals. The stored offsets can each incur a bounded error.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_close_grid_le` bounds the chance that either family
  of translated grid lines comes close to any point of a fixed spectrum.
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

end NLAlib.SpectralSubdivision
