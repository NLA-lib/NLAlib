/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.CellOwnership
public import NLAlib.Eigensolvers.SpectralSubdivision.GridGeometry
public import NLAlib.Eigensolvers.SpectralSubdivision.ScheduleAccuracy

/-!
# Parent blocks at the selected precision

The single grid drawn at the root separates every possible parent cut before the
depth cap. The argument applies to adaptive paths and includes the rounding of the
initial uniform sample, the radius and each subsequently stored center.

## Main results

* `NLAlib.SpectralSubdivision.scheduled_parent_eigenbasis` gives the norm,
  condition and separation needed to execute a cut on a diagonal block.
* `NLAlib.SpectralSubdivision.order_le_one_of_scheduled_cell` proves the
  terminal size bound at the selected depth.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open scoped Matrix

/-- Rounding a unit uniform variate and multiplying it by the stored grid scale
costs at most three unit roundoffs in absolute coordinates. -/
theorem gridOffset_roundoff {K : Type} {M : Ops.Machine K} {dec : K → ℝ} {u : ℝ}
    (hm : Ops.StdModel u dec M) (hu : 0 ≤ u) (hu1 : u ≤ 1) {y : ℝ} (hy : |y| ≤ 1)
    {w scale : K} (hw : |dec w - y| ≤ u * |y|) (hh : |dec scale| ≤ 1) :
    |dec (M.mul w scale) - y * dec scale| ≤ 3 * u := by
  have herr := hw.trans (mul_le_of_le_one_right hu hy)
  have hword : |dec w| ≤ 2 := by
    have h := abs_add_le (dec w - y) y
    rw [sub_add_cancel] at h
    linarith
  have hmul := hm.mul w scale
  rw [abs_mul] at hmul
  have h := abs_sub_le (dec (M.mul w scale)) (dec w * dec scale) (y * dec scale)
  rw [← sub_mul, abs_mul] at h
  have h₁ := mul_le_of_le_one_right (abs_nonneg (dec w - y)) hh
  have h₂ := mul_le_of_le_one_right (abs_nonneg (dec w)) hh
  linarith only [h,h₁,herr,hmul,mul_le_mul_of_nonneg_left (h₂.trans hword) hu]

private theorem scheduled_center_budget {s u : ℝ} {j : ℕ} (hs : 256 ≤ s)
    (hu : u ≤ 1 / s ^ 2500) (hj : (j : ℝ) ≤ s ^ 2) :
    3 * u + j * (16 * u) ≤ (1 / s ^ 105) / 4 := by
  have h0 : 0 < s := by linarith
  have h1 : 1 ≤ s := by linarith
  have hsq : 1 ≤ s ^ 2 := one_le_pow₀ h1
  have hc : 3 + (j : ℝ) * 16 ≤ s ^ 3 := by
    calc
      _ ≤ 19 * s ^ 2 := by linarith
      _ ≤ s * s ^ 2 := by gcongr; linarith
      _ = _ := by ring
  calc
    _ = (3 + (j:ℝ) * 16) * u := by ring
    _ ≤ s ^ 3 * (1 / s ^ 2500) := (mul_le_mul_of_nonneg_left hu (by positivity)).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = 1 / s ^ 2497 := by field_simp
    _ ≤ 1 / s ^ 106 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))
    _ ≤ _ := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show (106 : ℕ) = 105 + 1 by decide, pow_succ]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The rounded word lies within a quarter of the margin of its own ideal center. -/
theorem scheduled_center_error_le {K : Type} {M : Ops.Machine K} {dec : K → ℝ} {u : ℝ}
    (hm : Ops.StdModel u dec M) (hu : 0 ≤ u) (hh : dec (M.lit (1 / 2)) = 1 / 2)
    {s : ℝ} {j : ℕ} (hs : 256 ≤ s) (huS : u ≤ 1 / s ^ 2500)
    (hjS : (j : ℝ) ≤ s ^ 2) (radius center : ℕ → K) (left : ℕ → Bool)
    {off : ℝ} (hoff : |off| ≤ 1) (hw : radius 0 = M.lit 4) (hc : |dec (center 0) - off| ≤ 3 * u)
    (hrad : ∀ i < j, radius (i + 1) = M.mul (radius i) (M.lit (1 / 2)))
    (hcenter : ∀ i < j, center (i + 1) = if left i then M.sub (center i) (radius (i + 1))
      else M.add (center i) (radius (i + 1))) :
    |dec (center j)| ≤ 6 ∧ |dec (center j) - axisCenter off left j| ≤ (1 / s ^ 105) / 4 := by
  have h1 : 1 ≤ s := by linarith
  have tiny : 1 / s ^ 105 ≤ 1 := by
    simpa using one_div_le_one_div_of_le one_pos (one_le_pow₀ (n := 105) h1)
  have e := scheduled_center_budget hs huS hjS
  have hu8 : 8 * u ≤ 1 := by
    have hs' : s ≤ s ^ 2500 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 2500)
    have h := huS.trans (one_div_le_one_div_of_le (by linarith : 0 < s) hs')
    rw [le_div_iff₀ (by linarith)] at h
    nlinarith only [h,mul_nonneg hu (by linarith : 0 ≤ s - 8)]
  have h := stored_axisCenter_error hm hu hu8 hh radius center left hoff hw hc (by linarith) hrad
    hcenter
  have encl := axisCenter_enclosure off left j
  have rpos : 0 ≤ axisRadius j := by unfold axisRadius; positivity
  have a := abs_add_le (axisCenter off left j - off) off
  have t := abs_add_le (dec (center j) - axisCenter off left j) (axisCenter off left j)
  rw [sub_add_cancel] at a t
  exact ⟨by linarith,h.trans e⟩

/-- The actual stored center of any used cut has magnitude at most six and lies
within a quarter of the cut margin of an ideal line of the one grid drawn at the root. -/
theorem scheduled_center_on_grid {K : Type} {M : Ops.Machine K} {dec : K → ℝ} {u : ℝ}
    (hm : Ops.StdModel u dec M) (hu : 0 ≤ u) (hh : dec (M.lit (1 / 2)) = 1 / 2)
    {s : ℝ} {b j : ℕ} (hs : 256 ≤ s) (hb : s = 2 ^ b) (huS : u ≤ 1 / s ^ 2500)
    (hj : j < 102 * b) (hjS : (j : ℝ) ≤ s ^ 2) (radius center : ℕ → K) (left : ℕ → Bool)
    {off : ℝ} (hoff : |off| ≤ 1) (hw : radius 0 = M.lit 4) (hc : |dec (center 0) - off| ≤ 3 * u)
    (hrad : ∀ i < j, radius (i + 1) = M.mul (radius i) (M.lit (1 / 2)))
    (hcenter : ∀ i < j, center (i + 1) = if left i then M.sub (center i) (radius (i + 1))
      else M.add (center i) (radius (i + 1))) :
    |dec (center j)| ≤ 6 ∧ ∃ k : ℤ,
      |dec (center j) - (off + k * (8 / s ^ 102))| ≤ (1 / s ^ 105) / 4 := by
  obtain ⟨size,near⟩ := scheduled_center_error_le hm hu hh hs huS hjS radius center left hoff
    hw hc hrad hcenter
  refine ⟨size,?_⟩
  obtain ⟨k,hk⟩ := axisCenter_on_grid hj off left
  have he : (2:ℝ) ^ (102 * b) = s ^ 102 := by rw [hb,← pow_mul,Nat.mul_comm]
  exact ⟨k, by rw [he] at hk; rw [← hk]; exact near⟩

/-- Eigenvalue matching and center roundoff preserve the gap about the computed line. -/
theorem shifted_margin {z x y : ℂ} {c c₀ a : ℝ} (hz : ‖z‖ = 1)
    (hx : ‖x - y‖ ≤ a / 16) (hc : |c - c₀| ≤ a / 4) (hg : 2 * a < |(z * y).re - c₀|) (ha : 0 ≤ a) :
    a ≤ |(z * x - (c:ℂ)).re| := by
  have hxy := Complex.abs_re_le_norm (z * (y - x))
  rw [mul_sub,Complex.sub_re,← mul_sub,norm_mul,hz,one_mul,norm_sub_rev] at hxy
  have ht := abs_sub_le (z * y).re (z * x).re c₀
  have hc' := abs_sub_le (z * x).re c c₀
  rw [Complex.sub_re,Complex.ofReal_re]
  linarith only [hxy,hx,hc,hg,ht,hc',ha]

/-- The number of sketch columns at a separated cut is already fixed by the
regularized root labels and the ideal grid line. In particular accumulation and rounding
may change the stored projector without changing the sketch length. -/
theorem rank_eq_root_count {m n : ℕ} {V : Matrix (Fin m) (Fin m) ℂ} (unit : IsUnit V)
    (d : Fin m → ℂ) (root : Fin n → ℂ) (label : Fin m ↪ Fin n) (z : ℂ) (hz : ‖z‖ = 1)
    (c c₀ ε : ℝ) (matchRoots : ∀ i, ‖d i - root (label i)‖ ≤ ε)
    (grid : ∀ i, ε + |c - c₀| < |(z * root (label i)).re - c₀|) :
    let P := V * Matrix.diagonal (fun i => if (z*d i - (c:ℂ)).re < 0 then (1:ℂ) else 0) * V⁻¹
    P.rank = (((Finset.univ : Finset (Fin m)).map label).filter
      fun j => (z*root j).re < c₀).card := by
  classical
  intro P
  have side (i) : (z*d i - (c:ℂ)).re < 0 ↔ (z*root (label i)).re < c₀ := by
    have re := Complex.abs_re_le_norm (z * (d i - root (label i)))
    rw [norm_mul,hz,one_mul,mul_sub,Complex.sub_re] at re
    have near := abs_le.mp (re.trans (matchRoots i))
    have line := grid i
    have center := abs_le.mp (le_refl |c-c₀|)
    rw [Complex.sub_re,Complex.ofReal_re]
    by_cases h : (z*root (label i)).re < c₀
    · rw [abs_of_neg (sub_neg.mpr h)] at line
      exact iff_of_true (by linarith) h
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at line
      exact iff_of_false (by linarith) h
  have diag : P.rank =
      ((Finset.univ : Finset (Fin m)).filter fun i => (z * root (label i)).re < c₀).card := by
    obtain ⟨U,eq⟩ := unit
    dsimp only [P]
    rw [← eq, ← Matrix.coe_units_inv, Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (U⁻¹).isUnit),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit),
      Matrix.rank_diagonal]
    simp_rw [side]
    simp [Fintype.card_subtype]
  rw [diag,Finset.filter_map,Finset.card_map]
  rfl

/-- From a tracked, block triangular iterate, extract a diagonalization of the
parent whose shifted eigenvalues satisfy the sign - iteration margin. This uses the
root grid event and a stored center close to one of its lines. -/
theorem scheduled_parent_eigenbasis {n : ℕ} {rs : List (ℕ × ℕ)}
    (hp : IsRangePartition (n + 1) rs) {r : ℕ × ℕ} (hr : r ∈ rs)
    {A S V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {root : Fin (n + 1) → ℂ}
    {e s : ℝ} (hs : 256 ≤ s) (hAS : IsPerturbedUnitarySimilar A S e)
    (htri : S.BlockTriangular (rangeLabel rs)) (hV : IsUnit V)
    (hAV : A * V = V * Matrix.diagonal root) (hK : pseudoConditionNumber V ≤ s ^ 31)
    (hgap : ∀ i j, i ≠ j → 1 / s ^ 101 ≤ ‖root i - root j‖)
    (he : e ≤ (1 / s ^ 101) / (16 * (n + 1) * s ^ 31)) (he' : 16 * s ^ 31 * e ≤ 1 / s ^ 105)
    (hS : specNorm S ≤ 2) (z : ℂ) (hz : ‖z‖ = 1) {c c₀ : ℝ}
    (hc : |c| ≤ 6) (herr : |c - c₀| ≤ (1 / s ^ 105) / 4)
    (hgrid : ∀ i, 2 / s ^ 105 < |(z * root i).re - c₀|) :
    let D := subBlock S r
    let X := z • D - (c : ℂ) • (1 : Matrix (Fin r.2) (Fin r.2) ℂ)
    specNorm X ≤ 10 ∧ ∃ (W : Matrix (Fin r.2) (Fin r.2) ℂ) (d : Fin r.2 → ℂ)
      (label : Fin r.2 ↪ Fin (n + 1)), IsUnit W ∧ D * W = W * Matrix.diagonal d ∧
      X * W = W * Matrix.diagonal (fun i => z * d i - (c:ℂ)) ∧
      pseudoConditionNumber W ≤ 2 * s ^ 31 ∧ ∀ i,
        ‖d i - root (label i)‖ ≤ s ^ 31 * e ∧ 1 / s ^ 105 ≤ |(z * d i - (c:ℂ)).re| := by
  intro D X
  have hs0 : 0 < s := by linarith
  obtain ⟨W,d,l,hW,hWd,hκ,hmatch⟩ := exists_subBlock_eigenbasis_and_labels hAS hV hAV hK
    (by positivity) hgap he hp htri hr
  have hinj : Function.Injective (blockIndex n r) := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hfit := (hp.2.1 _ hr).2
    have := congrArg Fin.val hij
    simp only [blockIndex] at this
    exact Fin.ext (by omega)
  have hD := (specNorm_submatrix_le S hinj hinj).trans hS
  have hnorm := specNorm_sub_le (z • D) ((c : ℂ) • (1 : Matrix (Fin r.2) (Fin r.2) ℂ))
  rw [specNorm_smul,specNorm_smul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs] at hnorm
  refine ⟨hnorm.trans (by
    have h := mul_le_of_le_one_right (abs_nonneg c) (specNorm_one_le (n := Fin r.2) (𝕜 := ℂ))
    change specNorm D ≤ 2 at hD
    linarith),W,d,l,hW,hWd,cut_eigenbasis hWd z c,hκ,fun i => ⟨hmatch i, ?_⟩⟩
  exact shifted_margin hz ((hmatch i).trans (by linarith)) herr
    (by rw [mul_one_div]; exact hgrid (l i)) (by positivity)

/-- The scheduled terminal cell has room for at most one regularized eigenvalue. -/
theorem order_le_one_of_scheduled_cell {s : ℝ} (hs : 256 ≤ s) {m n : ℕ}
    (root : Fin n → ℂ) (label : Fin m ↪ Fin n) (cx cy : ℝ)
    (hgap : ∀ i j, i ≠ j → 1 / s ^ 101 ≤ ‖root i - root j‖)
    (hx : ∀ i, |(root (label i)).re - cx| ≤ 4 / s ^ 102)
    (hy : ∀ i, |(root (label i)).im - cy| ≤ 4 / s ^ 102) : m ≤ 1 := by
  have h0 : 0 < s := by linarith
  apply order_le_one_of_labels_in_cell (g := 1 / s ^ 101) (wx := 8 / s ^ 102) (wy := 8 / s ^ 102)
    (by positivity) hgap label
  · intro i j
    have h := abs_sub_le (root (label i)).re cx (root (label j)).re
    rw [abs_sub_comm cx] at h
    exact h.trans ((add_le_add (hx i) (hx j)).trans_eq (by ring))
  · intro i j
    have h := abs_sub_le (root (label i)).im cy (root (label j)).im
    rw [abs_sub_comm cy] at h
    exact h.trans ((add_le_add (hy i) (hy j)).trans_eq (by ring))
  · rw [show s ^ 102 = s ^ 101 * s by ring]
    field_simp
    nlinarith [sq_nonneg (s - 256)]

end NLAlib.SpectralSubdivision
