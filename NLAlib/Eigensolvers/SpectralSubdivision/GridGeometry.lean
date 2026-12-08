/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Grid
public import NLAlib.Ops.Catalog.Scalar

/-!
# Coordinates of the subdivision cells

The size of an occupied parent changes its rank at a cut, but its left and right
centers move by the same dyadic distance. The last child center lies halfway between
two finest-grid lines. Only centers at which the algorithm still cuts must lie on a line.

## Main results

* `NLAlib.SpectralSubdivision.axisCenter_on_grid` identifies every visited cut as a
  translated finest-grid line.
* `NLAlib.SpectralSubdivision.axisCenter_roundoff` propagates the coordinate error along
  any adaptive sequence of left and right children.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

/-- Radius along one axis after that axis has been cut `j` times. -/
noncomputable def axisRadius (j : ℕ) : ℝ := 4 / 2 ^ j

/-- Center along one axis following the occupied child at each cut. -/
noncomputable def axisCenter (offset : ℝ) (left : ℕ → Bool) : ℕ → ℝ
  | 0 => offset
  | j + 1 => axisCenter offset left j + (if left j then -axisRadius (j + 1) else axisRadius (j + 1))

private theorem two_mul_axisRadius_succ (j : ℕ) : 2 * axisRadius (j + 1) = axisRadius j := by
  unfold axisRadius
  rw [pow_succ]
  ring

private theorem axisRadius_grid_multiple {j H : ℕ} (hj : j < H) :
    axisRadius j = (2 ^ (H - (j + 1)) : ℕ) * (8 / (2 : ℝ) ^ H) := by
  have he : H = (H - (j + 1)) + (j + 1) := by omega
  push_cast
  unfold axisRadius
  have hpow : (2 : ℝ) ^ H = 2 ^ (H - (j + 1)) * (2 ^ j * 2) := by
    conv_lhs => rw [he, pow_add, pow_succ]
  rw [hpow]
  field_simp
  ring

/-- In an axis with cap `H`, every center at which another cut can occur is the
initial offset plus an integer multiple of the terminal cell width. This holds for
any sequence of signs, including cuts with just one occupied half. -/
theorem axisCenter_on_grid {H j : ℕ} (hj : j < H) (offset : ℝ) (left : ℕ → Bool) :
    ∃ k : ℤ, axisCenter offset left j = offset + k * (8 / (2 : ℝ) ^ H) := by
  induction j with
  | zero => exact ⟨0, by simp [axisCenter]⟩
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih (by omega)
    rw [axisCenter, hk, axisRadius_grid_multiple hj]
    cases h : left j
    · exact ⟨k + (2 ^ (H - (j + 1 + 1)) : ℕ), by push_cast; ring⟩
    · exact ⟨k - (2 ^ (H - (j + 1 + 1)) : ℕ), by push_cast; simp; ring⟩

/-- Selecting the half containing a root coordinate shrinks its certified enclosure to
the new radius, including endpoint ranks. -/
theorem mem_child_axis_interval {x c : ℝ} (j : ℕ) (left : Bool)
    (h : |x - c| ≤ axisRadius j) (side : if left then x ≤ c else c ≤ x) :
    |x - (c + (if left then -axisRadius (j + 1) else axisRadius (j + 1)))|
      ≤ axisRadius (j + 1) := by
  rw [abs_le] at h ⊢
  have hr := two_mul_axisRadius_succ j
  cases left <;> simp only [Bool.false_eq_true, if_false, if_true] at side ⊢ <;>
    constructor <;> linarith

/-- Every descendant interval is contained in the initial radius-four interval. -/
theorem axisCenter_enclosure (offset : ℝ) (left : ℕ → Bool) (j : ℕ) :
    |axisCenter offset left j - offset| + axisRadius j ≤ 4 := by
  induction j with
  | zero => simp [axisCenter,axisRadius]
  | succ j ih =>
    let c := axisCenter offset left j
    let d := if left j then -axisRadius (j + 1) else axisRadius (j + 1)
    have hr0 : 0 ≤ axisRadius (j + 1) := by unfold axisRadius; positivity
    have hd : |d| = axisRadius (j + 1) := by
      dsimp only [d]; split <;> simp [abs_of_nonneg hr0]
    have h := abs_add_le (c-offset) d
    rw [hd] at h
    change |c + d - offset| + axisRadius (j + 1) ≤ 4
    rw [show c + d - offset = (c-offset) + d by ring]
    linarith only [ih,h,two_mul_axisRadius_succ j]

/-- Even under the relative-error scalar contract, repeatedly multiplying the stored
radius by the representable half keeps its absolute error within eight unit roundoffs
at every depth. Exact binary scaling is sufficient but is not needed for this bound. -/
theorem axisRadius_roundoff {K : Type} {M : Ops.Machine K} {dec : K → ℝ} {u : ℝ}
    (hm : Ops.StdModel u dec M) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (hh : dec (M.lit (1 / 2)) = 1 / 2) (w : ℕ → K) (hinit : w 0 = M.lit 4) {j : ℕ}
    (hstep : ∀ i < j, w (i + 1) = M.mul (w i) (M.lit (1 / 2))) :
    |dec (w j) - axisRadius j| ≤ 8 * u := by
  induction j with
  | zero =>
    have h := hm.lit 4
    norm_num [axisRadius,hinit] at h ⊢
    linarith
  | succ j ih =>
    have prev := ih fun i hi => hstep i (by omega)
    have hR0 : 0 ≤ axisRadius j := by unfold axisRadius; positivity
    have hR : axisRadius j ≤ 4 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have hb := abs_le.mp prev
    have hw : |dec (w j)| ≤ 8 := abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hup := hm.mul (w j) (M.lit (1 / 2))
    rw [← hstep j (by omega), hh, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hup
    have hr := two_mul_axisRadius_succ j
    have hhalf : |dec (w j) * (1 / 2) - axisRadius (j + 1)| ≤ 4 * u := by
      rw [abs_le]; constructor <;> linarith [hb.1,hb.2]
    have htriangle := abs_sub_le (dec (w (j + 1))) (dec (w j) * (1 / 2)) (axisRadius (j + 1))
    nlinarith only [htriangle, hup, hhalf, mul_le_mul_of_nonneg_left hw hu]

/-- The actual addition or subtraction that records a child center incurs at most
$16u$ error relative to translating its stored parent by the ideal radius. It allows
the radius word itself to carry $8u$ error. -/
theorem axisCenter_update_roundoff {K : Type} {M : Ops.Machine K} {dec : K → ℝ} {u : ℝ}
    (hm : Ops.StdModel u dec M) (hu : 0 ≤ u) (c w : K) (r : ℝ)
    (hr : |dec w - r| ≤ 8 * u) (left : Bool)
    (hmag : |dec c + (if left then -dec w else dec w)| ≤ 8) :
    |dec (if left then M.sub c w else M.add c w) - (dec c + (if left then -r else r))| ≤
      16 * u := by
  cases left
  · simp only [Bool.false_eq_true, if_false] at hmag ⊢
    have h := abs_sub_le (dec (M.add c w)) (dec c + dec w) (dec c + r)
    rw [add_sub_add_left_eq_sub] at h
    linarith only [h, hm.add c w, mul_le_mul_of_nonneg_left hmag hu, hr]
  · simp only [if_true, ← sub_eq_add_neg] at hmag ⊢
    have h := abs_sub_le (dec (M.sub c w)) (dec c - dec w) (dec c - r)
    rw [sub_sub_sub_cancel_left, abs_sub_comm r (dec w)] at h
    linarith only [h, hm.sub c w, mul_le_mul_of_nonneg_left hmag hu, hr]

/-- Uniform local roundoff bounds along a path add linearly because each exact center
update is a translation. The path and the word errors may depend on all earlier cuts. -/
theorem axisCenter_roundoff (offset : ℝ) (left : ℕ → Bool) (stored : ℕ → ℝ)
    {e η : ℝ} (hinit : |stored 0 - offset| ≤ e) {j : ℕ}
    (hstep : ∀ i < j, |stored (i + 1) - (stored i +
      (if left i then -axisRadius (i + 1) else axisRadius (i + 1)))| ≤ η) :
    |stored j - axisCenter offset left j| ≤ e + j * η := by
  induction j with
  | zero => simpa [axisCenter] using hinit
  | succ j ih =>
    let d := if left j then -axisRadius (j + 1) else axisRadius (j + 1)
    have prev := ih fun i hi => hstep i (by omega)
    change |stored (j + 1) - (axisCenter offset left j + d)| ≤ _
    have h := abs_sub_le (stored (j + 1)) (stored j + d) (axisCenter offset left j + d)
    rw [add_sub_add_right_eq_sub] at h
    have hloc : |stored (j + 1) - (stored j + d)| ≤ η := hstep j (by omega)
    push_cast
    linarith

/-- Along any adaptive branch the actual radius multiplication and child-center
addition or subtraction give linear absolute center error. The depth cap is used only
to bound intermediate operand magnitudes. -/
theorem stored_axisCenter_error {K : Type} {M : Ops.Machine K} {dec : K → ℝ} {u : ℝ}
    (hm : Ops.StdModel u dec M) (hu : 0 ≤ u) (hu8 : 8 * u ≤ 1) (hh : dec (M.lit (1 / 2)) = 1 / 2)
    (radius center : ℕ → K) (left : ℕ → Bool) {offset e : ℝ} (ho : |offset| ≤ 1)
    (hw : radius 0 = M.lit 4) (hc : |dec (center 0) - offset| ≤ e) {j : ℕ}
    (hcap : e + j * (16 * u) ≤ 1)
    (hrad : ∀ i < j, radius (i + 1) = M.mul (radius i) (M.lit (1 / 2)))
    (hcenter : ∀ i < j, center (i + 1) = if left i then M.sub (center i) (radius (i + 1))
      else M.add (center i) (radius (i + 1))) :
    |dec (center j) - axisCenter offset left j| ≤ e + j * (16 * u) := by
  induction j with
  | zero => simpa [axisCenter] using hc
  | succ j ih =>
    have hc' : e + j * (16 * u) ≤ 1 := by push_cast at hcap; linarith
    have prev := ih hc' (fun i hi => hrad i (by omega)) (fun i hi => hcenter i (by omega))
    have wr := axisRadius_roundoff hm hu (by linarith) hh radius hw hrad
    let d := if left j then -axisRadius (j + 1) else axisRadius (j + 1)
    let w := if left j then -dec (radius (j + 1)) else dec (radius (j + 1))
    let C := axisCenter offset left j
    have hcw : |w - d| ≤ 8 * u := by
      dsimp only [w,d]; split <;> first | exact wr | simpa only [neg_sub_neg,abs_sub_comm] using wr
    have hideal : |C + d| ≤ 5 := by
      have enc := axisCenter_enclosure offset left (j + 1)
      have rpos : 0 ≤ axisRadius (j + 1) := by unfold axisRadius; positivity
      change |C + d - offset| + axisRadius (j + 1) ≤ 4 at enc
      have t := abs_add_le (C+d-offset) offset
      rw [sub_add_cancel] at t
      linarith
    have hdiff : |(dec (center j) + w) - (C+d)| ≤ (e + j*(16 * u)) + 8 * u := by
      rw [show dec (center j) + w - (C+d) = (dec (center j)-C) + (w-d) by ring]
      exact (abs_add_le _ _).trans (add_le_add prev hcw)
    have mag := abs_add_le (dec (center j) + w - (C+d)) (C+d)
    rw [sub_add_cancel] at mag
    have localErr := axisCenter_update_roundoff hm hu (center j) (radius (j + 1))
      (axisRadius (j + 1)) wr (left j) (show |dec (center j) + w| ≤ 8 by linarith)
    rw [← hcenter j (by omega)] at localErr
    change |dec (center (j + 1)) - (dec (center j) + d)| ≤ 16 * u at localErr
    have tr := abs_sub_le (dec (center (j + 1))) (dec (center j) + d) (C + d)
    rw [add_sub_add_right_eq_sub] at tr
    change |dec (center (j + 1)) - (C+d)| ≤ _
    push_cast
    linarith only [tr,prev,localErr]

end NLAlib.SpectralSubdivision
