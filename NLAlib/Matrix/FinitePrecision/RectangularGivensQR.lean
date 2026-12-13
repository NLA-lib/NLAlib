/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.GivensChain

/-!
# Backward error of a rectangular Givens QR trace

The same unitary factor tracks the accumulated basis and the triangularized matrix.
The per-step bounds include the explicit zero written at each eliminated pivot.

## Main results

* `NLAlib.RectangularGivensQR.errorCoefficient_le`
  bounds the QR error coefficient under a dimension-dependent precision condition.
-/
@[expose] public section
namespace NLAlib
open scoped Matrix

namespace RectangularGivensQR
variable {m n : ℕ}

/-- Relative norm growth and backward error after a prefix of the elimination trace. -/
def Stable (A : Matrix (Fin m) (Fin n) ℂ) (η : ℝ) (k : ℕ)
    (Q : Matrix (Fin m) (Fin m) ℂ) (R : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  specNorm Q ≤ (1 + η) ^ k ∧ specNorm R ≤ (1 + η) ^ k * specNorm A ∧
  ∃ V : Matrix (Fin m) (Fin m) ℂ, HasOrthonormalCols V ∧
    specNorm (V - Q) ≤ (1 + η) ^ k - 1 ∧
    specNorm (A - V * R) ≤ ((1 + η) ^ k - 1) * specNorm A

/-- Initialization at the identity basis and a copy of the input. -/
theorem Stable.initial (A : Matrix (Fin m) (Fin n) ℂ) (η : ℝ) : Stable A η 0 1 A := by
  simp only [Stable, pow_zero, one_mul, sub_self, zero_mul]
  exact ⟨specNorm_one_le, le_rfl, 1, by simp [HasOrthonormalCols], by simp, by simp⟩

private theorem norm_le_from_error {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) :
    specNorm X ≤ specNorm (X - Y) + specNorm Y := by
  simpa using specNorm_add_le (X - Y) Y

/-- One step accumulates the row and column errors relative to the same unitary rotation. -/
theorem Stable.step {A R R' : Matrix (Fin m) (Fin n) ℂ}
    {Q Q' G : Matrix (Fin m) (Fin m) ℂ} {η : ℝ} {k : ℕ}
    (prev : Stable A η k Q R) (hη : 0 ≤ η) (hG : HasOrthonormalCols G)
    (rows : specNorm (R' - G * R) ≤ η * specNorm R)
    (cols : specNorm (Q' - Q * Gᴴ) ≤ η * specNorm Q) : Stable A η (k + 1) Q' R' := by
  obtain ⟨qnorm, rnorm, V, hV, qerr, rerr⟩ := prev
  have ec := cols.trans (mul_le_mul_of_nonneg_left qnorm hη)
  have er := rows.trans (mul_le_mul_of_nonneg_left rnorm hη)
  have qplus := norm_le_from_error Q' (Q * Gᴴ)
  have rplus := norm_le_from_error R' (G * R)
  rw [hG.conjTranspose.specNorm_mul_right] at qplus
  rw [hG.specNorm_mul_left] at rplus
  simp only [Stable, pow_succ]
  refine ⟨by nlinarith, by nlinarith, V * Gᴴ, hV.mul hG.conjTranspose, ?_, ?_⟩
  · have eq : V * Gᴴ - Q' = (V - Q) * Gᴴ + (Q * Gᴴ - Q') := by rw [Matrix.sub_mul]; abel
    rw [eq]
    apply (specNorm_add_le _ _).trans
    rw [hG.conjTranspose.specNorm_mul_right, specNorm_sub_comm (Q * Gᴴ)]
    linarith
  · have eq : A - V * Gᴴ * R' = (A - V * R) + V * Gᴴ * (G * R - R') := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc (V * Gᴴ) G R, Matrix.mul_assoc V Gᴴ G,
        hG.conjTranspose_mul_self, Matrix.mul_one]
      abel
    rw [eq]
    apply (specNorm_add_le _ _).trans
    rw [(hV.mul hG.conjTranspose).specNorm_mul_left, specNorm_sub_comm (G * R)]
    nlinarith

/-- All-orders coefficient for at most $d^2$ rotations with local spectral error $24u$. -/
noncomputable def errorCoefficient (u : ℝ) (d : ℕ) : ℝ :=
  24 * (d : ℝ) ^ 2 * (1 + 24 * u) ^ (d ^ 2)

/-- Convert the accumulated geometric growth into the coefficient used in a kernel contract. -/
theorem error_le_coefficient {k d : ℕ} {u : ℝ} (hu : 0 ≤ u) (hk : k ≤ d ^ 2) :
    (1 + 24 * u) ^ k - 1 ≤ errorCoefficient u d * u := by
  have h1 : 1 ≤ 1 + 24 * u := by linarith
  rw [← sum_mul_one_add_pow]
  calc
    _ ≤ ∑ _j ∈ Finset.range k, 24 * u * (1 + 24 * u) ^ (d ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      gcongr
      exact (Nat.le_of_lt (Finset.mem_range.mp hi)).trans hk
    _ = (k : ℝ) * (24 * u * (1 + 24 * u) ^ (d ^ 2)) := by simp
    _ ≤ ((d ^ 2 : ℕ) : ℝ) * (24 * u * (1 + 24 * u) ^ (d ^ 2)) := by
      gcongr
    _ = _ := by push_cast; unfold errorCoefficient; ring

/-- Both updated factors use the same exact reference rotation. -/
theorem Stable.rotate {A R R' : Matrix (Fin m) (Fin n) ℂ} {Q Q' : Matrix (Fin m) (Fin m) ℂ}
    {u : ℝ} {k : ℕ} (prev : Stable A (24 * u) k Q R) (hu : 0 ≤ u)
    {i j : Fin m} (hij : i ≠ j) {c s : ℂ} (cs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1)
    (rows : IsRoundedRowRotation (12 * u) i j c s R R')
    (cols : IsRoundedColRotation (12 * u) i j c s Q Q') : Stable A (24 * u) (k + 1) Q' R' := by
  apply prev.step (by positivity) (hasOrthonormalCols_givens hij cs)
  · simpa only [← mul_assoc, show (2 : ℝ) * 12 = 24 by norm_num] using
      rows.specNorm_sub_le (by positivity)
  · simpa only [← mul_assoc, show (2 : ℝ) * 12 = 24 by norm_num] using
      cols.specNorm_sub_le (by positivity)

/-- Extract the two rectangular backward-error inequalities with a common unitary. -/
theorem Stable.backward {A R : Matrix (Fin m) (Fin n) ℂ} {Q : Matrix (Fin m) (Fin m) ℂ}
    {u : ℝ} {k d : ℕ} (h : Stable A (24 * u) k Q R) (hu : 0 ≤ u) (hk : k ≤ d ^ 2) :
    ∃ V : Matrix (Fin m) (Fin m) ℂ, HasOrthonormalCols V ∧
      specNorm (V - Q) ≤ errorCoefficient u d * u ∧
      specNorm (A - V * R) ≤ errorCoefficient u d * u * specNorm A := by
  obtain ⟨_, _, V, hv, hq, hr⟩ := h
  have e := error_le_coefficient hu hk
  exact ⟨V, hv, hq.trans e, hr.trans (mul_le_mul_of_nonneg_right e (specNorm_nonneg _))⟩

/-- The dimension-dependent backward error coefficient is nonnegative. -/
theorem errorCoefficient_nonneg {u : ℝ} (hu : 0 ≤ u) (d : ℕ) : 0 ≤ errorCoefficient u d := by
  unfold errorCoefficient
  positivity

/-- Dimension monotonicity required by algorithms calling QR on smaller subproblems. -/
theorem errorCoefficient_mono {u : ℝ} (hu : 0 ≤ u) : Monotone (errorCoefficient u) := by
  intro d e h
  unfold errorCoefficient
  have h1 : 1 ≤ 1 + 24 * u := by linarith
  gcongr

/-- At the usual precision for this order the all-orders coefficient is at most $48d^2$. -/
theorem errorCoefficient_le {u : ℝ} {d : ℕ} (hu : 0 ≤ u) (small : (d : ℝ) ^ 2 * (24 * u) ≤ 1 / 2) :
    errorCoefficient u d ≤ 48 * (d : ℝ) ^ 2 := by
  have h0 : 0 ≤ ((d ^ 2 : ℕ) : ℝ) * (24 * u) := by positivity
  have hs : ((d ^ 2 : ℕ) : ℝ) * (24 * u) ≤ 1 / 2 := by simpa using small
  have h := Ops.one_add_pow_sub_one_le (by positivity : 0 ≤ 24 * u)
    (show ((d ^ 2 : ℕ) : ℝ) * (24 * u) ≤ 1 by linarith)
  have sq := pow_le_pow_left₀ h0 hs 2
  have upper : (1 + 24 * u) ^ (d ^ 2) ≤ 2 := by nlinarith
  unfold errorCoefficient
  calc
    _ ≤ 24 * (d : ℝ) ^ 2 * 2 := by gcongr
    _ = _ := by ring

end RectangularGivensQR
end NLAlib
