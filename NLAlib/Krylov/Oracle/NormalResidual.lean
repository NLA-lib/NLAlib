/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.LeastSquares
public import NLAlib.Matrix.Pseudoinverse.LeastSquares

/-!
# Normal residuals of the bidiagonal recurrences

Track the image of the search direction under the normal operator without
assuming independence of the Golub–Kahan vectors.

## Main results

* `NLAlib.Krylov.OracleSolvers.qrState_normalResidual` gives the exact LSQR normal residual.
* `NLAlib.Krylov.OracleSolvers.mrState_normalResidual` gives the LSMR normal residual.
* `NLAlib.Krylov.OracleSolvers.mrState_eq_pinv_iff` characterizes exact termination.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers

open scoped Matrix

variable {m n : ℕ}

private theorem rotate_data (u b : ℝ) :
    let r := pivot u b
    let c := (givensCoeffs u b).1
    let s := (givensCoeffs u b).2
    c * r = u ∧ s * r = b ∧ c ^ 2 + s ^ 2 = 1 ∧ r ^ 2 = u ^ 2 + b ^ 2 := by
  have hr : pivot u b ^ 2 = u ^ 2 + b ^ 2 := by
    simp only [pivot, ← pow_two, Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + b ^ 2)]
  have hn := norm_givensCoeffs_fst_sq_add u b
  simp only [Real.norm_eq_abs, sq_abs] at hn
  refine ⟨?_, ?_, hn, hr⟩ <;> rw [rotation_eq] <;> split
  all_goals
    first
    | exact div_mul_cancel₀ _ (ne_of_gt ‹_›)
    | have hz : pivot u b = 0 := le_antisymm (le_of_not_gt ‹_›) (Real.sqrt_nonneg _)
      rw [hz] at hr
      simp only [hz, mul_zero]
      nlinarith [sq_nonneg u, sq_nonneg b]

private theorem rotate_direction (u b a : ℝ) (v w : Fin n → ℝ) :
    let r := pivot u b
    let c := (givensCoeffs u b).1
    let s := (givensCoeffs u b).2
    a • (b • v + a • w) - (s * a / r) • (r ^ 2 • v + (b * a) • w) =
      (c * a) ^ 2 • w := by
  obtain ⟨hc, hs, hn, _⟩ := rotate_data u b
  by_cases hr : pivot u b = 0
  · have hb : b = 0 := by rw [← hs, hr, mul_zero]
    subst b
    simp [rotation_eq, hr, smul_smul, pow_two]
  generalize (givensCoeffs u b).1 = c, (givensCoeffs u b).2 = s, pivot u b = r at *
  subst b
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  linear_combination -a ^ 2 * w i * hn

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)

private theorem direction (k : ℕ) :
    let q := qrState A b k
    Aᴴ *ᵥ A *ᵥ q.h = q.u ^ 2 • q.p.v + (gkStep A q.p).beta • (Aᴴ *ᵥ (gkStep A q.p).u) := by
  induction k with
  | zero =>
    let p := gkStart A b
    change Aᴴ *ᵥ A *ᵥ p.v = p.alpha ^ 2 • p.v + _
    have ha : Aᴴ *ᵥ p.u = p.alpha • p.v := (magnitude_smul_unitVector _).symm
    rw [(gkStep_products A p).1, Matrix.mulVec_add, Matrix.mulVec_smul, ha,
      Matrix.mulVec_smul, smul_smul, pow_two]
    rfl
  | succ k ih =>
    let q := qrState A b k
    let p := gkStep A q.p
    have hp : Aᴴ *ᵥ p.u = p.beta • q.p.v + p.alpha • p.v := (gkStep_products A q.p).2
    have hi : Aᴴ *ᵥ A *ᵥ q.h = pivot q.u p.beta ^ 2 • q.p.v +
        (p.beta * p.alpha) • p.v := by
      rw [(rotate_data q.u p.beta).2.2.2, add_smul, add_assoc]
      exact ih.trans (by rw [hp, smul_add, smul_smul, smul_smul, pow_two p.beta])
    let sn := (givensCoeffs q.u p.beta).2
    change Aᴴ *ᵥ A *ᵥ (p.v - (sn * p.alpha / pivot q.u p.beta) • q.h) =
      ((givensCoeffs q.u p.beta).1 * p.alpha) ^ 2 • p.v + _
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hi,
      (gkStep_products A p).1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hp,
      add_sub_right_comm]
    exact congrArg (· + (gkStep A p).beta • (Aᴴ *ᵥ (gkStep A p).u))
      (rotate_direction q.u p.beta p.alpha q.p.v p.v)

private theorem direction_image (k : ℕ) :
    let q := qrState A b k
    let p := gkStep A q.p
    Aᴴ *ᵥ A *ᵥ q.h = pivot q.u p.beta ^ 2 • q.p.v + (p.beta * p.alpha) • p.v := by
  let q := qrState A b k
  let p := gkStep A q.p
  dsimp only
  rw [direction, (gkStep_products A q.p).2, (rotate_data q.u p.beta).2.2.2,
    smul_add, smul_smul, smul_smul, add_smul, add_assoc, pow_two p.beta]

private theorem qr_residual_step (u b a f : ℝ) (v w : Fin n → ℝ) :
    let r := pivot u b
    let c := (givensCoeffs u b).1
    let s := (givensCoeffs u b).2
    (u * f) • v - (c * f / r) • (r ^ 2 • v + (b * a) • w) =
      (c * a * -(s * f)) • w := by
  obtain ⟨hc, hs, _, _⟩ := rotate_data u b
  by_cases hr : pivot u b = 0
  · have hu : u = 0 := by rw [← hc, hr, mul_zero]
    rw [hu] at hr ⊢
    simp [rotation_eq, hr]
  generalize (givensCoeffs u b).1 = c, (givensCoeffs u b).2 = s, pivot u b = r at *
  subst u b
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

/-- The exact LSQR normal residual points along the current right vector.
This identity also holds when a pivot vanishes. -/
theorem qrState_normalResidual (k : ℕ) :
    let q := qrState A b k
    Aᴴ *ᵥ (b - A *ᵥ q.x) = (q.u * q.f) • q.p.v := by
  induction k with
  | zero =>
    simp only [qrState, gkStart, Matrix.mulVec_zero, sub_zero]
    rw [mul_comm, ← smul_smul, magnitude_smul_unitVector, ← Matrix.mulVec_smul,
      magnitude_smul_unitVector]
  | succ k ih =>
    let q := qrState A b k
    let p := gkStep A q.p
    simp only [qrState, qrStep, Matrix.mulVec_add, Matrix.mulVec_smul, ← sub_sub,
      Matrix.mulVec_sub] at ih ⊢
    rw [ih, direction_image]
    exact qr_residual_step q.u p.beta p.alpha q.f q.p.v p.v

/-- The trailing axis from the second rotation in LSMR. -/
noncomputable def mrAxis : ℕ → Fin n → ℝ
  | 0 => (gkStart A b).v
  | k + 1 =>
    let s := mrState A b (k + 1)
    s.c • s.p.v - s.sn • mrAxis k

private theorem image_h (k : ℕ) :
    let s := mrState A b k
    let t := mrState A b (k + 1)
    Aᴴ *ᵥ A *ᵥ s.h = t.rho ^ 2 • s.p.v +
      (t.rho * (t.sn * t.rhoBar)) • t.p.v := by
  let s := mrState A b k
  let p := gkStep A s.p
  let r := pivot s.u p.beta
  let y := (givensCoeffs s.u p.beta).2 * p.alpha
  have he : r * ((givensCoeffs (s.c * r) y).2 * pivot (s.c * r) y) = p.beta * p.alpha := by
    rw [(rotate_data _ _).2.1]
    unfold y
    rw [← mul_assoc, mul_comm r, (rotate_data _ _).2.1]
  change Aᴴ *ᵥ A *ᵥ s.h = r ^ 2 • s.p.v +
    (r * ((givensCoeffs (s.c * r) y).2 * pivot (s.c * r) y)) • p.v
  rw [he]
  unfold r p s
  obtain ⟨hp, hh, hu⟩ := shared_directions A b k
  rw [hh, hu, hp]
  exact direction_image A b k

private theorem combine (r c a zeta : ℝ) (v z w d : Fin n → ℝ)
    (hv : v - zeta • d = c • z) :
    r ^ 2 • v + (r * a) • w - (zeta * r * r) • d =
      r • ((c * r) • z + a • w) := by
  rw [sub_eq_iff_eq_add.mp hv]
  module

private theorem image_d (k : ℕ)
    (hi : let s := mrState A b k
          s.p.v - (s.sn / (s.rho * s.rhoBar)) • (Aᴴ *ᵥ A *ᵥ s.d) = s.c • mrAxis A b k) :
    let t := mrState A b (k + 1)
    Aᴴ *ᵥ A *ᵥ t.d =
      (t.rho * t.rhoBar) • (t.c • mrAxis A b k + t.sn • t.p.v) := by
  let s := mrState A b k
  let t := mrState A b (k + 1)
  have hc : t.c * t.rhoBar = s.c * t.rho :=
    (rotate_data (s.c * t.rho) ((givensCoeffs s.u t.p.beta).2 * t.p.alpha)).1
  have hd : t.d = s.h - (s.sn / (s.rho * s.rhoBar) * t.rho * t.rho) • s.d := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    rfl
  change Aᴴ *ᵥ A *ᵥ t.d = _
  rw [hd, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
    image_h A b k]
  refine (combine t.rho s.c (t.sn * t.rhoBar) _ s.p.v (mrAxis A b k) t.p.v
    (Aᴴ *ᵥ A *ᵥ s.d) hi).trans ?_
  rw [← hc]
  change _ = (t.rho * t.rhoBar) • (t.c • mrAxis A b k + t.sn • t.p.v)
  module

private theorem pivots (k : ℕ) (hu : (mrState A b k).u ≠ 0) (hc : (mrState A b k).c ≠ 0) :
    let s := mrState A b k
    let t := mrState A b (k + 1)
    t.rho * t.rhoBar ≠ 0 ∧ (givensCoeffs s.u t.p.beta).1 ≠ 0 ∧ t.c ≠ 0 := by
  let s := mrState A b k
  let t := mrState A b (k + 1)
  have h₁ : (givensCoeffs s.u t.p.beta).1 * t.rho ≠ 0 :=
    (rotate_data s.u t.p.beta).1.trans_ne hu
  have h₂ : t.c * t.rhoBar ≠ 0 :=
    (rotate_data (s.c * t.rho) ((givensCoeffs s.u t.p.beta).2 * t.p.alpha)).1.trans_ne
      (mul_ne_zero hc (right_ne_zero_of_mul h₁))
  exact ⟨mul_ne_zero (right_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₂),
    left_ne_zero_of_mul h₁, left_ne_zero_of_mul h₂⟩

private theorem active (k : ℕ) (hf : (mrState A b k).f ≠ 0) :
    (mrState A b k).u ≠ 0 ∧ (mrState A b k).c ≠ 0 := by
  induction k with
  | zero =>
    simp only [mrState, ne_eq, mul_eq_zero, not_or] at hf
    exact ⟨hf.1, one_ne_zero⟩
  | succ k ih =>
    let s := mrState A b k
    let t := mrState A b (k + 1)
    have hn : t.sn * s.f ≠ 0 := neg_ne_zero.mp hf
    obtain ⟨hu, hc⟩ := ih (right_ne_zero_of_mul hn)
    obtain ⟨_, hr, ht⟩ := pivots A b k hu hc
    have ha : t.p.alpha ≠ 0 := by
      intro hz
      apply left_ne_zero_of_mul hn
      change (givensCoeffs (s.c * t.rho) ((givensCoeffs s.u t.p.beta).2 * t.p.alpha)).2 = 0
      rw [hz, mul_zero, givensCoeffs_snd_zero]
    exact ⟨mul_ne_zero hr ha, ht⟩

private theorem second_rotation (c s f : ℝ) (v z : Fin n → ℝ) (hn : c ^ 2 + s ^ 2 = 1) :
    f • z - (c * f) • (c • z + s • v) = -(s * f) • (c • v - s • z) ∧
    v - s • (c • z + s • v) = c • (c • v - s • z) := by
  constructor <;> funext i <;>
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  · linear_combination -f * z i * hn
  · linear_combination -v i * hn

private theorem mr_invariant (k : ℕ) :
    let s := mrState A b k
    Aᴴ *ᵥ (b - A *ᵥ s.x) = s.f • mrAxis A b k ∧
      (s.f ≠ 0 → s.p.v - (s.sn / (s.rho * s.rhoBar)) • (Aᴴ *ᵥ A *ᵥ s.d) =
        s.c • mrAxis A b k) := by
  induction k with
  | zero =>
    refine ⟨qrState_normalResidual A b 0, ?_⟩
    simp [mrState, mrAxis]
  | succ k ih =>
    let s := mrState A b k
    let t := mrState A b (k + 1)
    have he : Aᴴ *ᵥ (b - A *ᵥ t.x) = s.f • mrAxis A b k -
        (t.c * s.f / (t.rho * t.rhoBar)) • (Aᴴ *ᵥ A *ᵥ t.d) := by
      have hx : t.x = s.x + (t.c * s.f / (t.rho * t.rhoBar)) • t.d := rfl
      rw [hx, Matrix.mulVec_add, Matrix.mulVec_smul, ← sub_sub, Matrix.mulVec_sub,
        ih.1, Matrix.mulVec_smul]
    change Aᴴ *ᵥ (b - A *ᵥ t.x) = -(t.sn * s.f) • mrAxis A b (k + 1) ∧
      (-(t.sn * s.f) ≠ 0 → t.p.v - (t.sn / (t.rho * t.rhoBar)) • (Aᴴ *ᵥ A *ᵥ t.d) =
        t.c • mrAxis A b (k + 1))
    rw [he]
    by_cases hf : s.f = 0
    · simp [hf]
    obtain ⟨hu, hc⟩ := active A b k hf
    have h := (pivots A b k hu hc).1
    have hn : t.c ^ 2 + t.sn ^ 2 = 1 :=
      (rotate_data (s.c * t.rho) ((givensCoeffs s.u t.p.beta).2 * t.p.alpha)).2.2.1
    have hd : Aᴴ *ᵥ A *ᵥ t.d =
        (t.rho * t.rhoBar) • (t.c • mrAxis A b k + t.sn • t.p.v) := image_d A b k (ih.2 hf)
    rw [hd, smul_smul, div_mul_cancel₀ _ h]
    obtain ⟨hx, hv⟩ := second_rotation t.c t.sn s.f t.p.v (mrAxis A b k) hn
    refine ⟨hx, fun _ => ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ h]
    exact hv

/-- The second rotation tracks the exact normal residual, including at breakdown. -/
theorem mrState_normalResidual (k : ℕ) :
    Aᴴ *ᵥ (b - A *ᵥ (mrState A b k).x) = (mrState A b k).f • mrAxis A b k :=
  (mr_invariant A b k).1

private theorem exact_iff {x : Fin n → ℝ} {k : ℕ}
    (hx : x ∈ krylovSpace (Aᴴ * A) (Aᴴ *ᵥ b) k) :
    x = pinv A *ᵥ b ↔ Aᴴ *ᵥ (b - A *ᵥ x) = 0 := by
  rw [← isLeastSquaresSolution_iff_conjTranspose_mulVec_sub_eq_zero]
  refine ⟨fun h => h.symm ▸ isLeastSquaresSolution_pinv_mulVec A b, fun h => ?_⟩
  have hr : krylovSpace (Aᴴ * A) (Aᴴ *ᵥ b) k ≤ LinearMap.range Aᴴ.mulVecLin := by
    rw [krylovSpace_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    dsimp only
    cases j.val with
    | zero =>
      rw [pow_zero, Matrix.one_mulVec]
      exact ⟨b, rfl⟩
    | succ i =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := hr hx
  change Aᴴ *ᵥ w = x at hw
  rw [← h.pinv_mulVec_mulVec, Matrix.mulVec_mulVec, pinv_mul, ← hw,
    rangeProjector_mulVec_mulVec]

/-- LSQR reaches the minimum-norm least-squares solution exactly when a factor
of the normal residual vanishes. No rank hypothesis is needed. -/
theorem qrState_eq_pinv_iff (k : ℕ) :
    let s := qrState A b k
    s.x = pinv A *ᵥ b ↔ s.u = 0 ∨ s.f = 0 ∨ s.p.v = 0 := by
  simp only [exact_iff A b (qrState_mem A b k), qrState_normalResidual, smul_eq_zero,
    mul_eq_zero, or_assoc]

/-- LSMR reaches the minimum-norm least-squares solution exactly when the
trailing right-hand side or its rotated axis vanishes. -/
theorem mrState_eq_pinv_iff (k : ℕ) :
    (mrState A b k).x = pinv A *ᵥ b ↔ (mrState A b k).f = 0 ∨ mrAxis A b k = 0 := by
  rw [exact_iff A b (mrState_mem A b k).1, mrState_normalResidual, smul_eq_zero]

end NLAlib.Krylov.OracleSolvers
