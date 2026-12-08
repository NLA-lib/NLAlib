/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.Machine
public import NLAlib.Matrix.Perturbation.Inverse
public import NLAlib.Ops.Catalog.Matrix

/-!
# Residual and forward error of a checked right triangular solve

A backend solves a rectangular block of right-hand sides against one upper triangular
matrix. The contract requires success on its numerical domain, including a normwise
residual bound for the returned words.

## Main results

* `NLAlib.IsTrsmErr.exists_specNorm_sub_mul_inv_le` bounds the forward error of the
  returned solution in terms of the right-hand side and the triangular factor.
-/

@[expose] public section

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {K E : Type}

/-- Numerical contract for the checked right solve $XR=B$. In the admitted range the
kernel must return success and have residual at most $a(\|X\|\|R\|+\|B\|+\tau)$,
where $a=\mu(\max(r,n))u$. The range includes an upper bound on the intermediate
solution scale, and the conditioning test requires $a\|R\|\|R^{-1}\|\le 1/2$.
[Higham2002, Chapter 8], normwise form with a dimension factor. -/
def IsTrsmErr (dec : E → 𝕜) (ok : K → Prop) (u τ Ω : ℝ) (μ : ℕ → ℝ)
    (solve : Ops.RightUpperSolve K E) : Prop :=
  ∀ {r n : ℕ} (R : Matrix (Fin n) (Fin n) E) (B : Matrix (Fin r) (Fin n) E),
    let D := R.map dec
    let F := B.map dec
    let a := μ (max r n) * u
    D.IsUpperTriangular → IsUnit D →
    max (specNorm D) (max (specNorm F) ((specNorm F + τ) * specNorm D⁻¹)) ≤ Ω →
    a * specNorm D * specNorm D⁻¹ ≤ 1 / 2 →
    ∃ X flag, solve R B = some (X, flag) ∧ ok flag ∧
      specNorm (X.map dec * D - F) ≤ a * (specNorm (X.map dec) * specNorm D + specNorm F + τ)

/-- An accurate triangular kernel returns a solution with an a priori forward-error
bound. The right-hand side may have any number of rows. [Higham2002, Chapter 8]. -/
theorem IsTrsmErr.exists_specNorm_sub_mul_inv_le
    {dec : E → 𝕜} {ok : K → Prop} {u τ Ω : ℝ} {μ : ℕ → ℝ} {solve : Ops.RightUpperSolve K E}
    (h : IsTrsmErr dec ok u τ Ω μ solve) {r n : ℕ}
    (R : Matrix (Fin n) (Fin n) E) (B : Matrix (Fin r) (Fin n) E)
    (ha : 0 ≤ μ (max r n) * u) (ht : (R.map dec).IsUpperTriangular) (hu : IsUnit (R.map dec))
    (hΩ : max (specNorm (R.map dec)) (max (specNorm (B.map dec))
      ((specNorm (B.map dec) + τ) * specNorm (R.map dec)⁻¹)) ≤ Ω)
    (hc : μ (max r n) * u * specNorm (R.map dec) * specNorm (R.map dec)⁻¹ ≤ 1 / 2) :
    let D := R.map dec
    let F := B.map dec
    ∃ X flag, solve R B = some (X, flag) ∧ ok flag ∧
      specNorm (X.map dec - F * D⁻¹) ≤ 2 * (μ (max r n) * u) * specNorm D⁻¹ *
        (specNorm F * specNorm D⁻¹ * specNorm D + specNorm F + τ) := by
  intro D F
  obtain ⟨X, flag, hr, hf, he⟩ := h R B ht hu hΩ hc
  refine ⟨X, flag, hr, hf, ?_⟩
  let Z := X.map dec - F * D⁻¹
  have hi : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hid : Z = (X.map dec * D - F) * D⁻¹ := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hi, Matrix.mul_one]
  have hz := (specNorm_mul_le (X.map dec * D - F) D⁻¹).trans
    (mul_le_mul_of_nonneg_right he (specNorm_nonneg _))
  rw [← hid] at hz
  have hx : specNorm (X.map dec) ≤ specNorm Z + specNorm F * specNorm D⁻¹ := by
    calc
      _ = specNorm (Z + F * D⁻¹) := by simp [Z]
      _ ≤ _ := (specNorm_add_le Z (F * D⁻¹)).trans (add_le_add le_rfl (specNorm_mul_le F D⁻¹))
  change specNorm Z ≤ _
  have bound : specNorm Z ≤ (μ (max r n) * u) *
      ((specNorm Z + specNorm F * specNorm D⁻¹) * specNorm D + specNorm F + τ) *
      specNorm D⁻¹ := by
    apply hz.trans
    gcongr
  change μ (max r n) * u * specNorm D * specNorm D⁻¹ ≤ 1 / 2 at hc
  nlinarith only [bound, mul_le_mul_of_nonneg_right hc (specNorm_nonneg Z)]

end NLAlib
