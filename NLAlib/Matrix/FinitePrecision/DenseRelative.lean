/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.TriangularSolve

/-!
# Relative-error guarantees for dense kernels

The relative-error profile takes a unit roundoff, an upper range and a dimension
factor for each kernel. Multiplication measures error against the product of
the input norms, QR against the input norm, and triangular solve against the
residual scale. All norms are spectral.

## Main results

* `NLAlib.DenseRelative.qr_iff_exists_perturbation`
  expresses the QR backward error as a perturbation of the input.
-/

@[expose] public section

namespace NLAlib.DenseRelative

variable {K E : Type} {𝕜 : Type*} [RCLike 𝕜]

/-- Relative forward error for the rectangular product and for a Hermitian
square reconstructed from its upper triangle. [Shah2024, Definition 1.1] -/
abbrev mul (dec : E → 𝕜) (u Ω : ℝ) (μ : ℕ → ℝ) (mm : MatMulMap E) : Prop :=
  IsMatMulErr dec u 0 Ω μ mm

/-- Normwise relative backward error and near orthogonality for full QR.
[Shah2024, Definition 1.2] -/
abbrev qr (dec : E → 𝕜) (u Ω : ℝ) (μ : ℕ → ℝ) (factor : QRMap E) : Prop :=
  IsQRErr dec u 0 Ω μ factor

/-- Full QR backward stability in input-perturbation form. The returned triangular
factor is the exact factor of a nearby input with a unitary basis close to the
returned basis. The same unitary witnesses both bounds. -/
theorem qr_iff_exists_perturbation (dec : E → 𝕜) (u Ω : ℝ) (μ : ℕ → ℝ) (factor : QRMap E) :
    qr dec u Ω μ factor ↔ ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) E),
      specNorm (A.map dec) ≤ Ω →
      IsUpperTrapezoidal ((factor A).2.map dec) ∧
      ∃ (U : Matrix (Fin m) (Fin m) 𝕜) (Δ : Matrix (Fin m) (Fin n) 𝕜),
        HasOrthonormalCols U ∧ A.map dec + Δ = U * (factor A).2.map dec ∧
        specNorm (U - (factor A).1.map dec) ≤ μ (max m n) * u ∧
        specNorm Δ ≤ μ (max m n) * u * specNorm (A.map dec) := by
  constructor
  · intro h m n A inRange
    obtain ⟨tri, U, unit, basis, residual⟩ := h A inRange
    refine ⟨tri, U, U * (factor A).2.map dec - A.map dec, unit, by abel, basis, ?_⟩
    rwa [specNorm_sub_comm, ← max_eq_left (specNorm_nonneg (A.map dec))]
  · intro h m n A inRange
    obtain ⟨tri, U, Δ, unit, eqn, basis, pert⟩ := h A inRange
    refine ⟨tri, U, unit, basis, ?_⟩
    rwa [← eqn, sub_add_cancel_left, specNorm_neg, max_eq_left (specNorm_nonneg _)]

/-- Relative residual for a checked right triangular solve on its admitted
range and conditioning domain. [Higham2002, Chapter 8] -/
abbrev trsm (dec : E → 𝕜) (ok : K → Prop) (u Ω : ℝ) (μ : ℕ → ℝ)
    (solve : Ops.RightUpperSolve K E) : Prop :=
  IsTrsmErr dec ok u 0 Ω μ solve

end NLAlib.DenseRelative
