/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.OpsMachine

/-!
# Mixed finite arithmetic in the matrix-machine contract

A mixed bound with relative coefficient $u$ and additive allowance $\eta$ implies
the matrix-machine bound $2u\max(\lvert x \rvert,\tau)$ whenever $\eta\le u\tau$.

## Main results

* `NLAlib.Ops.MixedModel.isArithAccurate_toFloatMachine` converts the scalar inequalities
  and a supplied multiplication guarantee into the matrix arithmetic contract.
-/

@[expose] public section

namespace NLAlib.Ops.MixedModel

variable {K : Type} {M : Machine K} {dec : K → ℝ} {u η τ Ω : ℝ} {safe : ℝ → Prop}

private theorem rounding (h : MixedModel u η dec M safe) (floor : η ≤ u * τ)
    (range : ∀ x, |x| ≤ Ω → safe x) {x z : ℝ}
    (err : safe x → |z - x| ≤ u * |x| + η) : IsRoundingOf (2 * u) τ Ω x z := by
  intro hx
  have hm₁ := mul_le_mul_of_nonneg_left (le_max_left |x| τ) h.roundoff_nonneg
  have hm₂ := mul_le_mul_of_nonneg_left (le_max_right |x| τ) h.roundoff_nonneg
  rw [abs_sub_comm]
  calc
    _ ≤ u * |x| + η := err (range _ hx)
    _ ≤ u * max |x| τ + u * max |x| τ := add_le_add hm₁ (floor.trans hm₂)
    _ = _ := by ring

/-- Finite scalar arithmetic with a nonzero additive error floor supplies Shah's arithmetic
contract at double the base unit roundoff. No out-of-range scalar result is assumed accurate. -/
theorem isArithAccurate_toFloatMachine (h : MixedModel u η dec M safe)
    (floor : η ≤ u * τ) (range : ∀ x, |x| ≤ Ω → safe x) (zero : dec (M.lit 0) = 0)
    (one : dec (M.lit 1) = 1) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (unif : K → ℝ → K) (normal : ℂ → K × K) (μ : ℕ → ℝ)
    (multiply : IsMatMulErr (decodeComplex dec) (2 * u) τ Ω μ mm) :
    (M.toFloatMachine dec mm qr unif normal).IsArithAccurate dec (2 * u) τ Ω μ where
  dec_zero := zero
  dec_one := one
  ofNat n := rounding h floor range (by
    simpa only [Machine.toFloatMachine, Rat.cast_natCast] using h.lit (n : ℚ))
  add x y := rounding h floor range (h.add x y)
  sub x y := rounding h floor range (h.sub x y)
  mul x y := rounding h floor range (h.mul x y)
  div x y hy := rounding h floor range (h.div x y hy)
  dec_neg := h.neg
  le_iff x y := by simp [Machine.toFloatMachine]
  toNat_eq _ := rfl
  isMatMulErr := multiply

end NLAlib.Ops.MixedModel
