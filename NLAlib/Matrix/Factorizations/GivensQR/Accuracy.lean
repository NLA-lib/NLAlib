/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.GivensQR.Trace
public import NLAlib.Matrix.FinitePrecision.RectangularGivensQR
public import NLAlib.Matrix.FinitePrecision.Machine

/-!
# Stability of the scalar rectangular QR kernel

The common unitary in the QR contract is the product of the exact reference rotations
for the pivots visited by the scalar program. The local row error includes explicit zeroing.

## Main results

* `NLAlib.GivensQR.isQRErr`
  establishes the rectangular QR error contract for the scalar word map.
-/
@[expose] public section
namespace NLAlib.GivensQR
open Ops RectangularGivensQR
open scoped Matrix

/-- The complex word QR map corresponding to the scalar program's rectangular traversal. -/
noncomputable def wordMap (M : Machine ℝ) : QRMap (ℝ × ℝ) := fun {_ _} A =>
  let out := fold M ⟨1, decodeMatrix id A⟩
  (out.q.map (fun z => (z.re, z.im)), out.r.map (fun z => (z.re, z.im)))

/-- Backward stability and triangularity for the factors produced by the actual trace. -/
theorem fold_backward {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : 0 ≤ u) (small : u ≤ 1 / 100) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    let out := fold M ⟨1, A⟩
    IsUpperTrapezoidal out.r ∧
      ∃ V : Matrix (Fin m) (Fin m) ℂ, HasOrthonormalCols V ∧
        specNorm (V - out.q) ≤ errorCoefficient u (max m n) * u ∧
        specNorm (A - V * out.r) ≤ errorCoefficient u (max m n) * u * specNorm A := by
  let P (a : ℕ) (s : Factors m n) := Stable A (24 * u) a s.q s.r
  have next (a : ℕ) (d : Fin n) (i k : Fin m) (s : Factors m n) (adj : k.val = i.val + 1)
      (earlier : ∀ c < d, s.r i c = 0 ∧ s.r k c = 0) (prev : P a s) :
      P (a + 1) (step M d i k s) := by
    have different : i ≠ k := by intro eq; subst k; omega
    exact prev.rotate hu different (norm_givensCoeffs_fst_sq_add (s.r i d) (s.r k d))
      (eliminationRows_error hM hu small different d s.r earlier)
      (eliminationBasis_error hM hu small different d s.r s.q)
  obtain ⟨a, count, stable, upper⟩ := fold_invariant M (⟨1, A⟩ : Factors m n) P
    (Stable.initial A (24 * u)) next
  have steps : a ≤ (max m n) ^ 2 := count.trans (by
    rw [pow_two]
    exact Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))
  exact ⟨upper, stable.backward hu steps⟩

/-- The scalar QR word map meets the zero-floor kernel contract in every finite dimension.
The coefficient is at most $48d^2$ whenever $24d^2 u\le 1/2$. -/
theorem isQRErr {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (hu : 0 ≤ u)
    (small : u ≤ 1 / 100) (bound : ℝ) :
    IsQRErr (decodeComplex id) u 0 bound (errorCoefficient u) (wordMap M) := by
  intro m n A _
  have unpack {k t : ℕ} (X : Matrix (Fin k) (Fin t) ℂ) :
      (X.map (fun z => (z.re, z.im))).map (decodeComplex id) = X := by ext; rfl
  have h := fold_backward hM hu small (decodeMatrix id A)
  simpa only [wordMap, unpack, decodeMatrix, max_eq_left (specNorm_nonneg _)] using h

end NLAlib.GivensQR
