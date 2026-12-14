/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.AssemblyCore
public import NLAlib.Krylov.Functions.ExponentialOptimality.MatchingFamilyODE

/-!
# Lanczos boundary coefficients for the matching-defect estimate

## Main results

* `lanczosTridiagonal_boundary_eq_coe_beta`
* `norm_lanczosTridiagonal_boundary`
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The boundary coupling of a Lanczos tridiagonal is a genuine Lanczos β. -/
theorem lanczosTridiagonal_boundary_eq_coe_beta (A : Matrix n n 𝕜) (b : n → 𝕜)
    {N m : ℕ} (hm0 : 0 < m) (hmN : m < N) :
    lanczosTridiagonal A b N ⟨m, hmN⟩ ⟨m - 1, by omega⟩ =
      ((lanczosState A b m).beta : 𝕜) := by
  simp only [lanczosTridiagonal, Matrix.of_apply]
  rw [if_neg (Fin.ne_of_val_ne (by simp; omega)), if_pos (show m = m - 1 + 1 by omega)]

omit [DecidableEq n] in
/-- The norm of the boundary coupling is the nonnegative real Lanczos β. -/
theorem norm_lanczosTridiagonal_boundary (A : Matrix n n 𝕜) (b : n → 𝕜)
    {N m : ℕ} (hm0 : 0 < m) (hmN : m < N) :
    ‖lanczosTridiagonal A b N ⟨m, hmN⟩ ⟨m - 1, by omega⟩‖ =
      (lanczosState A b m).beta := by
  rw [lanczosTridiagonal_boundary_eq_coe_beta A b hm0 hmN, RCLike.norm_ofReal,
    abs_of_nonneg (lanczosState_beta_nonneg A b m)]

/-- The natural-number index relations used by the DGK matching and defect bounds. -/
theorem dgk_matching_indices {k m : ℕ} (hk : 3 ≤ k) (hm : m = k - 1) :
    2 ≤ m ∧ m - 2 = k - 3 ∧ m + 1 = k := by
  omega

end NLAlib

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The Lanczos last coordinate is bounded by the peak degree-`k-3` defect.  This is the exact
pointwise `hz` input used by the interval assembly. -/
theorem _root_.Matrix.IsHermitian.norm_exp_last_lanczosTridiagonal_le_peakExpDefect
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hA0 : A.PosSemidef) (b : n → 𝕜)
    {q : ℕ} (hq : q + 1 = krylovGrade A b) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hk : 3 ≤ k) (hkgrade : k ≤ krylovGrade A b) (s : ↥(Set.Icc 0 t)) :
    ‖(cfc (fun x : ℝ => Real.exp (-(s : ℝ) * x))
        (lanczosTridiagonal A b (k - 1 + 1)) *ᵥ Pi.single 0 1) (Fin.last (k - 1))‖ ≤
      (s : ℝ) * ((2 * specNorm (lanczosTridiagonal A b (q + 1)) +
        (lanczosState A b (k - 1)).beta) *
        peakExpDefect (lanczosTridiagonal A b (q + 1)) (Pi.single 0 1) t (k - 3)) := by
  let T := lanczosTridiagonal A b (q + 1)
  have hT0 : T.PosSemidef := hA0.posSemidef_lanczosTridiagonal b (q + 1)
  have hD : ∀ r ∈ Set.Icc 0 (s : ℝ), polyDefectNat T (Pi.single 0 1)
      (fun x : ℝ => Real.exp (-r * x)) (k - 1 - 2) ≤
      peakExpDefect T (Pi.single 0 1) t (k - 3) := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hrt : r ≤ t := hr.2.trans s.property.2
    rw [show k - 1 - 2 = k - 3 by omega, ← expDefect_eq_polyDefectNat]
    exact expDefect_le_peakExpDefect hT0 ht (Pi.single 0 1) (k - 3) ⟨r, hr0, hrt⟩
  have hmain := hA.norm_exp_last_lanczosTridiagonal_le_mul hA0 b
    (N := q + 1) (m := k - 1) (by omega) (by omega) (by omega) hD s.property.1
  rw [norm_lanczosTridiagonal_boundary A b (m := k - 1) (by omega) (by omega)] at hmain
  have hmain' := hmain.trans_eq (by ring :
    (2 * specNorm (lanczosTridiagonal A b (q + 1)) +
        (lanczosState A b (k - 1)).beta) * peakExpDefect T (Pi.single 0 1) t (k - 3) * (s : ℝ) =
      (s : ℝ) * ((2 * specNorm (lanczosTridiagonal A b (q + 1)) +
        (lanczosState A b (k - 1)).beta) * peakExpDefect T (Pi.single 0 1) t (k - 3)))
  simpa only [T] using hmain'

end NLAlib
