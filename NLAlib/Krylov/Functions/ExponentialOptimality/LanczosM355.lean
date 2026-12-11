/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.M354
public import NLAlib.Krylov.Functions.ExponentialOptimality.M355Energy
public import NLAlib.Krylov.Functions.ExponentialOptimality.M355Shift
public import NLAlib.Krylov.Functions.ExponentialOptimality.M355Integrals
public import NLAlib.Krylov.Functions.ExponentialOptimality.SecondShift

/-!
# Lanczos realization of the Jacobi comparison estimates

Establish the comparison hypotheses for the real Jacobi matrix from a Lanczos run.

## Main results

* `lanczos_real_jacobi_m355`
-/

set_option maxHeartbeats 800000

open Filter MeasureTheory NormedSpace Polynomial
open scoped Topology Matrix ComplexOrder MatrixOrder NNReal BigOperators

@[expose] public section

namespace NLAlib

open NLAlib

/-- M3.5.5 for the full-grade real Lanczos block, in the error--tail form used by
final constant-two assembly. -/
theorem lanczos_real_jacobi_m355 {𝕜 N : Type*} [RCLike 𝕜] [Fintype N] [DecidableEq N]
    {A : Matrix N N 𝕜} (hA : A.PosSemidef) (b : N → 𝕜) {q : ℕ}
    (hq : q + 1 = krylovGrade A b) {k : ℕ} [NeZero k] (hkq : k < q + 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : specNorm (lanczosTridiagonalReal A b (q + 1)) ≤ ρ) :
    let J := lanczosTridiagonalReal A b (q + 1)
    ‖WithLp.toLp 2 (cfc Real.exp J *ᵥ Pi.single 0 1 -
        Function.extend (Fin.castLE hkq.le)
          (cfc Real.exp (J.submatrix (Fin.castLE hkq.le) (Fin.castLE hkq.le)) *ᵥ
            Pi.single 0 1) 0)‖ ≤
      Real.sqrt (2 + 2 * ρ) * ‖WithLp.toLp 2 (fun i : Fin (q + 1 - k) =>
        dgkExpCurve J 0 1 (dgkTailIndex hkq i))‖ := by
  dsimp only
  let J := lanczosTridiagonalReal A b (q + 1)
  let K := J.submatrix (Fin.castLE hkq.le) (Fin.castLE hkq.le)
  let θ := specNorm K
  let B := J - θ • (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
  let cut := dgkCutoff (Nat.pos_of_ne_zero (NeZero.ne k)) hkq
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hJh : J.IsHermitian := isHermitian_lanczosTridiagonalReal hA.1 b (q + 1)
  have hJ0 : J.PosSemidef := hA.posSemidef_lanczosTridiagonalReal b (q + 1)
  have hJtr : IsTridiagonal J := isTridiagonal_lanczosTridiagonalReal A b (q + 1)
  have hJnonneg : ∀ i j, 0 ≤ J i j := hA.lanczosTridiagonalReal_nonneg b (q + 1)
  have hKh : K.IsHermitian := hJh.submatrix _
  have hBh : B.IsHermitian := hJh.sub (isHermitian_real_smul_one θ)
  have hBtr : IsTridiagonal B := by
    intro i j hij
    have hne : i ≠ j := by
      intro heq
      subst j
      omega
    simp [B, hJtr i j hij, Matrix.one_apply, hne]
  have hBoff : ∀ i j, i ≠ j → 0 ≤ B i j := by
    intro i j hij
    simpa only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hij,
      ↓reduceIte, smul_eq_mul, mul_zero, sub_zero] using hJnonneg i j
  have hKnonpos : ∀ x : EuclideanSpace ℝ (Fin k),
      inner ℝ x (toEuclideanCLMReal (B.submatrix (Fin.castLE hkq.le)
        (Fin.castLE hkq.le)) x) ≤ 0 := by
    intro x
    have hsub : B.submatrix (Fin.castLE hkq.le) (Fin.castLE hkq.le) =
        K - θ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      exact submatrix_sub_smul_one (Fin.castLE_injective hkq.le) J θ
    rw [hsub]
    exact inner_toEuclideanCLMReal_nonpos (sub_specNorm_smul_one_nonpos hKh) x
  have hu_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ dgkExpCurve B 0 s i := by
    intro s hs i
    exact dgkExpCurve_sub_smul_one_nonneg hJnonneg θ hs.1 i
  have hv_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      0 ≤ dgkExpCurve (B.submatrix (Fin.castLE hkq.le) (Fin.castLE hkq.le)) 0 s i := by
    intro s hs i
    have hKnonneg : ∀ a l, 0 ≤ K a l := fun a l => hJnonneg _ _
    have hcurve := dgkExpCurve_sub_smul_one_nonneg hKnonneg θ hs.1 i
    have hsub : B.submatrix (Fin.castLE hkq.le) (Fin.castLE hkq.le) =
        K - θ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      exact submatrix_sub_smul_one (Fin.castLE_injective hkq.le) J θ
    rw [hsub]
    exact hcurve
  have hm := lanczos_leadingRitz_shifted_tail_nonneg_monotoneOn hA b hq hkq
  change (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ dgkExpCurve B 0 s cut) ∧
    MonotoneOn (fun s => dgkExpCurve B 0 s cut) (Set.Icc 0 1) at hm
  have hcont : Continuous (fun s => dgkExpCurve B 0 s cut) :=
    dgkExpCurve_continuous_apply hBh 0 cut
  have hsq : (∫ s : ℝ in (0 : ℝ)..1, dgkExpCurve B 0 s cut ^ 2) ≤
      dgkExpCurve B 0 1 cut ^ 2 :=
    m355_integral_sq_le_of_monotoneOn hcont hm.2 hm.1
  have hdiag : -ρ ≤ B cut cut := by
    simpa [B, θ, K] using neg_rho_le_diag_sub_specNorm_submatrix
      (Fin.castLE_injective hkq.le) hJnonneg hρ cut
  have hβ : 0 ≤ B cut (dgkHeadLast hk hkq) :=
    hBoff _ _ (dgkCutoff_ne_dgkHeadLast hk hkq)
  have hhead := m355_shifted_head_norm_sq_le hk hkq hBh hBtr hBoff hρ0
    hKnonpos hu_nonneg hv_nonneg hβ hdiag hm.1 hsq
  have hfull := m355_full_norm_sq_le_of_head hk hkq hρ0 hhead
  have hshift := m355_norm_le_sqrt_of_full_norm_sq_le hk hkq hρ0 hfull
  have hshift' : ‖WithLp.toLp 2 (cfc Real.exp B *ᵥ Pi.single 0 1 -
      Function.extend (Fin.castLE hkq.le)
        (cfc Real.exp (B.submatrix (Fin.castLE hkq.le) (Fin.castLE hkq.le)) *ᵥ
          Pi.single 0 1) 0)‖ ≤
    Real.sqrt (2 + 2 * ρ) * ‖WithLp.toLp 2 (fun i : Fin (q + 1 - k) =>
      dgkExpCurve B 0 1 (dgkTailIndex hkq i))‖ := by
    rw [cfc_sub_extend_eq_dgkExpCurve hkq hBh]
    exact hshift
  exact real_jacobi_m355_of_sub_smul_one hkq hJh θ (Real.sqrt (2 + 2 * ρ)) hshift'

end NLAlib
