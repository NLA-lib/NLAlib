/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.ExpCalculusCore
public import NLAlib.Krylov.Functions.ExponentialOptimality.LanczosConnection

/-!
# Duhamel estimate for the Lanczos exponential residual

The exact Lanczos recurrence and the exponential derivative give a residual
whose norm is the final Ritz-vector entry times the next Lanczos coupling.
Duhamel's formula converts any uniform residual bound into an error bound.

## Main results

* `toEuclideanCLMRealRect`
* `hasDerivAt_toLp_real_smul_mulVec`
-/

@[expose] public section

open Filter MeasureTheory NormedSpace
open scoped Matrix ComplexOrder MatrixOrder Topology

namespace NLAlib

open NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n]

/-- A rectangular matrix acting between Euclidean spaces as a real
continuous linear map. -/
noncomputable def toEuclideanCLMRealRect (Q : Matrix n m 𝕜) :
    EuclideanSpace 𝕜 m →L[ℝ] EuclideanSpace 𝕜 n := by
  classical
  exact (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q)).restrictScalars ℝ

@[simp] theorem toEuclideanCLMRealRect_toLp (Q : Matrix n m 𝕜) (v : m → 𝕜) :
    toEuclideanCLMRealRect Q (WithLp.toLp 2 v) = WithLp.toLp 2 (Q *ᵥ v) := by
  classical
  exact Matrix.toLpLin_toLp 2 2 Q v

/-- Differentiation through a fixed scalar multiple of a fixed matrix,
using Euclidean vector norms throughout. -/
theorem hasDerivAt_toLp_real_smul_mulVec (Q : Matrix n m 𝕜) (c : ℝ)
    (v : ℝ → m → 𝕜) (w : m → 𝕜) {s : ℝ}
    (hv : HasDerivAt (fun r : ℝ => WithLp.toLp 2 (v r)) (WithLp.toLp 2 w) s) :
    HasDerivAt (fun r : ℝ => WithLp.toLp 2 ((c : 𝕜) • (Q *ᵥ v r)))
      (WithLp.toLp 2 ((c : 𝕜) • (Q *ᵥ w))) s := by
  classical
  let L : EuclideanSpace 𝕜 m →L[ℝ] EuclideanSpace 𝕜 n := c • toEuclideanCLMRealRect Q
  have h := (hasDerivAt_const s L).clm_apply hv
  simp only [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  convert h using 1 <;> try rfl
  change WithLp.toLp 2 (c • (Q *ᵥ w)) =
    (0 : EuclideanSpace 𝕜 m →L[ℝ] EuclideanSpace 𝕜 n) (WithLp.toLp 2 (v s)) +
      (c • toEuclideanCLMRealRect Q) (WithLp.toLp 2 w)
  simp [WithLp.toLp_smul]

end NLAlib

namespace NLAlib

open NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Duhamel bound for Lanczos-FA.**  A uniform bound on the explicit
Lanczos residual controls the full exponential error. -/
theorem _root_.Matrix.PosSemidef.norm_toLp_cfc_exp_neg_mulVec_sub_lanczosFA_le_mul
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : n → 𝕜) (k : ℕ) {C t : ℝ}
    (hC : ∀ s ∈ Set.Icc 0 t, ‖WithLp.toLp 2 b‖ * (lanczosState A b (k + 1)).beta *
      ‖(cfc (fun x : ℝ => Real.exp (-s * x)) (lanczosTridiagonal A b (k + 1)) *ᵥ
        Pi.single 0 1) (Fin.last k)‖ ≤ C) (ht : 0 ≤ t) :
    ‖WithLp.toLp 2 (cfc (fun x : ℝ => Real.exp (-t * x)) A *ᵥ b -
      lanczosFA A (fun x : ℝ => Real.exp (-t * x)) b (k + 1))‖ ≤ C * t := by
  let Q : Matrix n (Fin (k + 1)) 𝕜 := lanczosMatrix A b (k + 1)
  let v : ℝ → Fin (k + 1) → 𝕜 := fun r =>
    cfc (fun x : ℝ => Real.exp (-r * x)) (lanczosTridiagonal A b (k + 1)) *ᵥ Pi.single 0 1
  let u : ℝ → n → 𝕜 := fun r => lanczosFA A (fun x : ℝ => Real.exp (-r * x)) b (k + 1)
  let g : ℝ → n → 𝕜 := fun r => A *ᵥ u r -
    (‖WithLp.toLp 2 b‖ : 𝕜) • (Q *ᵥ (lanczosTridiagonal A b (k + 1) *ᵥ v r))
  have hv (s : ℝ) : HasDerivAt (fun r : ℝ => WithLp.toLp 2 (v r))
      (WithLp.toLp 2 (-lanczosTridiagonal A b (k + 1) *ᵥ v s)) s := by
    have hT := hA.isHermitian.isHermitian_lanczosTridiagonal b (k + 1)
    have h := hT.hasDerivAt_toLp_cfc_exp_neg_mulVec (Pi.single 0 1) s
    convert h using 1 <;> try rfl
    simp only [v, Matrix.neg_mulVec, WithLp.toLp_neg, toEuclideanCLMReal_toLp]
  have hu (s : ℝ) : HasDerivAt (fun r : ℝ => WithLp.toLp 2 (u r))
      (WithLp.toLp 2 (g s - A *ᵥ u s)) s := by
    have h := hasDerivAt_toLp_real_smul_mulVec Q ‖WithLp.toLp 2 b‖ v
      (-lanczosTridiagonal A b (k + 1) *ᵥ v s) (hv s)
    convert h using 1 <;> try rfl
    · funext r
      exact congrArg (WithLp.toLp 2) (hA.isHermitian.lanczosFA_eq_lanczosMatrix
        (fun x : ℝ => Real.exp (-r * x)) b k)
    · simp only [g, u, v, Q, Matrix.neg_mulVec, Matrix.mulVec_neg,
        WithLp.toLp_sub, WithLp.toLp_neg, WithLp.toLp_smul,
        ← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_neg]
      abel
  have hU : Continuous (fun r : ℝ => WithLp.toLp 2 (u r)) :=
    continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
  have hV : Continuous (fun r : ℝ => WithLp.toLp 2 (v r)) :=
    continuous_iff_continuousAt.2 fun s => (hv s).continuousAt
  have hg : Continuous (fun r : ℝ => WithLp.toLp 2 (g r)) := by
    let L : EuclideanSpace 𝕜 (Fin (k + 1)) →L[ℝ] EuclideanSpace 𝕜 n :=
      ‖WithLp.toLp 2 b‖ • toEuclideanCLMRealRect Q
    have heq : (fun r : ℝ => WithLp.toLp 2 (g r)) = fun r =>
        toEuclideanCLMReal A (WithLp.toLp 2 (u r)) -
          L (toEuclideanCLMReal (lanczosTridiagonal A b (k + 1)) (WithLp.toLp 2 (v r))) := by
      funext r
      simp [L, g, WithLp.toLp_sub, WithLp.toLp_smul,
        ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rw [heq]
    exact (toEuclideanCLMReal A).continuous.comp hU |>.sub
      (L.continuous.comp ((toEuclideanCLMReal (lanczosTridiagonal A b (k + 1))).continuous.comp hV))
  have hu0 : u 0 = b := hA.isHermitian.lanczosFA_exp_neg_zero b (Nat.succ_pos k)
  apply hA.norm_toLp_cfc_exp_neg_mulVec_sub_le_mul_of_hasDerivAt b u g hu hg hu0 ?_ ht
  intro s hs
  rw [show g s = A *ᵥ lanczosFA A (fun x : ℝ => Real.exp (-s * x)) b (k + 1) -
      (‖WithLp.toLp 2 b‖ : 𝕜) • (lanczosMatrix A b (k + 1) *ᵥ
        (lanczosTridiagonal A b (k + 1) *ᵥ
          (cfc (fun x : ℝ => Real.exp (-s * x)) (lanczosTridiagonal A b (k + 1)) *ᵥ
            Pi.single 0 1))) from rfl,
    hA.isHermitian.norm_toLp_lanczosFA_residual]
  exact hC s hs

end NLAlib
