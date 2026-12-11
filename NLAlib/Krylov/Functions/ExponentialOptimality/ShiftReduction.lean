/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
/-
Affine change of variables for Krylov spaces, matrix functions, and Lanczos-FA.
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.AssemblyCore
public import NLAlib.Krylov.Functions.ExponentialOptimality.CfcOfReal
public import NLAlib.Krylov.Functions.ExponentialOptimality.LanczosRealMatching

/-!
# Affine changes of variables for Lanczos matrix functions

Relate Krylov spaces, polynomial defects, and Lanczos under affine transformations.

## Main results

* `krylovSpace_real_smul_of_ne_zero`
* `krylovSpace_affine_of_ne_zero`
-/

@[expose] public section

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder NNReal

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜}

/-- Scaling the matrix by a nonzero real scalar does not change any Krylov space. -/
theorem krylovSpace_real_smul_of_ne_zero (A : Matrix n n 𝕜) (b : n → 𝕜)
    {c : ℝ} (hc : c ≠ 0) (q : ℕ) :
    krylovSpace (c • A) b q = krylovSpace A b q := by
  apply le_antisymm
  · rw [krylovSpace_eq_span (c • A) b q]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    change (c • A) ^ (j : ℕ) *ᵥ b ∈ krylovSpace A b q
    rw [smul_pow, Matrix.smul_mulVec, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact Submodule.smul_mem _ _ (pow_mulVec_mem_krylovSpace A b j.isLt)
  · rw [krylovSpace_eq_span A b q]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    change A ^ (j : ℕ) *ᵥ b ∈ krylovSpace (c • A) b q
    have h : A ^ (j : ℕ) *ᵥ b =
        (c ^ (j : ℕ))⁻¹ • ((c • A) ^ (j : ℕ) *ᵥ b) := by
      rw [smul_pow, Matrix.smul_mulVec, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero _ hc), one_smul]
    rw [h]
    simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using
      (Submodule.smul_mem (krylovSpace (c • A) b q) (((c ^ (j : ℕ))⁻¹ : ℝ) : 𝕜)
        (pow_mulVec_mem_krylovSpace (c • A) b j.isLt))

/-- Nondegenerate real affine changes of variable preserve every Krylov space. -/
theorem krylovSpace_affine_of_ne_zero (A : Matrix n n 𝕜) (b : n → 𝕜)
    {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₀ : ℝ) (q : ℕ) :
    krylovSpace (c₁ • A + c₀ • (1 : Matrix n n 𝕜)) b q = krylovSpace A b q := by
  rw [krylovSpace_add_smul_one, krylovSpace_real_smul_of_ne_zero A b hc₁]

/-- Functional calculus under a real affine change of matrix variable. -/
theorem _root_.Matrix.IsHermitian.cfc_affine (hA : A.IsHermitian) (c₀ c₁ : ℝ) (f : ℝ → ℝ) :
    cfc f (c₁ • A + c₀ • (1 : Matrix n n 𝕜)) =
      cfc (fun x => f (c₁ * x + c₀)) A := by
  have h₁ : cfc (fun x : ℝ => c₁ * x + c₀) A =
      cfc (fun x : ℝ => c₁ * x) A + algebraMap ℝ (Matrix n n 𝕜) c₀ :=
    cfc_add_const c₀ (fun x : ℝ => c₁ * x) A
      (A.finite_real_spectrum.continuousOn _) hA.isSelfAdjoint
  have hg : cfc (fun x : ℝ => c₁ * x + c₀) A =
      c₁ • A + c₀ • (1 : Matrix n n 𝕜) := by
    rw [h₁, cfc_const_mul_id c₁ A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [← hg]
  exact (cfc_comp' f (fun x : ℝ => c₁ * x + c₀) A
    ((A.finite_real_spectrum.image _).continuousOn _)
    (A.finite_real_spectrum.continuousOn _) hA.isSelfAdjoint).symm

/-- Lanczos-FA is natural under a nondegenerate real affine change of matrix variable. -/
theorem _root_.Matrix.IsHermitian.lanczosFA_affine (hA : A.IsHermitian) {c₁ : ℝ}
    (hc₁ : c₁ ≠ 0) (c₀ : ℝ) (f : ℝ → ℝ) (b : n → 𝕜) (q : ℕ) :
    lanczosFA (c₁ • A + c₀ • (1 : Matrix n n 𝕜)) f b q =
      lanczosFA A (fun x => f (c₁ * x + c₀)) b q := by
  obtain ⟨r, Q, hQ, hK⟩ := exists_hasOrthonormalCols_range_eq_krylovSpace A b q
  have hK' : LinearMap.range Q.mulVecLin =
      krylovSpace (c₁ • A + c₀ • (1 : Matrix n n 𝕜)) b q := by
    rw [krylovSpace_affine_of_ne_zero A b hc₁, hK]
  rw [hQ.lanczosFA_eq hK, hQ.lanczosFA_eq hK']
  let T := Qᴴ * A * Q
  have hT : T.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul Q hA
  have hQT : Qᴴ * (c₁ • A + c₀ • (1 : Matrix n n 𝕜)) * Q =
      c₁ • T + c₀ • (1 : Matrix (Fin r) (Fin r) 𝕜) := by
    dsimp [T]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ.conjTranspose_mul_self]
  rw [hQT]
  simpa only [T] using congrArg
    (fun M : Matrix (Fin r) (Fin r) 𝕜 => Q *ᵥ (M *ᵥ (Qᴴ *ᵥ b)))
    (Matrix.IsHermitian.cfc_affine hT c₀ c₁ f)

end NLAlib

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜}

/-- The polynomial `c₁ X + c₀`. -/
noncomputable def affinePoly (c₀ c₁ : ℝ) : ℝ[X] := C c₁ * X + C c₀

@[simp] theorem eval_affinePoly (c₀ c₁ x : ℝ) :
    (affinePoly c₀ c₁).eval x = c₁ * x + c₀ := by
  simp [affinePoly]

@[simp] theorem aeval_affinePoly (A : Matrix n n 𝕜) (c₀ c₁ : ℝ) :
    aeval A (affinePoly c₀ c₁) = c₁ • A + c₀ • (1 : Matrix n n 𝕜) := by
  simp [affinePoly, Algebra.algebraMap_eq_smul_one]

theorem natDegree_affinePoly_le (c₀ c₁ : ℝ) : (affinePoly c₀ c₁).natDegree ≤ 1 := by
  by_cases hc : c₁ = 0
  · simp [affinePoly, hc]
  · calc
      (affinePoly c₀ c₁).natDegree ≤ max (C c₁ * X).natDegree (C c₀).natDegree :=
        natDegree_add_le _ _
      _ = 1 := by simp [natDegree_C_mul_X _ hc]

/-- Polynomial of the inverse affine map. -/
noncomputable def affineInvPoly (c₀ c₁ : ℝ) : ℝ[X] := affinePoly (-c₀ / c₁) c₁⁻¹

theorem affineInvPoly_comp_affinePoly {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₀ : ℝ) :
    (affineInvPoly c₀ c₁).comp (affinePoly c₀ c₁) = X := by
  simp only [affineInvPoly, affinePoly, add_comp, mul_comp, C_comp, X_comp]
  rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul, inv_mul_cancel₀ hc₁, C_1, one_mul]
  have hd : -c₀ / c₁ = -(c₁⁻¹ * c₀) := by
    field_simp
  rw [hd, add_assoc, ← C_add, add_neg_cancel, C_0, add_zero]

theorem natDegree_comp_affinePoly_le {p : ℝ[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (c₀ c₁ : ℝ) :
    (p.comp (affinePoly c₀ c₁)).natDegree ≤ d := by
  calc
    (p.comp (affinePoly c₀ c₁)).natDegree ≤ p.natDegree * (affinePoly c₀ c₁).natDegree :=
      natDegree_comp_le
    _ ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ (natDegree_affinePoly_le c₀ c₁)
    _ ≤ d := by simpa using hp

/-- Exact transfer of a cfc/polynomial error under an affine change of matrix variable. -/
theorem _root_.Matrix.IsHermitian.cfc_affine_sub_aeval (hA : A.IsHermitian) (c₀ c₁ : ℝ)
    (f : ℝ → ℝ) (b : n → 𝕜) (p : ℝ[X]) :
    cfc f (c₁ • A + c₀ • (1 : Matrix n n 𝕜)) *ᵥ b -
        aeval (c₁ • A + c₀ • (1 : Matrix n n 𝕜)) p *ᵥ b =
      cfc (fun x => f (c₁ * x + c₀)) A *ᵥ b -
        aeval A (p.comp (affinePoly c₀ c₁)) *ᵥ b := by
  rw [hA.cfc_affine, aeval_comp, aeval_affinePoly]

/-- Polynomial defects are invariant under a nondegenerate affine matrix change of variable. -/
theorem polyDefectNat_affine (hA : A.IsHermitian) {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    (c₀ : ℝ) (f : ℝ → ℝ) (b : n → 𝕜) (d : ℕ) :
    polyDefectNat (c₁ • A + c₀ • (1 : Matrix n n 𝕜)) b f d =
      polyDefectNat A b (fun x => f (c₁ * x + c₀)) d := by
  let B := c₁ • A + c₀ • (1 : Matrix n n 𝕜)
  obtain ⟨p, hp, hminB⟩ := exists_natDegree_le_norm_eq_polyDefectNat B b f d
  obtain ⟨q, hq, hminA⟩ := exists_natDegree_le_norm_eq_polyDefectNat A b
    (fun x => f (c₁ * x + c₀)) d
  apply le_antisymm
  · calc
      polyDefectNat B b f d ≤ ‖WithLp.toLp 2 (cfc f B *ᵥ b -
          aeval B (q.comp (affineInvPoly c₀ c₁)) *ᵥ b)‖ :=
        polyDefectNat_le (natDegree_comp_affinePoly_le hq _ _)
      _ = ‖WithLp.toLp 2 (cfc (fun x => f (c₁ * x + c₀)) A *ᵥ b -
          aeval A ((q.comp (affineInvPoly c₀ c₁)).comp (affinePoly c₀ c₁)) *ᵥ b)‖ := by
        rw [hA.cfc_affine_sub_aeval]
      _ = ‖WithLp.toLp 2 (cfc (fun x => f (c₁ * x + c₀)) A *ᵥ b -
          aeval A q *ᵥ b)‖ := by
        rw [comp_assoc, affineInvPoly_comp_affinePoly hc₁, comp_X]
      _ = polyDefectNat A b (fun x => f (c₁ * x + c₀)) d := hminA.symm
  · calc
      polyDefectNat A b (fun x => f (c₁ * x + c₀)) d ≤
          ‖WithLp.toLp 2 (cfc (fun x => f (c₁ * x + c₀)) A *ᵥ b -
            aeval A (p.comp (affinePoly c₀ c₁)) *ᵥ b)‖ :=
        polyDefectNat_le (natDegree_comp_affinePoly_le hp _ _)
      _ = ‖WithLp.toLp 2 (cfc f B *ᵥ b - aeval B p *ᵥ b)‖ := by
        rw [hA.cfc_affine_sub_aeval]
      _ = polyDefectNat B b f d := hminB.symm

end NLAlib

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜}

/-- Scaling a scalar function and matching polynomial scales their cfc error exactly. -/
theorem norm_toLp_cfc_const_mul_sub_aeval_real_smul (A : Matrix n n 𝕜) (b : n → 𝕜)
    (f : ℝ → ℝ) (r : ℝ) (p : ℝ[X]) :
    ‖WithLp.toLp 2 (cfc (fun x => r * f x) A *ᵥ b - aeval A (r • p) *ᵥ b)‖ =
      |r| * ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖ := by
  rw [cfc_const_mul r f A (A.finite_real_spectrum.continuousOn _), map_smul,
    Matrix.smul_mulVec, Matrix.smul_mulVec, ← smul_sub, WithLp.toLp_smul,
    norm_smul, Real.norm_eq_abs]

/-- The zero target function has zero polynomial defect. -/
theorem polyDefectNat_zero (A : Matrix n n 𝕜) (b : n → 𝕜) (d : ℕ) :
    polyDefectNat A b (fun _ => 0) d = 0 := by
  apply le_antisymm
  · calc
      polyDefectNat A b (fun _ => 0) d ≤
          ‖WithLp.toLp 2 (cfc (fun _ : ℝ => 0) A *ᵥ b - aeval A 0 *ᵥ b)‖ :=
        polyDefectNat_le (by simp)
      _ = 0 := by simp
  · exact polyDefectNat_nonneg _ _ _ _

/-- Polynomial defect is absolutely homogeneous in the target scalar function. -/
theorem polyDefectNat_const_mul (A : Matrix n n 𝕜) (b : n → 𝕜)
    (f : ℝ → ℝ) (r : ℝ) (d : ℕ) :
    polyDefectNat A b (fun x => r * f x) d = |r| * polyDefectNat A b f d := by
  by_cases hr : r = 0
  · subst r
    simpa only [zero_mul, abs_zero] using polyDefectNat_zero A b d
  obtain ⟨q, hq, hmin⟩ := exists_natDegree_le_norm_eq_polyDefectNat A b f d
  obtain ⟨p, hp, hminp⟩ := exists_natDegree_le_norm_eq_polyDefectNat A b
    (fun x => r * f x) d
  apply le_antisymm
  · calc
      polyDefectNat A b (fun x => r * f x) d ≤
          ‖WithLp.toLp 2 (cfc (fun x => r * f x) A *ᵥ b - aeval A (r • q) *ᵥ b)‖ :=
        polyDefectNat_le (by rwa [natDegree_smul q hr])
      _ = |r| * ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A q *ᵥ b)‖ :=
        norm_toLp_cfc_const_mul_sub_aeval_real_smul A b f r q
      _ = |r| * polyDefectNat A b f d := by rw [← hmin]
  · have hdeg : (r⁻¹ • p).natDegree ≤ d := (natDegree_smul_le _ _).trans hp
    have herr := norm_toLp_cfc_const_mul_sub_aeval_real_smul A b f r (r⁻¹ • p)
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul] at herr
    calc
      |r| * polyDefectNat A b f d ≤
          |r| * ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A (r⁻¹ • p) *ᵥ b)‖ :=
        mul_le_mul_of_nonneg_left (polyDefectNat_le hdeg) (abs_nonneg r)
      _ = ‖WithLp.toLp 2 (cfc (fun x => r * f x) A *ᵥ b - aeval A p *ᵥ b)‖ := herr.symm
      _ = polyDefectNat A b (fun x => r * f x) d := hminp.symm

end NLAlib

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜}

/-- Lanczos-FA is linear under multiplication of the scalar function by a real constant. -/
theorem lanczosFA_const_mul (A : Matrix n n 𝕜) (f : ℝ → ℝ) (r : ℝ)
    (b : n → 𝕜) (q : ℕ) :
    lanczosFA A (fun x => r * f x) b q = r • lanczosFA A f b q := by
  let P : Matrix n n 𝕜 := rangeProjector (krylovMatrix A b q)
  let M : Matrix n n 𝕜 := P * A * P
  change (P * cfc (fun x => r * f x) M * P) *ᵥ b = r • (P * cfc f M * P) *ᵥ b
  rw [cfc_const_mul r f M (M.finite_real_spectrum.continuousOn _),
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec]

/-- Exact exponential-error scaling for `M = cI - tA`, with `t ≠ 0`. -/
theorem _root_.Matrix.IsHermitian.norm_exp_sub_lanczosFA_shift
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {t : ℝ} (ht : t ≠ 0)
    (c : ℝ) (b : n → 𝕜) (k : ℕ) :
    ‖WithLp.toLp 2 (cfc Real.exp ((-t) • A + c • (1 : Matrix n n 𝕜)) *ᵥ b -
        lanczosFA ((-t) • A + c • (1 : Matrix n n 𝕜)) Real.exp b k)‖ =
      Real.exp c * ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ := by
  have hfun : (fun x : ℝ => Real.exp ((-t) * x + c)) =
      (fun x => Real.exp c * Real.exp (-t * x)) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hA.cfc_affine, hA.lanczosFA_affine (neg_ne_zero.mpr ht), hfun,
    cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _), lanczosFA_const_mul,
    Matrix.smul_mulVec, ← smul_sub, WithLp.toLp_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos c)]

/-- Exact exponential-defect scaling for `M = cI - tA`, with `t ≠ 0`.
The positive exponential on `M` is deliberately written as `polyDefectNat M b Real.exp d`;
`expDefect M b 1 d` would instead concern the negative exponential. -/
theorem polyDefectNat_exp_shift {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {t : ℝ} (ht : t ≠ 0) (c : ℝ) (b : n → 𝕜) (d : ℕ) :
    polyDefectNat ((-t) • A + c • (1 : Matrix n n 𝕜)) b Real.exp d =
      Real.exp c * expDefect A b t d := by
  have hfun : (fun x : ℝ => Real.exp ((-t) * x + c)) =
      (fun x => Real.exp c * Real.exp (-t * x)) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [polyDefectNat_affine hA (neg_ne_zero.mpr ht), hfun, polyDefectNat_const_mul,
    abs_of_pos (Real.exp_pos c), expDefect_eq_polyDefectNat]

end NLAlib

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜}

/-- A coefficient bound for the positive-exponential shifted problem is equivalent to the
same bound for the original negative-exponential problem. -/
theorem _root_.Matrix.IsHermitian.shifted_exp_bound_iff
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {t : ℝ} (ht : t ≠ 0)
    (c C : ℝ) (b : n → 𝕜) (k d : ℕ) :
    ‖WithLp.toLp 2 (cfc Real.exp ((-t) • A + c • (1 : Matrix n n 𝕜)) *ᵥ b -
        lanczosFA ((-t) • A + c • (1 : Matrix n n 𝕜)) Real.exp b k)‖ ≤
        C * polyDefectNat ((-t) • A + c • (1 : Matrix n n 𝕜)) b Real.exp d ↔
      ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤ C * expDefect A b t d := by
  rw [hA.norm_exp_sub_lanczosFA_shift ht, polyDefectNat_exp_shift hA ht]
  constructor <;> intro h
  · apply le_of_mul_le_mul_left (a := Real.exp c) _ (Real.exp_pos c)
    calc
      Real.exp c * _ ≤ C * (Real.exp c * expDefect A b t d) := h
      _ = Real.exp c * (C * expDefect A b t d) := by ring
  · calc
      Real.exp c * _ ≤ Real.exp c * (C * expDefect A b t d) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos c).le
      _ = C * (Real.exp c * expDefect A b t d) := by ring

end NLAlib

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜}

/-- Nondegenerate affine changes preserve the Krylov grade. -/
theorem krylovGrade_affine_of_ne_zero (A : Matrix n n 𝕜) (b : n → 𝕜)
    {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₀ : ℝ) :
    krylovGrade (c₁ • A + c₀ • (1 : Matrix n n 𝕜)) b = krylovGrade A b := by
  have hspace := congrArg
    (fun K : Submodule 𝕜 (n → 𝕜) => Module.finrank 𝕜 K)
    (krylovSpace_affine_of_ne_zero A b hc₁ c₀ (Fintype.card n))
  rw [finrank_krylovSpace, finrank_krylovSpace] at hspace
  simpa [min_eq_right (krylovGrade_le_card _ _)] using hspace

/-- Quadratic forms commute with entrywise real coercion. -/
theorem quadForm_map_ofReal (A : Matrix n n ℝ) (x : n → ℝ) :
    ((quadForm A x : ℝ) : 𝕜) =
      quadForm (A.map (fun r => (r : 𝕜))) (fun i => (x i : 𝕜)) := by
  rw [quadForm, quadForm, ← map_mulVec_ofReal, dotProduct, dotProduct,
    RCLike.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [RCLike.ofReal_mul]
  congr 1
  simp

/-- PSD descends from an entrywise real coercion when the source is Hermitian. -/
theorem posSemidef_ofReal_map {A : Matrix n n ℝ} (hAh : A.IsHermitian)
    (hA : (A.map (fun r => (r : 𝕜))).PosSemidef) : A.PosSemidef := by
  refine posSemidef_iff_quadForm_nonneg.mpr ⟨hAh, fun x => ?_⟩
  have h := hA.quadForm_nonneg (fun i => (x i : 𝕜))
  rw [← quadForm_map_ofReal (𝕜 := 𝕜)] at h
  exact RCLike.ofReal_nonneg.mp h

/-- The real Lanczos tridiagonal is symmetric. -/
theorem isHermitian_lanczosTridiagonalReal {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) (q : ℕ) :
    (lanczosTridiagonalReal A b q).IsHermitian := by
  have hk := hA.isHermitian_lanczosTridiagonal b q
  rw [← lanczosTridiagonalReal_map (𝕜 := 𝕜)] at hk
  ext i j
  apply RCLike.ofReal_injective (K := 𝕜)
  have hij := congrFun (congrFun hk i) j
  simpa only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
    RCLike.conj_ofReal, star_trivial] using hij

/-- The real Lanczos compression of a positive semidefinite matrix is positive semidefinite. -/
theorem _root_.Matrix.PosSemidef.posSemidef_lanczosTridiagonalReal
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : n → 𝕜) (q : ℕ) :
    (lanczosTridiagonalReal A b q).PosSemidef := by
  apply posSemidef_ofReal_map (𝕜 := 𝕜) (isHermitian_lanczosTridiagonalReal hA.1 b q)
  rw [lanczosTridiagonalReal_map]
  exact hA.posSemidef_lanczosTridiagonal b q

/-- Every entry of the real Lanczos compression of a PSD matrix is nonnegative. -/
theorem _root_.Matrix.PosSemidef.lanczosTridiagonalReal_nonneg
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : n → 𝕜) (q : ℕ) (i j : Fin q) :
    0 ≤ lanczosTridiagonalReal A b q i j := by
  simp only [lanczosTridiagonalReal, Matrix.of_apply]
  split_ifs with hij hsub hsup
  · subst j
    have hdiag : 0 ≤ lanczosTridiagonal A b q i i :=
      (hA.posSemidef_lanczosTridiagonal b q).diag_nonneg
    rw [← lanczosTridiagonalReal_map (𝕜 := 𝕜)] at hdiag
    simpa only [lanczosTridiagonalReal, Matrix.map_apply, Matrix.of_apply, if_pos,
      RCLike.ofReal_nonneg] using hdiag
  · exact lanczosState_beta_nonneg A b i
  · exact lanczosState_beta_nonneg A b j
  · exact le_rfl

/-- The `c = t ‖A‖` shift is positive semidefinite for nonnegative `t`. -/
theorem _root_.Matrix.PosSemidef.posSemidef_shift_specNorm
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ((-t) • A + (t * specNorm A) • (1 : Matrix n n 𝕜)).PosSemidef := by
  have hdiff : (specNorm A • (1 : Matrix n n 𝕜) - A).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hA.isHermitian.le_specNorm_smul_one)
  have hscaled := hdiff.smul ht
  convert hscaled using 1 <;> module

/-- The same shift is bounded above by `t ‖A‖ I`. -/
theorem _root_.Matrix.PosSemidef.shift_specNorm_le
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ((-t) • A + (t * specNorm A) • (1 : Matrix n n 𝕜)) ≤
      (t * specNorm A) • (1 : Matrix n n 𝕜) := by
  have hsub : specNorm A • (1 : Matrix n n 𝕜) - A ≤
      specNorm A • (1 : Matrix n n 𝕜) := sub_le_self _ hA.nonneg
  have h := NLAlib.smul_le_smul_of_nonneg hsub ht
  convert h using 1 <;> module

/-- Spectral-norm bound for the normalized shifted matrix. -/
theorem _root_.Matrix.PosSemidef.specNorm_shift_specNorm_le
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    specNorm ((-t) • A + (t * specNorm A) • (1 : Matrix n n 𝕜)) ≤
      t * specNorm A := by
  exact (hA.posSemidef_shift_specNorm ht).specNorm_le_iff
    (mul_nonneg ht (specNorm_nonneg A)) |>.mpr (hA.shift_specNorm_le ht)

end NLAlib

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜}

/-- A shorter Lanczos frame is the full frame applied to zero-extended coordinates. -/
theorem _root_.Matrix.IsHermitian.lanczosMatrix_mulVec_extend
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (b : n → 𝕜)
    {k q : ℕ} (hkq : k ≤ q) (v : Fin k → 𝕜) :
    lanczosMatrix A b k *ᵥ v = lanczosMatrix A b q *ᵥ
      Function.extend (Fin.castLE hkq) v 0 := by
  rw [← hA.lanczosMatrix_submatrix_castLE b hkq]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  refine Fintype.sum_of_injective (Fin.castLE hkq) (Fin.castLE_injective hkq) _ _
    (fun l hl => ?_) (fun j => ?_)
  · rw [Function.extend_apply' _ _ _ hl, Pi.zero_apply, mul_zero]
  · rw [(Fin.castLE_injective hkq).extend_apply]

/-- Full-grade reduction of the Lanczos exponential error to a residual in the full
tridiagonal coordinates. -/
theorem _root_.Matrix.IsHermitian.norm_cfc_sub_lanczosFA_eq_of_grade_eq
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) (b : n → 𝕜)
    {q : ℕ} (hq : q + 1 = krylovGrade A b) {k : ℕ} (hkq : k + 1 ≤ q + 1) :
    ‖WithLp.toLp 2 (cfc f A *ᵥ b - lanczosFA A f b (k + 1))‖ =
      ‖WithLp.toLp 2 b‖ * ‖WithLp.toLp 2
        (cfc f (lanczosTridiagonal A b (q + 1)) *ᵥ Pi.single 0 1 -
          Function.extend (Fin.castLE hkq)
            (cfc f (lanczosTridiagonal A b (k + 1)) *ᵥ Pi.single 0 1) 0)‖ := by
  have hQ := hA.hasOrthonormalCols_lanczosMatrix b (show q + 1 ≤ krylovGrade A b by omega)
  rw [hA.cfc_mulVec_eq_lanczosMatrix_of_grade_eq f b hq,
    hA.lanczosFA_eq_lanczosMatrix, hA.lanczosMatrix_mulVec_extend b hkq,
    ← smul_sub, ← Matrix.mulVec_sub, WithLp.toLp_smul, norm_smul,
    hQ.norm_toLp_mulVec, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]

/-- The full-grade positive-function polynomial defect is the initial norm times the
tridiagonal defect. -/
theorem _root_.Matrix.IsHermitian.polyDefectNat_lanczosTridiagonal_of_grade_eq
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) (b : n → 𝕜)
    {q : ℕ} (hq : q + 1 = krylovGrade A b) (d : ℕ) :
    polyDefectNat A b f d = ‖WithLp.toLp 2 b‖ *
      polyDefectNat (lanczosTridiagonal A b (q + 1)) (Pi.single 0 1) f d := by
  have hb := hA.eq_lanczosMatrix_mulVec_single b (show q + 1 ≤ krylovGrade A b by omega)
  have hQ := hA.hasOrthonormalCols_lanczosMatrix b (show q + 1 ≤ krylovGrade A b by omega)
  have hAQ := hA.mul_lanczosMatrix_of_grade_eq b hq
  conv_lhs => rw [hb]
  simpa only [abs_of_nonneg (norm_nonneg (WithLp.toLp 2 b))] using
    (polyDefectNat_invariant_frame_ofReal_smul hQ hA
      (hA.isHermitian_lanczosTridiagonal b (q + 1)) hAQ f
      ‖WithLp.toLp 2 b‖ (Pi.single 0 1) d)

end NLAlib

namespace NLAlib

open NLAlib

/-- Zero-extension commutes with entrywise real coercion. -/
theorem extend_map_ofReal {𝕜 : Type*} [RCLike 𝕜] {k q : ℕ}
    (hkq : k ≤ q) (v : Fin k → ℝ) :
    (fun i => ((Function.extend (Fin.castLE hkq) v 0 i : ℝ) : 𝕜)) =
      Function.extend (Fin.castLE hkq) (fun j => (v j : 𝕜)) 0 := by
  funext i
  by_cases hi : i ∈ Set.range (Fin.castLE hkq)
  · obtain ⟨j, rfl⟩ := hi
    rw [(Fin.castLE_injective hkq).extend_apply,
      (Fin.castLE_injective hkq).extend_apply]
  · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
    simp

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Full-grade Lanczos error transferred all the way to the real tridiagonal model. -/
theorem _root_.Matrix.IsHermitian.norm_cfc_exp_sub_lanczosFA_eq_real_of_grade_eq
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (b : n → 𝕜)
    {q : ℕ} (hq : q + 1 = krylovGrade A b) {k : ℕ} (hkq : k + 1 ≤ q + 1) :
    ‖WithLp.toLp 2 (cfc Real.exp A *ᵥ b - lanczosFA A Real.exp b (k + 1))‖ =
      ‖WithLp.toLp 2 b‖ * ‖WithLp.toLp 2
        (cfc Real.exp (lanczosTridiagonalReal A b (q + 1)) *ᵥ Pi.single 0 1 -
          Function.extend (Fin.castLE hkq)
            (cfc Real.exp (lanczosTridiagonalReal A b (k + 1)) *ᵥ Pi.single 0 1) 0)‖ := by
  rw [hA.norm_cfc_sub_lanczosFA_eq_of_grade_eq Real.exp b hq hkq]
  congr 1
  let u : Fin (q + 1) → ℝ :=
    cfc Real.exp (lanczosTridiagonalReal A b (q + 1)) *ᵥ Pi.single 0 1
  let v : Fin (k + 1) → ℝ :=
    cfc Real.exp (lanczosTridiagonalReal A b (k + 1)) *ᵥ Pi.single 0 1
  let z : Fin (q + 1) → ℝ := u - Function.extend (Fin.castLE hkq) v 0
  have hu := (isHermitian_lanczosTridiagonalReal hA b (q + 1)).map_cfc_mulVec_single_ofReal
    (𝕜 := 𝕜) Real.exp
  have hv := (isHermitian_lanczosTridiagonalReal hA b (k + 1)).map_cfc_mulVec_single_ofReal
    (𝕜 := 𝕜) Real.exp
  change (fun i => (u i : 𝕜)) = _ at hu
  change (fun i => (v i : 𝕜)) = _ at hv
  have he := extend_map_ofReal (𝕜 := 𝕜) hkq v
  have hz : (fun i => (z i : 𝕜)) =
      cfc Real.exp (lanczosTridiagonal A b (q + 1)) *ᵥ Pi.single 0 1 -
        Function.extend (Fin.castLE hkq)
          (cfc Real.exp (lanczosTridiagonal A b (k + 1)) *ᵥ Pi.single 0 1) 0 := by
    calc
      (fun i => (z i : 𝕜)) = (fun i => (u i : 𝕜)) -
          (fun i => ((Function.extend (Fin.castLE hkq) v 0 i : ℝ) : 𝕜)) := by
        funext i
        simp [z]
      _ = cfc Real.exp ((lanczosTridiagonalReal A b (q + 1)).map
            (fun r => (r : 𝕜))) *ᵥ
            Pi.single 0 1 - Function.extend (Fin.castLE hkq) (fun j => (v j : 𝕜)) 0 := by
        exact congrArg₂ (· - ·) hu he
      _ = _ := by rw [lanczosTridiagonalReal_map, hv, lanczosTridiagonalReal_map]
  calc
    _ = ‖WithLp.toLp 2 (fun i => (z i : 𝕜))‖ := by rw [hz]
    _ = _ := norm_toLp_map_ofReal z

/-- Full-grade polynomial defect transferred to the real tridiagonal model. -/
theorem _root_.Matrix.IsHermitian.polyDefectNat_lanczosTridiagonalReal_of_grade_eq
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) (b : n → 𝕜)
    {q : ℕ} (hq : q + 1 = krylovGrade A b) (d : ℕ) :
    polyDefectNat A b f d = ‖WithLp.toLp 2 b‖ *
      polyDefectNat (lanczosTridiagonalReal A b (q + 1)) (Pi.single 0 1) f d := by
  rw [hA.polyDefectNat_lanczosTridiagonal_of_grade_eq f b hq,
    ← lanczosTridiagonalReal_map (𝕜 := 𝕜),
    ← polyDefectNat_map_ofReal (isHermitian_lanczosTridiagonalReal hA b (q + 1))]

end NLAlib

namespace NLAlib

open NLAlib

/-- A shorter real Lanczos tridiagonal is the leading square block of a longer one. -/
theorem lanczosTridiagonalReal_submatrix_castLE {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] (A : Matrix n n 𝕜) (b : n → 𝕜) {k q : ℕ} (hkq : k ≤ q) :
    (lanczosTridiagonalReal A b q).submatrix (Fin.castLE hkq) (Fin.castLE hkq) =
      lanczosTridiagonalReal A b k := by
  ext i j
  simp only [lanczosTridiagonalReal, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.val_castLE, Fin.castLE_inj]

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The real Lanczos compression has no larger spectral norm than the original matrix. -/
theorem _root_.Matrix.PosSemidef.specNorm_lanczosTridiagonalReal_le
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : n → 𝕜) {q : ℕ}
    (hq : q ≤ krylovGrade A b) :
    specNorm (lanczosTridiagonalReal A b q) ≤ specNorm A := by
  let T := lanczosTridiagonalReal A b q
  have hT : T.IsHermitian := isHermitian_lanczosTridiagonalReal hA.1 b q
  have hcast : (T.map (fun r => (r : 𝕜))).IsHermitian := by
    dsimp [T]
    rw [lanczosTridiagonalReal_map]
    exact hA.1.isHermitian_lanczosTridiagonal b q
  have hspec : specNorm (T.map (fun r => (r : 𝕜))) ≤ specNorm A := by
    dsimp [T]
    rw [lanczosTridiagonalReal_map]
    exact hA.1.specNorm_lanczosTridiagonal_le b hq
  have hle : T.map (fun r => (r : 𝕜)) ≤ specNorm A • (1 : Matrix (Fin q) (Fin q) 𝕜) :=
    hcast.le_smul_one_of_specNorm_le hspec
  have hdiff : (specNorm A • (1 : Matrix (Fin q) (Fin q) ℝ) - T).PosSemidef := by
    apply posSemidef_ofReal_map (𝕜 := 𝕜) ((isHermitian_real_smul_one _).sub hT)
    convert Matrix.le_iff.mp hle using 1
    ext i j
    simp [RCLike.algebraMap_eq_ofReal]
    simpa [Matrix.one_apply, smul_eq_mul] using
      (RCLike.real_smul_eq_coe_smul (K := 𝕜) (specNorm A)
        ((1 : Matrix (Fin q) (Fin q) 𝕜) i j)).symm
  exact (hA.posSemidef_lanczosTridiagonalReal b q).specNorm_le_iff
    (specNorm_nonneg A) |>.mpr hdiff

/-- Lift any estimate for the real full-grade Jacobi residual to the original Hermitian
positive-exponential Lanczos error and polynomial defect. -/
theorem _root_.Matrix.IsHermitian.shift_bound_of_real_jacobi_bound
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (b : n → 𝕜) {q : ℕ}
    (hq : q + 1 = krylovGrade A b) {k : ℕ} (hkq : k + 1 ≤ q + 1)
    {C : ℝ}
    (hreal : ‖WithLp.toLp 2
        (cfc Real.exp (lanczosTridiagonalReal A b (q + 1)) *ᵥ Pi.single 0 1 -
          Function.extend (Fin.castLE hkq)
            (cfc Real.exp (lanczosTridiagonalReal A b (k + 1)) *ᵥ Pi.single 0 1) 0)‖ ≤
      C * polyDefectNat (lanczosTridiagonalReal A b (q + 1)) (Pi.single 0 1)
        Real.exp (k + 1 - 3)) :
    ‖WithLp.toLp 2 (cfc Real.exp A *ᵥ b - lanczosFA A Real.exp b (k + 1))‖ ≤
      C * polyDefectNat A b Real.exp (k + 1 - 3) := by
  rw [hA.norm_cfc_exp_sub_lanczosFA_eq_real_of_grade_eq b hq hkq,
    hA.polyDefectNat_lanczosTridiagonalReal_of_grade_eq Real.exp b hq]
  calc
    _ ≤ ‖WithLp.toLp 2 b‖ * (C * polyDefectNat
        (lanczosTridiagonalReal A b (q + 1)) (Pi.single 0 1) Real.exp (k + 1 - 3)) :=
      mul_le_mul_of_nonneg_left hreal (norm_nonneg _)
    _ = C * (‖WithLp.toLp 2 b‖ * polyDefectNat
        (lanczosTridiagonalReal A b (q + 1)) (Pi.single 0 1) Real.exp (k + 1 - 3)) := by
      ring

end NLAlib
