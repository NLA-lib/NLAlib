/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.CfcBridge
public import NLAlib.Krylov.Functions.ExponentialOptimality.PolyDefect

/-!
# Coercion of real matrix functional calculus to `RCLike` scalars

Real Lanczos tridiagonals and real matching polynomials can be used over any `RCLike`
scalar field. Entrywise coercion from `ℝ` to `𝕜` is a continuous real star-algebra
homomorphism on square matrices, so it commutes with `cfc`. This file also proves the
corresponding `aeval`, matrix-vector, and standard-coordinate identities used to pass
between the real matching system and its scalar Lanczos image.

## Main results

* `ofRealMatrixStarAlgHom`
* `continuous_ofRealMatrixStarAlgHom`
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Polynomial

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise real coercion as a star algebra homomorphism on square matrices. -/
noncomputable def ofRealMatrixStarAlgHom : Matrix n n ℝ →⋆ₐ[ℝ] Matrix n n 𝕜 :=
  { (RCLike.ofRealStarAlgHom 𝕜).toAlgHom.mapMatrix with
    map_star' := by
      intro A
      ext i j
      simp [Matrix.star_eq_conjTranspose] }

@[simp] theorem ofRealMatrixStarAlgHom_apply (A : Matrix n n ℝ) :
    ofRealMatrixStarAlgHom (n := n) A = A.map (fun x => (x : 𝕜)) := rfl

/-- Entrywise coercion is continuous. -/
theorem continuous_ofRealMatrixStarAlgHom :
    Continuous (ofRealMatrixStarAlgHom (n := n) (𝕜 := 𝕜)) := by
  exact continuous_id.matrix_map RCLike.continuous_ofReal

/-- The real continuous functional calculus commutes with entrywise coercion to `𝕜`. -/
theorem _root_.Matrix.IsHermitian.map_cfc_ofReal {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).map (fun x => (x : 𝕜)) = cfc f (A.map (fun x => (x : 𝕜))) := by
  rw [← ofRealMatrixStarAlgHom_apply, ← ofRealMatrixStarAlgHom_apply]
  exact (ofRealMatrixStarAlgHom (𝕜 := 𝕜)).map_cfc f A
    (A.finite_real_spectrum.continuousOn f) continuous_ofRealMatrixStarAlgHom
    hA.isSelfAdjoint (hA.map _ (by intro x; simp))


/-- Entrywise coercion commutes with evaluation of real polynomials. -/
theorem map_aeval_ofReal (A : Matrix n n ℝ) (p : ℝ[X]) :
    (aeval A p).map (fun x => (x : 𝕜)) = aeval (A.map (fun x => (x : 𝕜))) p := by
  have hcomm : (algebraMap 𝕜 (Matrix n n 𝕜)).comp (algebraMap ℝ 𝕜) =
      (RingHom.mapMatrix (algebraMap ℝ 𝕜)).comp (algebraMap ℝ (Matrix n n ℝ)) := by
    ext x i j
    by_cases hij : i = j
    · subst j
      simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, hij]
  have h := Polynomial.map_aeval_eq_aeval_map hcomm p A
  exact h.trans (Polynomial.aeval_map_algebraMap 𝕜 _ p)

omit [Fintype n] [DecidableEq n] in
/-- Entrywise coercion commutes with matrix-vector multiplication. -/
theorem map_mulVec_ofReal {m : Type*} [Fintype m] (A : Matrix n m ℝ) (x : m → ℝ) :
    (fun i => ((A *ᵥ x) i : 𝕜)) =
      A.map (fun y => (y : 𝕜)) *ᵥ (fun i => (x i : 𝕜)) := by
  funext i
  exact RingHom.map_mulVec (algebraMap ℝ 𝕜) A x i

/-- The standard coordinate vector is preserved by entrywise real coercion. -/
theorem map_single_zero_one_ofReal {N : ℕ} [NeZero N] :
    (fun i : Fin N => (((Pi.single (0 : Fin N) (1 : ℝ) : Fin N → ℝ) i : ℝ) : 𝕜)) =
    Pi.single (0 : Fin N) (1 : 𝕜) := by
  funext i
  by_cases hi : i = 0 <;> simp [hi]

/-- Entrywise coercion preserves CFC applied to standard initial coordinates. -/
theorem _root_.Matrix.IsHermitian.map_cfc_mulVec_single_ofReal {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (fun i => ((cfc f A *ᵥ (Pi.single (0 : Fin N) (1 : ℝ))) i : 𝕜)) =
      cfc f (A.map (fun x => (x : 𝕜))) *ᵥ (Pi.single 0 1) := by
  rw [map_mulVec_ofReal, hA.map_cfc_ofReal]
  congr 1
  exact map_single_zero_one_ofReal

/-- Real polynomial Krylov vectors coerce to their `𝕜` images. -/
theorem map_aeval_mulVec_single_zero_one_ofReal {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℝ) (p : ℝ[X]) :
    (fun i => ((aeval A p *ᵥ (Pi.single (0 : Fin N) (1 : ℝ))) i : 𝕜)) =
      aeval (A.map (fun x => (x : 𝕜))) p *ᵥ (Pi.single 0 1) := by
  rw [map_mulVec_ofReal, map_aeval_ofReal]
  congr 1
  exact map_single_zero_one_ofReal

/-- Entrywise real coercion preserves Euclidean vector norms. -/
theorem norm_toLp_map_ofReal {N : ℕ} (x : Fin N → ℝ) :
    ‖WithLp.toLp 2 (fun i => (x i : 𝕜))‖ = ‖WithLp.toLp 2 x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [RCLike.norm_ofReal, Real.norm_eq_abs, sq_abs]


end NLAlib

namespace NLAlib

open NLAlib

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Real polynomial approximation defects are preserved by entrywise coercion to `𝕜`. -/
theorem polyDefectNat_map_ofReal {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) (d : ℕ) :
    polyDefectNat A (Pi.single 0 1) f d =
      polyDefectNat (A.map (fun x => (x : 𝕜))) (Pi.single 0 1) f d := by
  unfold polyDefectNat
  apply iInf_congr
  intro p
  let e0r : Fin N → ℝ := Pi.single 0 1
  let e0k : Fin N → 𝕜 := Pi.single 0 1
  let z : Fin N → ℝ := cfc f A *ᵥ e0r - aeval A (p : ℝ[X]) *ᵥ e0r
  have hdiff : (fun i => (z i : 𝕜)) =
      cfc f (A.map (fun x => (x : 𝕜))) *ᵥ e0k -
        aeval (A.map (fun x => (x : 𝕜))) (p : ℝ[X]) *ᵥ e0k := by
    funext i
    simp only [z, Pi.sub_apply, RCLike.ofReal_sub]
    dsimp only [e0r, e0k]
    rw [congrFun (hA.map_cfc_mulVec_single_ofReal f) i,
      congrFun (map_aeval_mulVec_single_zero_one_ofReal A (p : ℝ[X])) i]
  have hnorm := norm_toLp_map_ofReal (𝕜 := 𝕜) z
  rw [hdiff] at hnorm
  exact hnorm.symm

end NLAlib
