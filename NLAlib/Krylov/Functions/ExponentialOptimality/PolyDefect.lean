/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.LanczosFA
public import NLAlib.Krylov.Functions.ExponentialOptimality.CfcBridge

/-!
# Polynomial approximation defects in a matrix Krylov space

This file defines the real-polynomial approximation defect used in the DGK exponential
optimality estimate and proves its elementary order and invariance properties.

## Main results

* `polyDefect`
* `polyDefect_le`
-/

@[expose] public section

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder

namespace NLAlib

open NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n r : Type*} [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r]

/-- The best error in approximating `f(A)b` by `p(A)b`, over real polynomials of degree at
most `d`.  The `sInf` is taken over a nonempty set bounded below by zero. -/
noncomputable def polyDefect (A : Matrix n n 𝕜) (b : n → 𝕜) (f : ℝ → ℝ) (d : ℕ) : ℝ :=
  sInf {ε : ℝ | ∃ p : ℝ[X], p.degree ≤ (d : WithBot ℕ) ∧
    ε = ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖}

private lemma polyDefect_nonempty (A : Matrix n n 𝕜) (b : n → 𝕜) (f : ℝ → ℝ) (d : ℕ) :
    {ε : ℝ | ∃ p : ℝ[X], p.degree ≤ (d : WithBot ℕ) ∧
      ε = ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖}.Nonempty := by
  refine ⟨‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A 0 *ᵥ b)‖, 0, by simp, rfl⟩

private lemma polyDefect_bddBelow (A : Matrix n n 𝕜) (b : n → 𝕜) (f : ℝ → ℝ) (d : ℕ) :
    BddBelow {ε : ℝ | ∃ p : ℝ[X], p.degree ≤ (d : WithBot ℕ) ∧
      ε = ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖} := by
  refine ⟨0, ?_⟩
  rintro ε ⟨p, hp, rfl⟩
  exact norm_nonneg _

@[simp] theorem polyDefect_nonneg (A : Matrix n n 𝕜) (b : n → 𝕜) (f : ℝ → ℝ) (d : ℕ) :
    0 ≤ polyDefect A b f d := by
  apply Real.sInf_nonneg
  rintro ε ⟨p, hp, rfl⟩
  exact norm_nonneg _

/-- Every admissible polynomial gives an upper bound for the polynomial defect. -/
theorem polyDefect_le {A : Matrix n n 𝕜} {b : n → 𝕜} {f : ℝ → ℝ} {d : ℕ}
    {p : ℝ[X]} (hp : p.degree ≤ (d : WithBot ℕ)) :
    polyDefect A b f d ≤ ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖ :=
  csInf_le (polyDefect_bddBelow A b f d) ⟨p, hp, rfl⟩

/-- A lower bound for every admissible polynomial error is a lower bound for the defect. -/
theorem le_polyDefect {A : Matrix n n 𝕜} {b : n → 𝕜} {f : ℝ → ℝ} {d : ℕ} {c : ℝ}
    (h : ∀ p : ℝ[X], p.degree ≤ (d : WithBot ℕ) →
      c ≤ ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖) :
    c ≤ polyDefect A b f d := by
  apply le_csInf (polyDefect_nonempty A b f d)
  rintro ε ⟨p, hp, rfl⟩
  exact h p hp

/-- The polynomial defect is antitone in the degree bound. -/
theorem antitone_polyDefect (A : Matrix n n 𝕜) (b : n → 𝕜) (f : ℝ → ℝ) :
    Antitone (polyDefect A b f) := by
  intro d e hde
  apply le_polyDefect
  intro p hp
  exact polyDefect_le (hp.trans (by exact_mod_cast hde))

/-- The zero polynomial bounds the defect by the norm of the target vector. -/
theorem polyDefect_le_norm (A : Matrix n n 𝕜) (b : n → 𝕜) (f : ℝ → ℝ) (d : ℕ) :
    polyDefect A b f d ≤ ‖WithLp.toLp 2 (cfc f A *ᵥ b)‖ := by
  simpa using (polyDefect_le (A := A) (b := b) (f := f) (d := d) (p := 0) (by simp))

/-- Pointwise equality of all admissible errors gives equality of polynomial defects. -/
theorem polyDefect_eq_of_forall_norm_eq {A : Matrix n n 𝕜} {B : Matrix r r 𝕜}
    {b : n → 𝕜} {z : r → 𝕜} {f g : ℝ → ℝ} {d : ℕ}
    (h : ∀ p : ℝ[X], p.degree ≤ (d : WithBot ℕ) →
      ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖ =
        ‖WithLp.toLp 2 (cfc g B *ᵥ z - aeval B p *ᵥ z)‖) :
    polyDefect A b f d = polyDefect B z g d := by
  unfold polyDefect
  congr 1
  ext ε
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, h p hp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, (h p hp).symm⟩

/-- If every admissible residual has the same entry `x` at `i`, then `‖x‖` is a lower bound
for the defect.  This is the form of the entry comparisons in the DGK matching-family argument. -/
theorem norm_le_polyDefect_of_forall_apply_eq {A : Matrix n n 𝕜} {b : n → 𝕜}
    {f : ℝ → ℝ} {d : ℕ} (i : n) (x : 𝕜)
    (h : ∀ p : ℝ[X], p.degree ≤ (d : WithBot ℕ) →
      (cfc f A *ᵥ b - aeval A p *ᵥ b) i = x) :
    ‖x‖ ≤ polyDefect A b f d := by
  apply le_polyDefect
  intro p hp
  rw [← h p hp]
  simpa using PiLp.norm_apply_le (WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)) i

/-- The polynomial defect with the degree bound expressed by `natDegree`, indexed by the
subtype of admissible polynomials.  Indexing by the subtype, rather than using a nested
infimum over proofs on `ℝ`, avoids the `sInf ∅ = 0` junk value. -/
noncomputable def polyDefectNat (A : Matrix n n 𝕜) (b : n → 𝕜) (f : ℝ → ℝ) (d : ℕ) : ℝ :=
  ⨅ p : {p : ℝ[X] // p.natDegree ≤ d},
    ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A (p : ℝ[X]) *ᵥ b)‖

/-- The `degree` and subtype-indexed `natDegree` formulations of the defect agree. -/
theorem polyDefectNat_eq_polyDefect (A : Matrix n n 𝕜) (b : n → 𝕜) (f : ℝ → ℝ) (d : ℕ) :
    polyDefectNat A b f d = polyDefect A b f d := by
  let _ : Nonempty {p : ℝ[X] // p.natDegree ≤ d} := ⟨⟨0, by simp⟩⟩
  unfold polyDefectNat
  apply le_antisymm
  · apply le_polyDefect
    intro p hp
    have hbdd : BddBelow (Set.range fun p : {p : ℝ[X] // p.natDegree ≤ d} =>
        ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A (p : ℝ[X]) *ᵥ b)‖) := by
      refine ⟨0, ?_⟩
      rintro ε ⟨p, rfl⟩
      exact norm_nonneg _
    exact ciInf_le hbdd ⟨p, Polynomial.natDegree_le_iff_degree_le.mpr hp⟩
  · apply le_ciInf
    intro p
    exact polyDefect_le (Polynomial.natDegree_le_iff_degree_le.mp p.property)

/-- The subtype-indexed polynomial defect is nonnegative. -/
@[simp] theorem polyDefectNat_nonneg (A : Matrix n n 𝕜) (b : n → 𝕜) (f : ℝ → ℝ) (d : ℕ) :
    0 ≤ polyDefectNat A b f d := by
  rw [polyDefectNat_eq_polyDefect]
  exact polyDefect_nonneg A b f d

/-- Every polynomial with `natDegree ≤ d` gives an upper bound for `polyDefectNat`. -/
theorem polyDefectNat_le {A : Matrix n n 𝕜} {b : n → 𝕜} {f : ℝ → ℝ} {d : ℕ}
    {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    polyDefectNat A b f d ≤ ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖ := by
  rw [polyDefectNat_eq_polyDefect]
  exact polyDefect_le (Polynomial.natDegree_le_iff_degree_le.mp hp)

/-- A universal lower bound in the `natDegree` formulation. -/
theorem le_polyDefectNat {A : Matrix n n 𝕜} {b : n → 𝕜} {f : ℝ → ℝ} {d : ℕ} {c : ℝ}
    (h : ∀ p : ℝ[X], p.natDegree ≤ d →
      c ≤ ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖) :
    c ≤ polyDefectNat A b f d := by
  rw [polyDefectNat_eq_polyDefect]
  apply le_polyDefect
  intro p hp
  exact h p (Polynomial.natDegree_le_of_degree_le hp)

/-- For real matrices, every vector in the `(d + 1)`-generator Krylov space is an admissible
competitor.  This connects the defect directly to NLAlib's near-optimality statements. -/
theorem polyDefect_le_norm_sub_of_mem_krylovSpace {A : Matrix n n ℝ} {b y : n → ℝ}
    {f : ℝ → ℝ} {d : ℕ} (hy : y ∈ krylovSpace A b (d + 1)) :
    polyDefect A b f d ≤ ‖WithLp.toLp 2 (cfc f A *ᵥ b - y)‖ := by
  obtain ⟨p, hp, hpy⟩ := mem_krylovSpace_iff.mp hy
  have hpd : p.degree ≤ (d : WithBot ℕ) := by
    rw [← Polynomial.natDegree_le_iff_degree_le]
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hnat := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
      omega
  rw [← hpy]
  exact polyDefect_le hpd

/-- Scalar best uniform approximation on an interval containing the spectrum controls the
vector polynomial defect. -/
theorem polyDefect_le_minimaxError_mul_norm {A : Matrix n n 𝕜} {a c : ℝ}
    (h₁ : a • (1 : Matrix n n 𝕜) ≤ A) (h₂ : A ≤ c • (1 : Matrix n n 𝕜))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a c)) (b : n → 𝕜) (d : ℕ) :
    polyDefect A b f d ≤ minimaxError f (Set.Icc a c) d * ‖WithLp.toLp 2 b‖ := by
  let p := minimaxPoly f (Set.Icc a c) d
  have hp : p.degree ≤ (d : WithBot ℕ) := degree_minimaxPoly_le f (Set.Icc a c) d
  have hspec : specNorm (cfc f A - aeval A p) ≤ minimaxError f (Set.Icc a c) d :=
    specNorm_cfc_sub_aeval_le h₁ h₂ p (minimaxError_nonneg f (Set.Icc a c) d)
      (isUniformApproxOn_minimaxPoly isCompact_Icc hf d)
  calc
    polyDefect A b f d ≤ ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖ :=
      polyDefect_le hp
    _ = ‖WithLp.toLp 2 ((cfc f A - aeval A p) *ᵥ b)‖ := by rw [Matrix.sub_mulVec]
    _ ≤ specNorm (cfc f A - aeval A p) * ‖WithLp.toLp 2 b‖ :=
      norm_toLp_mulVec_le _ _
    _ ≤ minimaxError f (Set.Icc a c) d * ‖WithLp.toLp 2 b‖ :=
      mul_le_mul_of_nonneg_right hspec (norm_nonneg _)

/-- The polynomial defect is attained: some real polynomial of degree at most `d` realizes
the best error. -/
theorem exists_degree_le_norm_eq_polyDefect (A : Matrix n n 𝕜) (b : n → 𝕜)
    (f : ℝ → ℝ) (d : ℕ) :
    ∃ p : ℝ[X], p.degree ≤ (d : WithBot ℕ) ∧
      polyDefect A b f d = ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖ := by
  let L : ℝ[X] →ₗ[ℝ] EuclideanSpace 𝕜 n :=
    { toFun := fun p => WithLp.toLp 2 (aeval A p *ᵥ b)
      map_add' := by
        intro p q
        simp [Matrix.add_mulVec, WithLp.toLp_add]
      map_smul' := by
        intro c p
        simp [Matrix.smul_mulVec, WithLp.toLp_smul] }
  let P : Submodule ℝ (EuclideanSpace 𝕜 n) := (degreeLE ℝ d).map L
  have : FiniteDimensional ℝ (degreeLE ℝ d) := by
    rw [← degreeLT_succ_eq_degreeLE]
    exact LinearEquiv.finiteDimensional (degreeLTEquiv ℝ (d + 1)).symm
  obtain ⟨y, hyP, hy⟩ := Submodule.exists_infDist_eq_dist P
    (WithLp.toLp 2 (cfc f A *ᵥ b))
  obtain ⟨p, hp, rfl⟩ := hyP
  have hmin (q : ℝ[X]) (hq : q.degree ≤ (d : WithBot ℕ)) :
      dist (WithLp.toLp 2 (cfc f A *ᵥ b)) (L p) ≤
        dist (WithLp.toLp 2 (cfc f A *ᵥ b)) (L q) := by
    rw [← hy]
    exact Metric.infDist_le_dist_of_mem
      (Submodule.mem_map_of_mem (f := L) (mem_degreeLE.mpr hq))
  have hnorm (q : ℝ[X]) (hq : q.degree ≤ (d : WithBot ℕ)) :
      ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖ ≤
        ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A q *ᵥ b)‖ := by
    simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, dist_eq_norm,
      ← WithLp.toLp_sub] using hmin q hq
  refine ⟨p, mem_degreeLE.mp hp, le_antisymm (polyDefect_le (mem_degreeLE.mp hp)) ?_⟩
  apply le_polyDefect
  intro q hq
  exact hnorm q hq

/-- A best approximant in the subtype-indexed `natDegree` formulation. -/
theorem exists_natDegree_le_norm_eq_polyDefectNat (A : Matrix n n 𝕜) (b : n → 𝕜)
    (f : ℝ → ℝ) (d : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧
      polyDefectNat A b f d = ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖ := by
  obtain ⟨p, hp, hmin⟩ := exists_degree_le_norm_eq_polyDefect A b f d
  exact ⟨p, Polynomial.natDegree_le_of_degree_le hp, by
    rw [polyDefectNat_eq_polyDefect]
    exact hmin⟩

/-- An orthonormal frame identifies a target error with its coordinate error whenever the
function and polynomial evaluations are intertwined with the frame. -/
theorem norm_cfc_sub_aeval_mulVec_eq_of_frame {Q : Matrix n r 𝕜}
    (hQ : HasOrthonormalCols Q) {A : Matrix n n 𝕜} {T : Matrix r r 𝕜}
    {z : r → 𝕜} {f : ℝ → ℝ} (p : ℝ[X])
    (hf : cfc f A *ᵥ (Q *ᵥ z) = Q *ᵥ (cfc f T *ᵥ z))
    (hp : aeval A p *ᵥ (Q *ᵥ z) = Q *ᵥ (aeval T p *ᵥ z)) :
    ‖WithLp.toLp 2 (cfc f A *ᵥ (Q *ᵥ z) - aeval A p *ᵥ (Q *ᵥ z))‖ =
      ‖WithLp.toLp 2 (cfc f T *ᵥ z - aeval T p *ᵥ z)‖ := by
  rw [hf, hp, ← Matrix.mulVec_sub, hQ.norm_toLp_mulVec]

/-- Polynomial defects are invariant under an orthonormal frame that intertwines the target
function and every admissible polynomial. -/
theorem polyDefect_frame_eq {Q : Matrix n r 𝕜} (hQ : HasOrthonormalCols Q)
    {A : Matrix n n 𝕜} {T : Matrix r r 𝕜} {z : r → 𝕜} {f : ℝ → ℝ} {d : ℕ}
    (hf : cfc f A *ᵥ (Q *ᵥ z) = Q *ᵥ (cfc f T *ᵥ z))
    (hp : ∀ p : ℝ[X], p.degree ≤ (d : WithBot ℕ) →
      aeval A p *ᵥ (Q *ᵥ z) = Q *ᵥ (aeval T p *ᵥ z)) :
    polyDefect A (Q *ᵥ z) f d = polyDefect T z f d := by
  apply polyDefect_eq_of_forall_norm_eq
  intro p hpd
  exact norm_cfc_sub_aeval_mulVec_eq_of_frame hQ p hf (hp p hpd)

/-- The defect, viewed as the greatest lower bound of the admissible errors, is in fact their
least element. -/
theorem isLeast_polyDefect (A : Matrix n n 𝕜) (b : n → 𝕜) (f : ℝ → ℝ) (d : ℕ) :
    IsLeast {ε : ℝ | ∃ p : ℝ[X], p.degree ≤ (d : WithBot ℕ) ∧
      ε = ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖} (polyDefect A b f d) := by
  obtain ⟨p, hp, hmin⟩ := exists_degree_le_norm_eq_polyDefect A b f d
  refine ⟨⟨p, hp, hmin⟩, ?_⟩
  rintro ε ⟨q, hq, rfl⟩
  exact polyDefect_le hq

private lemma norm_cfc_sub_aeval_mulVec_real_smul (A : Matrix n n 𝕜) (b : n → 𝕜)
    (f : ℝ → ℝ) (c : ℝ) (p : ℝ[X]) :
    ‖WithLp.toLp 2 (cfc f A *ᵥ (c • b) - aeval A p *ᵥ (c • b))‖ =
      |c| * ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖ := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub, WithLp.toLp_smul, norm_smul,
    Real.norm_eq_abs]

/-- The polynomial defect is absolutely homogeneous in the starting vector. -/
theorem polyDefect_real_smul (A : Matrix n n 𝕜) (b : n → 𝕜) (f : ℝ → ℝ) (d : ℕ)
    (c : ℝ) : polyDefect A (c • b) f d = |c| * polyDefect A b f d := by
  obtain ⟨p, hp, hmin⟩ := exists_degree_le_norm_eq_polyDefect A b f d
  obtain ⟨q, hq, hminq⟩ := exists_degree_le_norm_eq_polyDefect A (c • b) f d
  apply le_antisymm
  · calc
      polyDefect A (c • b) f d ≤
          ‖WithLp.toLp 2 (cfc f A *ᵥ (c • b) - aeval A p *ᵥ (c • b))‖ :=
        polyDefect_le hp
      _ = |c| * ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖ :=
        norm_cfc_sub_aeval_mulVec_real_smul A b f c p
      _ = |c| * polyDefect A b f d := by rw [← hmin]
  · calc
      |c| * polyDefect A b f d ≤
          |c| * ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A q *ᵥ b)‖ :=
        mul_le_mul_of_nonneg_left (polyDefect_le hq) (abs_nonneg c)
      _ = ‖WithLp.toLp 2 (cfc f A *ᵥ (c • b) - aeval A q *ᵥ (c • b))‖ :=
        (norm_cfc_sub_aeval_mulVec_real_smul A b f c q).symm
      _ = polyDefect A (c • b) f d := hminq.symm

/-- Invariance of the subtype-indexed defect under an invariant orthonormal frame. -/
theorem polyDefectNat_invariant_frame {Q : Matrix n r 𝕜} (hQ : HasOrthonormalCols Q)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {T : Matrix r r 𝕜} (hT : T.IsHermitian)
    (hAQ : A * Q = Q * T) (f : ℝ → ℝ) (z : r → 𝕜) (d : ℕ) :
    polyDefectNat A (Q *ᵥ z) f d = polyDefectNat T z f d := by
  rw [polyDefectNat_eq_polyDefect, polyDefectNat_eq_polyDefect]
  exact polyDefect_frame_eq hQ
    (hA.cfc_mulVec_mulVec_eq_mulVec_cfc_mulVec hT hAQ f z)
    (fun p _ => aeval_mulVec_mulVec_eq_mulVec_aeval_mulVec hAQ p z)

/-- Absolute homogeneity of the subtype-indexed defect in the starting vector. -/
theorem polyDefectNat_real_smul (A : Matrix n n 𝕜) (b : n → 𝕜) (f : ℝ → ℝ) (d : ℕ)
    (c : ℝ) : polyDefectNat A (c • b) f d = |c| * polyDefectNat A b f d := by
  rw [polyDefectNat_eq_polyDefect, polyDefectNat_eq_polyDefect, polyDefect_real_smul]

/-- Exact scaled transfer of the best polynomial defect through an invariant orthonormal
frame.  This is the defect-level form of step F2 in the DGK argument. -/
theorem polyDefectNat_invariant_frame_real_smul {Q : Matrix n r 𝕜}
    (hQ : HasOrthonormalCols Q) {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {T : Matrix r r 𝕜} (hT : T.IsHermitian) (hAQ : A * Q = Q * T)
    (f : ℝ → ℝ) (β : ℝ) (z : r → 𝕜) (d : ℕ) :
    polyDefectNat A (β • (Q *ᵥ z)) f d = |β| * polyDefectNat T z f d := by
  rw [polyDefectNat_real_smul, polyDefectNat_invariant_frame hQ hA hT hAQ]

/-- Coercion-facing form of `polyDefectNat_invariant_frame_real_smul`, with the scalar action
by `(β : 𝕜)` used by the Lanczos frame identities. -/
theorem polyDefectNat_invariant_frame_ofReal_smul {Q : Matrix n r 𝕜}
    (hQ : HasOrthonormalCols Q) {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {T : Matrix r r 𝕜} (hT : T.IsHermitian) (hAQ : A * Q = Q * T)
    (f : ℝ → ℝ) (β : ℝ) (z : r → 𝕜) (d : ℕ) :
    polyDefectNat A ((β : 𝕜) • (Q *ᵥ z)) f d = |β| * polyDefectNat T z f d := by
  rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜) β (Q *ᵥ z)]
  exact polyDefectNat_invariant_frame_real_smul hQ hA hT hAQ f β z d

end NLAlib
