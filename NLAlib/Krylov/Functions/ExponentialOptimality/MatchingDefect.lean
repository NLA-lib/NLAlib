/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.PolyDefect
public import NLAlib.Krylov.Functions.ExponentialOptimality.TridiagonalSupport
public import NLAlib.Krylov.Functions.ExponentialOptimality.MatchingFamily
public import NLAlib.ForMathlib.Analysis.InnerProductSpace.PiL2

/-!
# Matching residuals and best polynomial defects

Support orthogonality for a matching residual and a lower-degree Krylov correction gives the
two defect comparisons in the DGK matching-family argument.

## Main results

* `norm_toLp_le_norm_toLp_add_of_disjoint_support`
* `norm_toLp_le_of_eq_tail`
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Adding a vector supported on the complement of the zero set of `x` cannot decrease any
coordinate norm, and hence cannot decrease the Euclidean norm. -/
theorem norm_toLp_le_norm_toLp_add_of_disjoint_support {P : n → Prop} {x y : n → 𝕜}
    (hx : ∀ i, P i → x i = 0) (hy : ∀ i, ¬P i → y i = 0) :
    ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 (x + y)‖ := by
  apply EuclideanSpace.norm_toLp_le_norm_toLp
  intro i
  by_cases hi : P i
  · rw [hx i hi, norm_zero]
    exact norm_nonneg _
  · rw [Pi.add_apply, hy i hi, add_zero]

/-- A vector vanishing below `m` is dominated by any vector with the same tail. -/
theorem norm_toLp_le_of_eq_tail {N m : ℕ} (u v : Fin N → 𝕜)
    (hulow : ∀ i : Fin N, (i : ℕ) < m → u i = 0)
    (huvtail : ∀ i : Fin N, m ≤ (i : ℕ) → u i = v i) :
    ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 v‖ := by
  apply EuclideanSpace.norm_toLp_le_norm_toLp
  intro i
  by_cases hi : (i : ℕ) < m
  · rw [hulow i hi, norm_zero]
    exact norm_nonneg _
  · rw [huvtail i (le_of_not_gt hi)]

/-- If a candidate residual vanishes on `P`, and every correction from an admissible polynomial
vanishes off `P`, then its norm is at most the best polynomial defect. -/
theorem norm_toLp_cfc_sub_aeval_mulVec_le_polyDefectNat_of_support
    {A : Matrix n n 𝕜} {b : n → 𝕜} {f : ℝ → ℝ} {d : ℕ} {P : n → Prop} {p : ℝ[X]}
    (hzero : ∀ i, P i → (cfc f A *ᵥ b - aeval A p *ᵥ b) i = 0)
    (hsupp : ∀ q : ℝ[X], q.natDegree ≤ d → ∀ i, ¬P i →
      (aeval A p *ᵥ b - aeval A q *ᵥ b) i = 0) :
    ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖ ≤ polyDefectNat A b f d := by
  apply le_polyDefectNat
  intro q hq
  have heq : cfc f A *ᵥ b - aeval A q *ᵥ b =
      (cfc f A *ᵥ b - aeval A p *ᵥ b) + (aeval A p *ᵥ b - aeval A q *ᵥ b) := by
    abel
  rw [heq]
  exact norm_toLp_le_norm_toLp_add_of_disjoint_support hzero (hsupp q hq)

/-- For a matching polynomial of degree at most `D`, the residual on the first `D + 1`
coordinates is bounded by every defect of degree at most `d ≤ D`. -/
theorem norm_toLp_cfc_sub_aeval_mulVec_single_zero_le_polyDefectNat
    {N D d : ℕ} [NeZero N] (hdD : d ≤ D) {T : Matrix (Fin N) (Fin N) 𝕜}
    (hT : IsTridiagonal T) {f : ℝ → ℝ} {p : ℝ[X]} (hp : p.natDegree ≤ D)
    (hmatch : ∀ i : Fin N, (i : ℕ) ≤ D →
      (cfc f T *ᵥ Pi.single 0 1 - aeval T p *ᵥ Pi.single 0 1) i = 0) :
    ‖WithLp.toLp 2 (cfc f T *ᵥ Pi.single 0 1 - aeval T p *ᵥ Pi.single 0 1)‖ ≤
      polyDefectNat T (Pi.single 0 1) f d := by
  apply norm_toLp_cfc_sub_aeval_mulVec_le_polyDefectNat_of_support
    (P := fun i : Fin N => (i : ℕ) ≤ D) hmatch
  intro q hq i hi
  have hdiff : (p - q).natDegree ≤ D :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hp (hq.trans hdD))
  rw [← Matrix.sub_mulVec, ← map_sub, Matrix.mulVec_single_one, Matrix.col_apply]
  exact hT.aeval_apply_zero_eq_zero (i := i) (by omega)

/-- The real m4 matching family gives the residual-zero hypothesis on every row below `m`. -/
theorem aeval_realMatchingFamily_sub_mulVec_apply_castLE {N m : ℕ} [NeZero N]
    (hmn : m ≤ N) (T : Matrix (Fin N) (Fin N) 𝕜) (V : Matrix (Fin m) (Fin m) ℝ)
    (hV : krylovHeadMatrix T (Pi.single 0 1) (Fin.castLE hmn) =
      V.map (fun x => (x : 𝕜)))
    (hVunit : IsUnit V.det) (y : ℝ → Fin m → ℝ) (E : ℝ → Fin N → 𝕜)
    (hE : ∀ r i, E r (Fin.castLE hmn i) = (y r i : 𝕜)) (r : ℝ)
    (i : Fin N) (hi : (i : ℕ) < m) :
    (E r - aeval T (realMatchingFamily V y r) *ᵥ Pi.single 0 1) i = 0 := by
  let j : Fin m := ⟨(i : ℕ), hi⟩
  have hij : Fin.castLE hmn j = i := Fin.ext rfl
  have hval := aeval_realMatchingFamily_mulVec_apply T (Pi.single 0 1) (Fin.castLE hmn)
    V hV hVunit y E hE r j
  rw [← hij, Pi.sub_apply, hval, sub_self]

/-- Version of the matching-residual comparison accepting the `degree < m` bound produced by
`MatchingFamily.degree_matchingFamily_lt`. -/
theorem norm_toLp_cfc_sub_aeval_mulVec_single_zero_le_polyDefectNat_of_degree_lt
    {N m d : ℕ} [NeZero N] (hm : 0 < m) (hd : d ≤ m - 1)
    {T : Matrix (Fin N) (Fin N) 𝕜} (hT : IsTridiagonal T) {f : ℝ → ℝ} {p : ℝ[X]}
    (hp : p.degree < (m : WithBot ℕ))
    (hmatch : ∀ i : Fin N, (i : ℕ) ≤ m - 1 →
      (cfc f T *ᵥ Pi.single 0 1 - aeval T p *ᵥ Pi.single 0 1) i = 0) :
    ‖WithLp.toLp 2 (cfc f T *ᵥ Pi.single 0 1 - aeval T p *ᵥ Pi.single 0 1)‖ ≤
      polyDefectNat T (Pi.single 0 1) f d := by
  apply norm_toLp_cfc_sub_aeval_mulVec_single_zero_le_polyDefectNat
    (D := m - 1) hd hT (p := p) ?_ hmatch
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hnat := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
    omega

/-- Every tail entry of the target is a lower bound for the lower-degree polynomial defect. -/
theorem norm_apply_cfc_mulVec_single_zero_le_polyDefectNat
    {N d : ℕ} [NeZero N] {T : Matrix (Fin N) (Fin N) 𝕜}
    (hT : IsTridiagonal T) (f : ℝ → ℝ) {i : Fin N} (hi : d < (i : ℕ)) :
    ‖(cfc f T *ᵥ Pi.single 0 1) i‖ ≤ polyDefectNat T (Pi.single 0 1) f d := by
  apply le_polyDefectNat
  intro q hq
  have hq0 : (aeval T q *ᵥ Pi.single 0 1) i = 0 := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    exact hT.aeval_apply_zero_eq_zero (hq.trans_lt hi)
  have hval : (cfc f T *ᵥ Pi.single 0 1 - aeval T q *ᵥ Pi.single 0 1) i =
      (cfc f T *ᵥ Pi.single 0 1) i := by
    rw [Pi.sub_apply, hq0, sub_zero]
  rw [← hval]
  simpa using PiLp.norm_apply_le
    (WithLp.toLp 2 (cfc f T *ᵥ Pi.single 0 1 - aeval T q *ᵥ Pi.single 0 1)) i

/-- Support-form F7 estimate: a residual vanishing below `d + 2` and agreeing with the
exponential target from then on has the DGK operator bound at defect degree `d`. -/
theorem norm_toLp_mulVec_add_le_two_specNorm_add_boundary_mul_polyDefectNat
    {N d : ℕ} [NeZero N] (hdN : d + 2 < N) {T : Matrix (Fin N) (Fin N) 𝕜}
    (hT : IsTridiagonal T) (f : ℝ → ℝ) (v v' : Fin N → 𝕜)
    (hvlow : ∀ i : Fin N, (i : ℕ) < d + 2 → v i = 0)
    (hvtail : ∀ i : Fin N, d + 2 ≤ (i : ℕ) → v i = (cfc f T *ᵥ Pi.single 0 1) i)
    (hv'low : ∀ i : Fin N, (i : ℕ) < d + 2 → v' i = 0)
    (hv'tail : ∀ i : Fin N, d + 2 ≤ (i : ℕ) →
      v' i = -(T *ᵥ (cfc f T *ᵥ Pi.single 0 1)) i) :
    ‖WithLp.toLp 2 (T *ᵥ v + v')‖ ≤
      (2 * specNorm T + ‖T (⟨d + 2, hdN⟩ : Fin N) (⟨d + 1, by omega⟩ : Fin N)‖) *
        polyDefectNat T (Pi.single 0 1) f d := by
  have hbase := norm_toLp_mulVec_add_le_tridiagonal (m := d + 2) (by omega) hdN hT
    (cfc f T *ᵥ Pi.single 0 1) v v' hvlow hvtail hv'low hv'tail
  have hv : ‖WithLp.toLp 2 v‖ ≤ polyDefectNat T (Pi.single 0 1) f d := by
    apply le_polyDefectNat
    intro q hq
    apply EuclideanSpace.norm_toLp_le_norm_toLp
    intro i
    by_cases hi : (i : ℕ) < d + 2
    · rw [hvlow i hi, norm_zero]
      exact norm_nonneg _
    · rw [hvtail i (le_of_not_gt hi)]
      have hq0 : (aeval T q *ᵥ Pi.single 0 1) i = 0 := by
        rw [Matrix.mulVec_single_one, Matrix.col_apply]
        exact hT.aeval_apply_zero_eq_zero (by omega)
      simp only [Pi.sub_apply, hq0, sub_zero]
      exact le_rfl
  have he : ‖(cfc f T *ᵥ Pi.single 0 1) (⟨d + 1, by omega⟩ : Fin N)‖ ≤
      polyDefectNat T (Pi.single 0 1) f d :=
    norm_apply_cfc_mulVec_single_zero_le_polyDefectNat hT f
      (i := ⟨d + 1, by omega⟩) (by dsimp; omega)
  have hmul : ‖T (⟨d + 2, hdN⟩ : Fin N) (⟨d + 1, by omega⟩ : Fin N) *
      (cfc f T *ᵥ Pi.single 0 1) (⟨d + 1, by omega⟩ : Fin N)‖ ≤
      ‖T (⟨d + 2, hdN⟩ : Fin N) (⟨d + 1, by omega⟩ : Fin N)‖ *
        polyDefectNat T (Pi.single 0 1) f d := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  calc
    ‖WithLp.toLp 2 (T *ᵥ v + v')‖ ≤
        2 * specNorm T * ‖WithLp.toLp 2 v‖ +
          ‖T (⟨d + 2, hdN⟩ : Fin N) (⟨d + 1, by omega⟩ : Fin N) *
            (cfc f T *ᵥ Pi.single 0 1) (⟨d + 1, by omega⟩ : Fin N)‖ := hbase
    _ ≤ 2 * specNorm T * polyDefectNat T (Pi.single 0 1) f d +
          ‖T (⟨d + 2, hdN⟩ : Fin N) (⟨d + 1, by omega⟩ : Fin N)‖ *
            polyDefectNat T (Pi.single 0 1) f d :=
      add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) hmul
    _ = (2 * specNorm T + ‖T (⟨d + 2, hdN⟩ : Fin N) (⟨d + 1, by omega⟩ : Fin N)‖) *
          polyDefectNat T (Pi.single 0 1) f d := by ring

/-- The complete support/defect estimate for the DGK matching-family operator.  The sharper
constant retains the coupling entry; no hypothesis on its sign is needed. -/
theorem norm_toLp_mulVec_add_matchingResidual_le {N m : ℕ} [NeZero N]
    (hm2 : 2 ≤ m) (hm : m < N) {T : Matrix (Fin N) (Fin N) 𝕜}
    (hT : IsTridiagonal T) {f : ℝ → ℝ} {p : ℝ[X]} (hp : p.degree < (m : WithBot ℕ))
    {E : Fin N → 𝕜} (hE : E = cfc f T *ᵥ Pi.single 0 1)
    (hmatch : ∀ i : Fin N, (i : ℕ) < m →
      (E - aeval T p *ᵥ Pi.single 0 1) i = 0)
    {d' : Fin N → 𝕜}
    (hd'low : ∀ i : Fin N, (i : ℕ) < m → d' i = 0)
    (hd'tail : ∀ i : Fin N, m ≤ (i : ℕ) → d' i = -(T *ᵥ E) i) :
    ‖WithLp.toLp 2 (T *ᵥ (E - aeval T p *ᵥ Pi.single 0 1) + d')‖ ≤
      (2 * specNorm T + ‖T ⟨m, hm⟩ ⟨m - 1, by omega⟩‖) *
        polyDefectNat T (Pi.single 0 1) f (m - 2) := by
  subst E
  have hpNat : p.natDegree ≤ m - 1 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hnat := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
      omega
  have hdtail : ∀ i : Fin N, m ≤ (i : ℕ) →
      (cfc f T *ᵥ Pi.single 0 1 - aeval T p *ᵥ Pi.single 0 1) i =
        (cfc f T *ᵥ Pi.single 0 1) i := by
    intro i hi
    have hp0 : (aeval T p *ᵥ Pi.single 0 1) i = 0 := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      exact hT.aeval_apply_zero_eq_zero (by omega)
    rw [Pi.sub_apply, hp0, sub_zero]
  have hbase := norm_toLp_mulVec_add_le_tridiagonal (m := m) (by omega) hm hT
    (cfc f T *ᵥ Pi.single 0 1)
    (cfc f T *ᵥ Pi.single 0 1 - aeval T p *ᵥ Pi.single 0 1) d'
    hmatch hdtail hd'low hd'tail
  have hd : ‖WithLp.toLp 2
      (cfc f T *ᵥ Pi.single 0 1 - aeval T p *ᵥ Pi.single 0 1)‖ ≤
      polyDefectNat T (Pi.single 0 1) f (m - 2) := by
    apply norm_toLp_cfc_sub_aeval_mulVec_single_zero_le_polyDefectNat_of_degree_lt
      (m := m) (by omega) (by omega) hT hp
    intro i hi
    exact hmatch i (by omega)
  have hprev : ‖(cfc f T *ᵥ Pi.single 0 1) ⟨m - 1, by omega⟩‖ ≤
      polyDefectNat T (Pi.single 0 1) f (m - 2) :=
    norm_apply_cfc_mulVec_single_zero_le_polyDefectNat hT f (i := ⟨m - 1, by omega⟩)
      (by dsimp; omega)
  have hprod : ‖T ⟨m, hm⟩ ⟨m - 1, by omega⟩ *
      (cfc f T *ᵥ Pi.single 0 1) ⟨m - 1, by omega⟩‖ ≤
      ‖T ⟨m, hm⟩ ⟨m - 1, by omega⟩‖ * polyDefectNat T (Pi.single 0 1) f (m - 2) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hprev (norm_nonneg _)
  calc
    ‖WithLp.toLp 2 (T *ᵥ
        (cfc f T *ᵥ Pi.single 0 1 - aeval T p *ᵥ Pi.single 0 1) + d')‖ ≤
        2 * specNorm T * ‖WithLp.toLp 2
          (cfc f T *ᵥ Pi.single 0 1 - aeval T p *ᵥ Pi.single 0 1)‖ +
          ‖T ⟨m, hm⟩ ⟨m - 1, by omega⟩ *
            (cfc f T *ᵥ Pi.single 0 1) ⟨m - 1, by omega⟩‖ := hbase
    _ ≤ 2 * specNorm T * polyDefectNat T (Pi.single 0 1) f (m - 2) +
          ‖T ⟨m, hm⟩ ⟨m - 1, by omega⟩‖ *
            polyDefectNat T (Pi.single 0 1) f (m - 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hd (by positivity)) hprod
    _ = (2 * specNorm T + ‖T ⟨m, hm⟩ ⟨m - 1, by omega⟩‖) *
          polyDefectNat T (Pi.single 0 1) f (m - 2) := by ring

/-- The matching-family operator is bounded by `3 * specNorm T` times the best defect. -/
theorem norm_toLp_mulVec_add_matchingResidual_le_three {N m : ℕ} [NeZero N]
    (hm2 : 2 ≤ m) (hm : m < N) {T : Matrix (Fin N) (Fin N) 𝕜}
    (hT : IsTridiagonal T) {f : ℝ → ℝ} {p : ℝ[X]} (hp : p.degree < (m : WithBot ℕ))
    {E : Fin N → 𝕜} (hE : E = cfc f T *ᵥ Pi.single 0 1)
    (hmatch : ∀ i : Fin N, (i : ℕ) < m →
      (E - aeval T p *ᵥ Pi.single 0 1) i = 0)
    {d' : Fin N → 𝕜}
    (hd'low : ∀ i : Fin N, (i : ℕ) < m → d' i = 0)
    (hd'tail : ∀ i : Fin N, m ≤ (i : ℕ) → d' i = -(T *ᵥ E) i) :
    ‖WithLp.toLp 2 (T *ᵥ (E - aeval T p *ᵥ Pi.single 0 1) + d')‖ ≤
      3 * specNorm T * polyDefectNat T (Pi.single 0 1) f (m - 2) := by
  have hmain := norm_toLp_mulVec_add_matchingResidual_le hm2 hm hT hp hE hmatch hd'low hd'tail
  have hentry : ‖T ⟨m, hm⟩ ⟨m - 1, by omega⟩‖ ≤ specNorm T :=
    norm_apply_le_specNorm _ _ _
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (polyDefectNat_nonneg _ _ _ _))
  have hnorm0 : 0 ≤ specNorm T := specNorm_nonneg T
  linarith

end NLAlib
