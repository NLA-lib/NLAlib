/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Assembly
public import NLAlib.Eigensolvers.SpectralSubdivision.ScheduleAccuracy

/-!
# Global and local errors of a subdivision level

The word products determine both the new tracked similarity and the two child
compressions. The local compression uses the untruncated product error, while
the global backward error also includes the discarded lower-left couplings.

## Main results

* `NLAlib.SpectralSubdivision.conservative_level_errors` propagates the two
  cumulative error budgets and bounds the compression error in every child.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open scoped Matrix

private theorem child_in_parent {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (V : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) ℂ)
    (S T : Matrix (Fin n) (Fin n) ℂ) (label : Fin n → ℕ)
    (a : ↥rs.toFinset) {k : ℕ} (e : Fin k ↪ Fin a.val.2) :
    let row := fun i : Fin a.val.2 => partitionRows hp ⟨a,i⟩
    let child := row ∘ e
    (∀ i j, label (child i) = label (child j)) →
    specNorm ((truncateToBlocks label T).submatrix child child -
      ((V a)ᴴ * S.submatrix row row * V a).submatrix e e) ≤
      specNorm (T - (assembledBasis hp V)ᴴ * S * assembledBasis hp V) := by
  intro row child same
  have inj : Function.Injective child := by
    intro i j h
    have v := congrArg Fin.val h
    change a.val.1 + (e i).val = a.val.1 + (e j).val at v
    exact e.injective (Fin.ext (Nat.add_left_cancel v))
  let p : Fin k ↪ Fin n := ⟨child,inj⟩
  have err := child_compression_error label p same T
    ((assembledBasis hp V)ᴴ * S * assembledBasis hp V)
  have h := assembledBasis_similarity_block hp V S a a
  have eq := congrArg (fun B : Matrix (Fin a.val.2) (Fin a.val.2) ℂ => B.submatrix e e) h
  change _ = ((V a)ᴴ * S.submatrix row row * V a).submatrix e e at eq
  rw [← eq]
  exact err

/-- Given the basis and coupling estimates of the visited parents, the three rounded
products stay in range. The full truncated iterate accumulates at most
$34n/s^{150}$ additional backward error, and the compression of any one child incurs
at most $30/s^{150}$ error. Both bounds concern the same computed matrix.
[Colbrook2026, Sections 7–9]. -/
theorem conservative_level_errors {n j : ℕ} (hn : 0 < n) {rs : List (ℕ × ℕ)}
    (hp : IsRangePartition n rs) (r : ↥rs.toFinset → ℕ) (hr : ∀ a, r a ≤ a.val.2)
    (V Z : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) ℂ) {s : ℝ} (hs : 256 ≤ s)
    (ho : ∀ a, HasOrthonormalCols (V a)) (hnr : ∀ a, specNorm (V a - Z a) ≤ 1/s^2500)
    {E : Type} (dec : E → ℂ) {u Ω : ℝ} {μ : ℕ → ℝ} {mm : MatMulMap E}
    (hmul : IsMatMulErr dec u 0 Ω μ mm) (Q S B H : Matrix (Fin n) (Fin n) E)
    (hH : H.map dec = (B.map dec)ᴴ) (hB : B.map dec = assembledBasis hp Z)
    (hS : (S.map dec).BlockTriangular (rangeLabel rs))
    (hq : 0 ≤ μ n * u) (hqS : μ n * u ≤ 1/s^2500) (hΩ : s^360 ≤ Ω)
    (A₀ : Matrix (Fin n) (Fin n) ℂ) (hroot : specNorm A₀ ≤ 3/2)
    (hprev : IsTrackedUnitarySimilar (6*j/s^2500) (34*j*n/s^150) 1 A₀ (Q.map dec) (S.map dec))
    (hsmall : 6*j/s^2500 ≤ 1) (hback : 34*j*n/s^150 ≤ 1/2) :
    let row := fun (a : ↥rs.toFinset) (i : Fin a.val.2) => partitionRows hp ⟨a,i⟩
    (∀ a : ↥rs.toFinset, specNorm (((V a)ᴴ * (S.map dec).submatrix (row a) (row a) * V a).submatrix
      ((↑) : {i : Fin a.val.2 // r a ≤ i.val} → Fin a.val.2) (Fin.castLE (hr a))) ≤ 4/s^150) →
    let l := splitLabels hp r
    let T := truncateToBlocks l ((mm (mm H S) B).map dec)
    T.BlockTriangular l ∧
      IsTrackedUnitarySimilar (6*(j+1)/s^2500) (34*(j+1)*n/s^150) 1 A₀ ((mm Q B).map dec) T ∧
      ∀ (a : ↥rs.toFinset) {k : ℕ} (e : Fin k ↪ Fin a.val.2),
        (∀ i j, l (row a (e i)) = l (row a (e j))) →
        specNorm (T.submatrix (row a ∘ e) (row a ∘ e) -
          ((V a)ᴴ * (S.map dec).submatrix (row a) (row a) * V a).submatrix e e) ≤ 30/s^150 := by
  intro row coupling l T
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  let q := 1/s^2500
  let w := 1/s^150
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    simpa [q] using one_div_le_one_div_of_le one_pos (one_le_pow₀ (n := 2500) hs1)
  have hqw : q ≤ w := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hs1 (by decide))
  have hSn : specNorm (S.map dec) ≤ 2 := by linarith [hprev.specNorm_le_add]
  obtain ⟨U,_,hU,hQu,_,_⟩ := hprev.exists_eq_mul_mul_conjTranspose (by positivity)
  have hQn : specNorm (Q.map dec) ≤ 2 := by
    have h := specNorm_add_le (Q.map dec - U) U
    rw [sub_add_cancel] at h
    linarith [hU.specNorm_le_one]
  have range : 16 ≤ Ω := by
    have h : s ≤ s^360 := by simpa using pow_le_pow_right₀ hs1 (by decide : 1 ≤ 360)
    linarith
  have hSΩ : 8*specNorm (S.map dec) ≤ Ω := by linarith
  have hQΩ : 2*specNorm (Q.map dec) ≤ Ω := by linarith
  obtain ⟨tri,localStep⟩ := isTrackedUnitarySimilar_of_parent_cuts hp r hr V Z hq0 hq1
    (by positivity) ho hnr dec hmul Q S B H hH hB hS hq (hqS.trans hq1) hSΩ hQΩ coupling
  have he : (12*(μ n*u)+3*q)*specNorm (S.map dec) ≤ 30*w := by
    calc
      _ ≤ (12*w+3*w)*2 := by gcongr; exact hqS.trans hqw
      _ = _ := by ring
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hstep := localStep.mono (show 2*(μ n*u)+q ≤ 3*q by linarith only [hqS])
    (show √(n:ℝ)*((12*(μ n*u)+3*q)*specNorm (S.map dec))+4/s^150 ≤ 34*n*w by
      have h₁ := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg (n : ℝ))
      have h₂ := mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hn1))
        (show 0 ≤ 30*w by dsimp [w]; positivity)
      have h₃ := mul_le_mul_of_nonneg_right hn1 (by dsimp [w]; positivity : 0 ≤ 4*w)
      simp only [w,div_eq_mul_inv] at h₁ h₂ h₃ ⊢
      linarith only [h₁,h₂,h₃])
  have total := IsTrackedUnitarySimilar.trans (show 0 ≤ 3*q by positivity) hprev hstep
  refine ⟨tri,total.mono ?_ ?_,fun a k e same => ?_⟩
  · have inc := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 3*q by positivity)
    simp only [q,div_eq_mul_inv] at inc ⊢
    ring_nf at inc ⊢
    linarith only [inc]
  · dsimp only [w]; ring_nf; rfl
  · obtain ⟨unit,dist⟩ := assembledBasis_unitary_and_error hp V Z hq0 ho hnr
    rw [← hB] at dist
    have pre := (level_product_errors dec hmul Q S B H hH _ unit dist hq1 hq (hqS.trans hq1)
      hSΩ hQΩ).1
    exact (child_in_parent hp V (S.map dec) _ l a e same).trans (pre.trans
      (he.trans_eq (by dsimp only [w]; ring)))

end NLAlib.SpectralSubdivision
