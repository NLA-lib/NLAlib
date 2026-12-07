/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.NumericalLevel
public import NLAlib.Eigensolvers.SpectralSubdivision.CellOwnership

/-!
# The two physical children of a contiguous split

The local basis is indexed in the order of the rows. Its leading and trailing
columns give complementary frames, including at the endpoint ranks.

## Main results

* `NLAlib.SpectralSubdivision.split_frames` identifies both child frames and
  proves their orthogonality and completeness.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open scoped Matrix

/-- The row of the parent corresponding to row `i` of the trailing child. -/
def trailingRows {k r : ℕ} (hr : r ≤ k) : Fin (k-r) ↪ Fin k where
  toFun i := ⟨r+i,by have := i.isLt; omega⟩
  inj' i j h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- Selecting two sets of columns turns the rotated parent submatrix into the
corresponding rectangular compression, without changing coordinates. -/
theorem frame_compression {k l r : ℕ} (A U : Matrix (Fin k) (Fin k) ℂ)
    (left : Fin l → Fin k) (right : Fin r → Fin k) :
    (U.submatrix id left)ᴴ * A * U.submatrix id right = (Uᴴ*A*U).submatrix left right := by
  rw [Matrix.conjTranspose_submatrix]
  rw [show Uᴴ.submatrix left id * A = (Uᴴ*A).submatrix left id from
    (Matrix.submatrix_mul _ _ left id id Function.bijective_id).symm]
  exact (Matrix.submatrix_mul _ _ left id right Function.bijective_id).symm

/-- The two physical frames partition the actual local unitary, even if one side is
empty. The coupling inherited from the lower-left submatrix bounds their cross term. -/
theorem split_frames {k r : ℕ} (hr : r ≤ k) (U A : Matrix (Fin k) (Fin k) ℂ)
    (unit : HasOrthonormalCols U) :
    let L := U.submatrix id (Fin.castLE hr)
    let R := U.submatrix id (trailingRows hr)
    HasOrthonormalCols L ∧ HasOrthonormalCols R ∧ Rᴴ * L = 0 ∧ L * Lᴴ + R * Rᴴ = 1 ∧
      specNorm (Rᴴ * A * L) ≤ specNorm ((Uᴴ * A * U).submatrix
        ((↑) : {i : Fin k // r ≤ i.val} → Fin k) (Fin.castLE hr)) := by
  intro L R
  let left := Fin.castLE hr
  let right := trailingRows hr
  have hh : r + (k-r) = k := by omega
  let e : Fin r ⊕ Fin (k-r) ≃ Fin k := finSumFinEquiv.trans (finCongr hh)
  have hl (i) : e (Sum.inl i) = left i := by apply Fin.ext; rfl
  have ht (i) : e (Sum.inr i) = right i := by apply Fin.ext; rfl
  refine ⟨unit.submatrix (Equiv.refl _) (Fin.castLE_injective hr),
    unit.submatrix (Equiv.refl _) right.injective,?_,?_,?_⟩
  · change (U.submatrix id right)ᴴ * U.submatrix id left = _
    rw [Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ right id _ Function.bijective_id,
      unit]
    ext i j : 1
    have ne : right i ≠ left j := by
      intro eq
      rw [← ht,← hl] at eq
      cases e.injective eq
    simp [Matrix.submatrix_apply,ne]
  · rw [← unit.mul_conjTranspose_self]
    ext i j : 1
    let f := fun t => U i t * star (U j t)
    have h := e.sum_comp f
    rw [Fintype.sum_sum_type] at h
    simpa only [hl,ht,f,L,R,left,right,Matrix.add_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq, dotProduct] using h
  · rw [frame_compression]
    let rows := fun i : Fin (k-r) => (⟨right i,Nat.le_add_right r i⟩ : {t : Fin k // r ≤ t.val})
    have inj : Function.Injective rows := fun i j h => right.injective (congrArg Subtype.val h)
    let T := Uᴴ * A * U
    let F := T.submatrix ((↑) : {i : Fin k // r ≤ i.val} → Fin k) left
    have eq : T.submatrix right left = F.submatrix rows id := rfl
    change specNorm (T.submatrix right left) ≤ specNorm F
    rw [eq]
    exact specNorm_submatrix_le F (r := rows) (c := id) inj Function.injective_id

/-- The two child ranges selected by a rank are precisely the constant-label diagonal
submatrices kept intact by the level's truncation. -/
theorem same_child_labels {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (rank : ↥rs.toFinset → ℕ) (hr : ∀ a, rank a ≤ a.val.2) (a : ↥rs.toFinset) :
    let row := fun (i : Fin a.val.2) => partitionRows hp ⟨a,i⟩
    let label := rangeLabel (N := n) (childRanges rs rank)
    (∀ i : Fin (rank a), label (row (Fin.castLE (hr a) i)) = a.val.1) ∧
      ∀ i : Fin (a.val.2-rank a), label (row (trailingRows (hr a) i)) = a.val.1 + rank a := by
  intro row label
  change (∀ i, rangeLabel _ _ = _) ∧ ∀ i, rangeLabel _ _ = _
  rw [(childRanges_partition hp rank hr).2]
  let f := fun p : Σ b : ↥rs.toFinset, Fin b.val.2 =>
    if p.2.val < rank p.1 then p.1.val.1 else p.1.val.1 + rank p.1
  have atRow (i : Fin a.val.2) : splitLabels hp rank (row i) = f ⟨a,i⟩ :=
    congrArg f ((partitionRows hp).symm_apply_apply _)
  constructor
  · intro i
    rw [atRow]; exact if_pos i.isLt
  · intro i
    rw [atRow]; exact if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _))

private theorem scheduled_resolvent_room {s κ : ℝ} (hs : 256 ≤ s) (hκ : κ ≤ 2 * s ^ 31) :
    κ/(1/s^105)*(30/s^150+4/s^150) + (1+κ)*(1/s^150) < 1 := by
  have hp : 0 < s := by linarith
  have h1 : 1 ≤ s := by linarith
  have h14 : (256:ℝ) ≤ s^14 := hs.trans (by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 14))
  have h119 := pow_le_pow_right₀ h1 (by decide : 14 ≤ 119)
  have h150 := pow_le_pow_right₀ h1 (by decide : 14 ≤ 150)
  calc
    _ ≤ (2*s^31)/(1/s^105)*(30/s^150+4/s^150) + (1+2*s^31)*(1/s^150) := by gcongr
    _ = 68/s^14 + 1/s^150 + 2/s^119 := by field_simp; ring
    _ ≤ 68/256+1/256+2/256 := by gcongr <;> linarith
    _ < _ := by norm_num

/-- A successful physical cut passes the old cell membership and the correct ideal
half-plane to the eigenvalues of the two computed diagonal children, including at
endpoint ranks. All perturbation allowances are the scheduled ones. -/
theorem labels_of_stored_children {m r N : ℕ} (hr : r ≤ m) (U A V : Matrix (Fin m) (Fin m) ℂ)
    (unit : HasOrthonormalCols U) (hV : IsUnit V) (d : Fin m → ℂ)
    (diag : A * V = V * Matrix.diagonal d) (z : ℂ) (hz : ‖z‖ = 1) (c c₀ : ℝ)
    (C VC : Matrix (Fin r) (Fin r) ℂ) (D VD : Matrix (Fin (m - r)) (Fin (m - r)) ℂ)
    (dc : Fin r → ℂ) (dd : Fin (m - r) → ℂ)
    (hcU : IsUnit VC) (hcD : C * VC = VC * Matrix.diagonal dc)
    (hdU : IsUnit VD) (hdD : D * VD = VD * Matrix.diagonal dd)
    {s ep ec : ℝ} (hs : 256 ≤ s) (hκ : pseudoConditionNumber V ≤ 2 * s ^ 31)
    (root : Fin N → ℂ) (lp : Fin m ↪ Fin N) (lc : Fin r ↪ Fin N) (ld : Fin (m - r) ↪ Fin N)
    (cell : Fin N → Prop) (inside : ∀ i, cell (lp i))
    (gaps : ∀ i j, i ≠ j → 1 / s ^ 101 ≤ ‖root i - root j‖)
    (matchP : ∀ i, ‖d i - root (lp i)‖ ≤ ep) (matchC : ∀ i, ‖dc i - root (lc i)‖ ≤ ec)
    (matchD : ∀ i, ‖dd i - root (ld i)‖ ≤ ec)
    (epSmall : 16 * ep ≤ 1 / s ^ 105) (ecSmall : 16 * ec ≤ 1 / s ^ 105)
    (center : |c - c₀| ≤ (1 / s ^ 105) / 4) (margin : ∀ i, 2 / s ^ 105 < |(z * root i).re - c₀|) :
    let P := V * Matrix.diagonal (fun i => if (z*d i).re < c then (1:ℂ) else 0) * V⁻¹
    let left := Fin.castLE hr
    let right := trailingRows hr
    specNorm (rangeProjector P - rangeProjector (U.submatrix id left)) ≤ 1 / s ^ 150 →
    specNorm ((Uᴴ*A*U).submatrix ((↑) : {i : Fin m // r ≤ i.val} → Fin m) left) ≤ 4 / s ^ 150 →
    specNorm (C - (Uᴴ*A*U).submatrix left left) ≤ 30 / s ^ 150 →
    specNorm (D - (Uᴴ*A*U).submatrix right right) ≤ 30 / s ^ 150 →
    (∀ i, cell (lc i) ∧ (z*root (lc i)).re < c₀) ∧
      ∀ i, cell (ld i) ∧ c₀ < (z*root (ld i)).re := by
  intro P left right angle coupling leftErr rightErr
  obtain ⟨hW,hZ,orth,full,cross⟩ := split_frames hr U A unit
  have hp : 0 < s := by linarith
  have h1 : 1 ≤ s := by linarith
  have gap : 2/s^105 ≤ 1/s^101 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show (105:ℕ) = 101+4 by decide,pow_add]
    have h4 : s ≤ s^4 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 4)
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ s^4 by linarith) (by positivity : 0 ≤ s^101)]
  have twice : 2/s^105 = 2*(1/s^105) := by ring
  have positive : 0 < 1/s^105 := by positivity
  rw [twice] at gap
  have grid (i) : ep + |c₀-c| < |(z * root i).re - c₀| := by
    have h := margin i
    rw [twice] at h
    rw [abs_sub_comm]; linarith only [epSmall,center,h,positive]
  apply rootLabels_of_computed_children root cell z hz c c₀ hV diag hcU hcD hdU hdD hW hZ orth full
    (g := 1/s^105) (by positivity) _ _ (cross.trans coupling) lp lc ld gaps matchP inside matchC
    matchD grid (by linarith only [epSmall,ecSmall,gap,positive]) _ (scheduled_resolvent_room hs hκ)
  · rwa [frame_compression,specNorm_sub_comm]
  · rwa [frame_compression,specNorm_sub_comm]
  · rwa [specNorm_sub_comm]

end NLAlib.SpectralSubdivision
