/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.BlockSpectrum
public import NLAlib.Eigensolvers.SpectralSubdivision.Newton

/-!
# Root labels of the two computed children of a cut

A horizontal or vertical cut is an isometry of the complex plane followed by a real
translation. Its two computed diagonal blocks inherit the selected parent labels even
when neither the compressed matrices nor their eigenvalues are exactly represented.

## Main results

* `NLAlib.SpectralSubdivision.rootLabels_of_computed_children` puts the independently
  matched root labels of both computed children in their assigned half of the parent cell.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open scoped Matrix

variable {n k l : Type*} [Fintype n] [Fintype k] [Fintype l]
  [DecidableEq n] [DecidableEq k] [DecidableEq l]

/-- Expressing a block relative to a cut preserves its eigenbasis. -/
theorem cut_eigenbasis {A V : Matrix n n ℂ} {d : n → ℂ} (h : A * V = V * Matrix.diagonal d)
    (z c : ℂ) : (z • A - c • 1) * V = V * Matrix.diagonal (fun i => z * d i - c) := by
  have hd : Matrix.diagonal (fun i => z * d i - c) = z • Matrix.diagonal d - c • 1 := by
    ext i j : 1
    by_cases hij : i = j <;> simp [hij]
  rw [hd, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, h,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]

omit [Fintype k] in
private theorem cut_compression {A : Matrix n n ℂ} {W : Matrix n k ℂ}
    (ho : HasOrthonormalCols W) (C : Matrix k k ℂ) (z c : ℂ) :
    Wᴴ * (z • A - c • 1) * W - (z • C - c • 1) = z • (Wᴴ * A * W - C) := by
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.smul_mul, hasOrthonormalCols_iff.mp ho, smul_sub]
  abel

omit [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] in
private theorem cut_coupling {A : Matrix n n ℂ} {W : Matrix n k ℂ} {Z : Matrix n l ℂ}
    (h : Zᴴ * W = 0) (z c : ℂ) : Zᴴ * (z • A - c • 1) * W = z • (Zᴴ * A * W) := by
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.smul_mul, h, smul_zero, sub_zero]

private theorem labels_in_oriented_child {ι κ η : Type*} (root : ι → ℂ) (d : κ → ℂ)
    (child : η → ℂ) (lp : κ → ι) (label : η → ι) (cell : ι → Prop) (side : Bool)
    (z : ℂ) (hz : ‖z‖ = 1) (c c₀ : ℝ) {gap g ep ec : ℝ}
    (hgap : ∀ i j, i ≠ j → gap ≤ ‖root i - root j‖)
    (hparent : ∀ i, ‖d i - root (lp i)‖ ≤ ep) (hcell : ∀ i, cell (lp i))
    (hclose : ∀ i, ‖child i - root (label i)‖ ≤ ec)
    (hgrid : ∀ i, ep + |c₀ - c| < |(z * root i).re - c₀|) (hsmall : ep + g + ec ≤ gap) :
    let f := fun x : ℂ => z * x - (c : ℂ)
    (∀ j, ∃ i, (if side then (f (d i)).re < 0 else 0 ≤ (f (d i)).re) ∧
      ‖f (d i) - f (child j)‖ < g) →
      ∀ j, cell (label j) ∧ (if side then (z * root (label j)).re < c₀
        else c₀ < (z * root (label j)).re) := by
  intro f hh
  have normF (x y : ℂ) : ‖f x - f y‖ = ‖x-y‖ := by
    rw [show f x - f y = z * (x-y) by dsimp [f]; ring, norm_mul, hz, one_mul]
  have h := rootLabels_in_child_cell (parent := f ∘ d) (child := f ∘ child) (d := f ∘ root)
    lp label cell (ep := ep) (ec := ec) (a := g) (g := gap) (c := c₀ - c)
    (by simpa only [Function.comp_apply,normF] using hgap)
    (by simpa only [Function.comp_apply,normF] using hparent)
    (by simpa only [Function.comp_apply,normF] using hclose) hcell
    (by simpa only [Function.comp_apply,f,Complex.sub_re,Complex.ofReal_re,
      sub_sub_sub_cancel_right] using hgrid) hsmall side hh
  simpa only [Function.comp_apply, f, Complex.sub_re, Complex.ofReal_re, sub_lt_sub_iff_right]
    using h

/-- Across one approximate cut, match the spectra of the old parent and both new
diagonal blocks independently to the separated regularized input. Every new root label
then belongs to the old cell and lies on the correct side of the ideal line. The
coordinate multiplier is $1$ for a vertical cut and $-i$ for a horizontal cut.
The two child error bounds concern their computed, unshifted matrices.
[Colbrook2026, Section 8]. -/
theorem rootLabels_of_computed_children {ι : Type*} (root : ι → ℂ) (cell : ι → Prop)
    (z : ℂ) (hz : ‖z‖ = 1) (c c₀ : ℝ) {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hA : A * V = V * Matrix.diagonal d)
    {C VC : Matrix k k ℂ} {dc : k → ℂ} (hVC : IsUnit VC) (hC : C * VC = VC * Matrix.diagonal dc)
    {D VD : Matrix l l ℂ} {dd : l → ℂ} (hVD : IsUnit VD) (hD : D * VD = VD * Matrix.diagonal dd)
    {W : Matrix n k ℂ} {Z : Matrix n l ℂ} (hW : HasOrthonormalCols W) (hZ : HasOrthonormalCols Z)
    (hZW : Zᴴ * W = 0) (hframe : W * Wᴴ + Z * Zᴴ = 1)
    {g a σ τ gap ep ec : ℝ} (hg : 0 < g)
    (hc : specNorm (Wᴴ * A * W - C) ≤ σ) (hd : specNorm (Zᴴ * A * Z - D) ≤ σ)
    (hcpl : specNorm (Zᴴ * A * W) ≤ τ)
    (lp : n → ι) (lc : k → ι) (ld : l → ι)
    (hgap : ∀ i j, i ≠ j → gap ≤ ‖root i - root j‖)
    (hparent : ∀ i, ‖d i - root (lp i)‖ ≤ ep) (hcell : ∀ i, cell (lp i))
    (hleft : ∀ i, ‖dc i - root (lc i)‖ ≤ ec) (hright : ∀ i, ‖dd i - root (ld i)‖ ≤ ec)
    (hgrid : ∀ i, ep + |c₀ - c| < |(z * root i).re - c₀|) (hsmall : ep + g + ec ≤ gap) :
    let P := V * Matrix.diagonal (fun i => if (z * d i).re < c then (1 : ℂ) else 0) * V⁻¹
    specNorm (rangeProjector W - rangeProjector P) ≤ a →
    pseudoConditionNumber V / g * (σ + τ) + (1 + pseudoConditionNumber V) * a < 1 →
    (∀ j, cell (lc j) ∧ (z * root (lc j)).re < c₀) ∧
    (∀ j, cell (ld j) ∧ c₀ < (z * root (ld j)).re) := by
  intro P ha hs
  let f := fun x : ℂ => z * x - (c : ℂ)
  have hsel : (fun i => if (f (d i)).re < 0 then (1 : ℂ) else 0) =
      (fun i => if (z * d i).re < c then 1 else 0) := by
    simp only [f,Complex.sub_re,Complex.ofReal_re,sub_neg]
  have hnear := child_spectra_near_parent_of_separated_cut hV (cut_eigenbasis hA z c) hg hW hZ hZW
    hframe (z • C - (c : ℂ) • 1) (z • D - (c : ℂ) • 1)
    (by simpa only [cut_compression hW, specNorm_smul, hz, one_mul] using hc)
    (by simpa only [cut_compression hZ, specNorm_smul, hz, one_mul] using hd)
    (by simpa only [cut_coupling hZW, specNorm_smul, hz, one_mul] using hcpl)
    (by rw [hsel]; exact ha) hs
  have hcm (j : k) : f (dc j) ∈ spectrum ℂ (z • C - (c : ℂ) • 1) :=
    mem_spectrum_of_mul_eq_mul_diagonal hVC (cut_eigenbasis hC z c) j
  have hdm (j : l) : f (dd j) ∈ spectrum ℂ (z • D - (c : ℂ) • 1) :=
    mem_spectrum_of_mul_eq_mul_diagonal hVD (cut_eigenbasis hD z c) j
  constructor
  · have hh (j : k) : ∃ i, (f (d i)).re < 0 ∧ ‖f (d i) - f (dc j)‖ < g :=
      hnear.1 (f (dc j)) (hcm j)
    exact labels_in_oriented_child root d dc lp lc cell true z hz c c₀ hgap hparent hcell hleft
      hgrid hsmall hh
  · have hh (j : l) : ∃ i, 0 ≤ (f (d i)).re ∧ ‖f (d i) - f (dd j)‖ < g :=
      hnear.2 (f (dd j)) (hdm j)
    exact labels_in_oriented_child root d dd lp ld cell false z hz c c₀ hgap hparent hcell hright
      hgrid hsmall hh

omit [DecidableEq n] [DecidableEq k] [DecidableEq l] in
/-- The children contain exactly the parent roots on their respective sides. In
particular the size of each successful child is determined by the regularized
spectrum and the grid, even though the computed basis uses a fresh random sketch.
The result includes zero-dimensional children. -/
theorem child_labels_partition_parent {ι : Type*} (lp : n ↪ ι) (lc : k ↪ ι) (ld : l ↪ ι)
    (left : ι → Prop) (hcard : Fintype.card k + Fintype.card l = Fintype.card n)
    (hc : ∀ j, lc j ∈ Set.range lp ∧ left (lc j))
    (hd : ∀ j, ld j ∈ Set.range lp ∧ ¬left (ld j)) :
    Set.range lc = {i ∈ Set.range lp | left i} ∧
      Set.range ld = {i ∈ Set.range lp | ¬left i} := by
  classical
  let f : k ⊕ l → Set.range lp :=
    Sum.elim (fun i => ⟨lc i, (hc i).1⟩) (fun j => ⟨ld j, (hd j).1⟩)
  have inj : Function.Injective f := by
    intro i j h
    have v := congrArg Subtype.val h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (lc.injective v)
      | inr j =>
        change lc i = ld j at v
        exact False.elim ((hd j).2 (v ▸ (hc i).2))
    | inr i =>
      cases j with
      | inl j =>
        change ld i = lc j at v
        exact False.elim ((hd i).2 (v.symm ▸ (hc j).2))
      | inr j => exact congrArg Sum.inr (ld.injective v)
  have card : Fintype.card (k ⊕ l) = Fintype.card (Set.range lp) := by
    rw [Fintype.card_sum,hcard]
    exact Fintype.card_congr (Equiv.ofInjective lp lp.injective)
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩).surjective
  constructor
  · ext x; constructor
    · rintro ⟨i,rfl⟩; exact hc i
    · rintro ⟨hmem,hside⟩
      obtain ⟨i,hi⟩ := onto ⟨x,hmem⟩
      have v := congrArg Subtype.val hi
      cases i with
      | inl i => exact ⟨i,v⟩
      | inr i =>
        change ld i = x at v
        exact False.elim ((hd i).2 (v.symm ▸ hside))
  · ext x; constructor
    · rintro ⟨i,rfl⟩; exact hd i
    · rintro ⟨hmem,hside⟩
      obtain ⟨i,hi⟩ := onto ⟨x,hmem⟩
      have v := congrArg Subtype.val hi
      cases i with
      | inl i =>
        change lc i = x at v
        exact False.elim (hside (v ▸ (hc i).2))
      | inr i => exact ⟨i,v⟩

end NLAlib.SpectralSubdivision
