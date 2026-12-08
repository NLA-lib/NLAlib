/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.QRIteration.DeflationPerturbed

/-!
# Spectral labels of diagonal blocks in spectral subdivision

At a completed subdivision level the full block triangular matrix is unitarily similar to
the regularized input plus one accumulated error. Comparing to this same input at every depth
controls both the conditioning of each current block and its displacement from the original
grid. The change of coordinates may depend on every previous cut.

## Main results

* `NLAlib.SpectralSubdivision.exists_subBlock_eigenbasis_and_labels` bounds the eigenvector
  condition number of a diagonal block and matches its eigenvalues to distinct input labels.
* `NLAlib.SpectralSubdivision.order_le_one_of_labels_in_cell` gives the terminal block size
  from the grid widths and input gap.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open scoped Matrix

/-- Suppose a full matrix at a subdivision level has total backward error at most $e$ with
respect to the regularized input of order $N$. If that input has an eigenbasis of condition
at most $K$ and eigenvalue gap at least $g$, and $e\le g/(16NK)$, every diagonal block has
an eigenbasis of condition at most $2K$. Its eigenvalues match distinct regularized input
eigenvalues to within $Ke$. [Colbrook2026, Lemmas 7 and 8]. -/
theorem exists_subBlock_eigenbasis_and_labels {n : ℕ}
    {A S V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {d : Fin (n + 1) → ℂ}
    {e K g : ℝ} (hAS : IsPerturbedUnitarySimilar A S e) (hV : IsUnit V)
    (hAV : A * V = V * Matrix.diagonal d) (hK : pseudoConditionNumber V ≤ K)
    (hg : 0 < g) (hgap : ∀ i j, i ≠ j → g ≤ ‖d i - d j‖)
    (he : e ≤ g / (16 * (n + 1) * K))
    {blocks : List (ℕ × ℕ)} (hpart : IsRangePartition (n + 1) blocks)
    (htri : S.BlockTriangular (rangeLabel blocks)) {r : ℕ × ℕ} (hr : r ∈ blocks) :
    ∃ (W : Matrix (Fin r.2) (Fin r.2) ℂ) (dr : Fin r.2 → ℂ) (label : Fin r.2 ↪ Fin (n + 1)),
      IsUnit W ∧ subBlock S r * W = W * Matrix.diagonal dr ∧ pseudoConditionNumber W ≤ 2 * K ∧
        ∀ i, ‖dr i - d (label i)‖ ≤ K * e := by
  obtain ⟨U, E, hU, hE, hS⟩ := hAS
  obtain ⟨Z, μ, hZ, hZμ, hμ, hκ, hmatch⟩ :=
    exists_pseudoConditionNumber_add_le_and_norm_sub_le hV hAV hK hg hgap (hE.trans he)
  have hUstar : HasOrthonormalCols Uᴴ := by
    rw [hasOrthonormalCols_iff, Matrix.conjTranspose_conjTranspose, hU.mul_conjTranspose_self]
  have hu : IsUnit Uᴴ := ⟨⟨Uᴴ, U, hU.conjTranspose_mul_self, hU.mul_conjTranspose_self⟩, rfl⟩
  have hdiag : S * (Uᴴ * Z) = (Uᴴ * Z) * Matrix.diagonal μ := by
    rw [hS, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU.mul_conjTranspose_self, Matrix.one_mul,
      Matrix.mul_assoc Uᴴ, hZμ, Matrix.mul_assoc]
  obtain ⟨W, dr, hW, hWd, hWκ⟩ := htri.exists_pseudoConditionNumber_subBlock_le hpart
    (hu.mul hZ) hdiag hr
  have hfull := isEigenvalueListing_of_mul_eq_mul_diagonal
    ((Matrix.isUnit_iff_isUnit_det _).mp (hu.mul hZ)) hdiag
  have hblock := isEigenvalueListing_of_mul_eq_mul_diagonal
    ((Matrix.isUnit_iff_isUnit_det _).mp hW) hWd
  obtain ⟨f, hf, ha⟩ := hblock.exists_injective_eq_comp_of_charpoly_dvd hfull
    (htri.charpoly_subBlock_dvd hpart hr) hμ
  rw [hUstar.pseudoConditionNumber_mul_left] at hWκ
  refine ⟨W, dr, ⟨f, hf⟩, hW, hWd, hWκ.trans hκ, fun i => ?_⟩
  rw [ha i]
  exact (norm_sub_le_of_matching hV hAV hK hg hgap (hE.trans he) hZ hZμ hmatch (f i)).trans
    (mul_le_mul_of_nonneg_left hE ((pseudoConditionNumber_nonneg _).trans hK))

/-- Independently matching a child eigenvalue and a nearby parent eigenvalue to the
regularized input gives the same root label when the three errors sum to less than
the root gap. [Colbrook2026, Section 8]. -/
theorem rootLabel_eq_of_near_parent {ι : Type*} (d : ι → ℂ) {i j : ι} {x y : ℂ}
    {g ep ec a : ℝ} (hgap : ∀ i j, i ≠ j → g ≤ ‖d i - d j‖)
    (hp : ‖x - d i‖ ≤ ep) (hc : ‖y - d j‖ ≤ ec) (hnear : ‖x - y‖ < a)
    (hsmall : ep + a + ec ≤ g) : i = j := by
  by_contra hne
  have hxy := dist_triangle (d i) x (d j)
  have hy := dist_triangle x y (d j)
  rw [dist_comm (d i) x] at hxy
  simp only [dist_eq_norm] at hxy hy
  linarith [hgap i j hne]

/-- When refining a cell, each computed child inherits its parent's root labels and
places them on the correct side of the ideal cut. Coordinates are measured after
shifting the stored line to zero and rotating a horizontal cut to the real axis.
The signed displacement of the ideal line in these coordinates is `c`.
[Colbrook2026, Section 8]. -/
theorem rootLabels_in_child_cell {ι κ η : Type*} {d : ι → ℂ} {parent : κ → ℂ}
    {child : η → ℂ} (lp : κ → ι) (lc : η → ι) (cell : ι → Prop)
    {g ep ec a c : ℝ} (hgap : ∀ i j, i ≠ j → g ≤ ‖d i - d j‖)
    (hparent : ∀ i, ‖parent i - d (lp i)‖ ≤ ep) (hchild : ∀ j, ‖child j - d (lc j)‖ ≤ ec)
    (hcell : ∀ i, cell (lp i)) (hgrid : ∀ i, ep + |c| < |(d i).re - c|)
    (hsmall : ep + a + ec ≤ g) (left : Bool)
    (hnear : ∀ j, ∃ i, (if left then (parent i).re < 0 else 0 ≤ (parent i).re) ∧
      ‖parent i - child j‖ < a) :
    ∀ j, cell (lc j) ∧ (if left then (d (lc j)).re < c else c < (d (lc j)).re) := by
  intro j
  obtain ⟨i, hside, hi⟩ := hnear j
  have heq := rootLabel_eq_of_near_parent d hgap (hparent i) (hchild j) hi hsmall
  rw [← heq]
  refine ⟨hcell i, ?_⟩
  have hre := (Complex.abs_re_le_norm (parent i - d (lp i))).trans (hparent i)
  rw [Complex.sub_re, abs_le] at hre
  have hg := hgrid (lp i)
  cases left <;> simp only [Bool.false_eq_true, if_false, if_true] at hside ⊢
  · by_contra! h
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hg
    linarith [le_abs_self c]
  · by_contra! h
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hg
    linarith [neg_le_abs c]

/-- A terminal cell of coordinate widths $w_x,w_y$ can contain at most one distinct
root label if $w_x^2+w_y^2<g^2$ and the labels have gap $g>0$.
[Colbrook2026, Section 8]. -/
theorem order_le_one_of_labels_in_cell {m n : ℕ} {d : Fin n → ℂ} {g wx wy : ℝ}
    (hg : 0 < g) (hgap : ∀ i j, i ≠ j → g ≤ ‖d i - d j‖) (label : Fin m ↪ Fin n)
    (hx : ∀ i j, |(d (label i)).re - (d (label j)).re| ≤ wx)
    (hy : ∀ i j, |(d (label i)).im - (d (label j)).im| ≤ wy)
    (hdiam : wx ^ 2 + wy ^ 2 < g ^ 2) : m ≤ 1 := by
  by_contra h
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by intro he; have := congrArg Fin.val he; simp [i, j] at this
  have hn := pow_le_pow_left₀ hg.le (hgap _ _ (label.injective.ne hij)) 2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hn
  have hxr := pow_le_pow_left₀ (abs_nonneg _) (hx i j) 2
  have hyr := pow_le_pow_left₀ (abs_nonneg _) (hy i j) 2
  rw [sq_abs] at hxr hyr
  nlinarith only [hn, hxr, hyr, hdiam]

end NLAlib.SpectralSubdivision
