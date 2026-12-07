/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Problem
public import NLAlib.Matrix.Perturbation.UnitarySimilarity

/-!
# Stored Schur accuracy on the original input

The success event reads the two output matrices and the completion word from the actual
execution. The optional rational post-check does not enter the event. The input may
include an initial representation error or a random perturbation.

## Main results

* `NLAlib.SpectralSubdivision.isTrackedUnitarySimilar_of_level_products` bounds one level
  from rounding of its three full products, the basis error and the discarded lower blocks.
* `NLAlib.SpectralSubdivision.returnsApproxSchur_of_levels` turns per-level similarity
  and initial perturbation budgets into both errors for the actual return.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops
open scoped Matrix

variable {K : Type} {n : ℕ}

/-- A completed return storing an upper triangular factor and a nearly unitary basis
that reconstruct the original matrix to the requested tolerance in spectral norm.
[Colbrook2026, Theorem 1]. -/
def StoresApproxSchur (dec : K → ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) (m : Mem K) : Prop :=
  ∃ (Q T : Matrix (Fin n) (Fin n) (K × K)) (flag : K),
    m.readBlocks [(2, 0), (3, 0), (4, 0)] [2 * (n * n), 2 * (n * n), 1] =
      some [(EntryCodec.pair K).packFinMatrix Q, (EntryCodec.pair K).packFinMatrix T, [flag]] ∧
    dec flag = 0 ∧ (decodeMatrix dec T).IsUpperTriangular ∧
    specNorm (A - decodeMatrix dec Q * decodeMatrix dec T * (decodeMatrix dec Q)ᴴ) ≤ δ ∧
    specNorm ((decodeMatrix dec Q)ᴴ * decodeMatrix dec Q - 1) ≤ δ

/-- One tape succeeds when the actual solver completes and both error bounds hold on
its stored factors. A missing output and a fallback both fail the event. -/
def ReturnsApproxSchur [Inhabited K] (dec : K → ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ)
    (I : Interp DenseOp (CmpTst ⊕ IdxTst) K) (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    (τ : Tape K) (L c : ℕ) (x : (problem (K := K)).Input ![n, L, c]) : Prop :=
  ∃ out, schurProgram.run I R (problem (K := K)).formats τ ![n, L, c]
    (problem.initial ![n, L, c] x) = some out ∧ StoresApproxSchur dec A δ out

/-- A perturbation and accumulated backward error of at most $\delta/4$ each, and
accumulator error at most $\delta/8$, suffice for both spectral-norm bounds on the
stored factors of a normalized original input. [Colbrook2026, Section 9]. -/
theorem storesApproxSchur_of_tracked (dec : K → ℝ) {A S : Matrix (Fin n) (Fin n) ℂ}
    {Q T : Matrix (Fin n) (Fin n) (K × K)} {flag : K} {m : Mem K} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hA : specNorm A ≤ 1) (hpert : specNorm (A - S) ≤ δ / 4)
    (hread : m.readBlocks [(2, 0), (3, 0), (4, 0)] [2 * (n * n), 2 * (n * n), 1] =
      some [(EntryCodec.pair K).packFinMatrix Q, (EntryCodec.pair K).packFinMatrix T, [flag]])
    (hflag : dec flag = 0) (htri : (decodeMatrix dec T).IsUpperTriangular)
    (htrack : IsTrackedUnitarySimilar (δ / 8) (δ / 4) 1 S (decodeMatrix dec Q)
      (decodeMatrix dec T)) : StoresApproxSchur dec A δ m := by
  obtain ⟨hrec, hgram⟩ := htrack.specNorm_sub_mul_mul_conjTranspose_le (by positivity)
  have hgramBudget : 2 * (δ / 8) + (δ / 8) ^ 2 ≤ δ / 3 := by
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ1)]
  have hS : specNorm S ≤ 1 + δ / 4 := by
    calc
      _ = specNorm (A + -(A - S)) := by congr 1; abel
      _ ≤ specNorm A + specNorm (A - S) := by
        simpa only [specNorm_neg] using specNorm_add_le A (-(A - S))
      _ ≤ _ := add_le_add hA hpert
  refine ⟨Q, T, flag, hread, hflag, htri, ?_, hgram.trans (by linarith)⟩
  let F := decodeMatrix dec Q * decodeMatrix dec T * (decodeMatrix dec Q)ᴴ
  have hr : specNorm (A - F) ≤ specNorm (A - S) + specNorm (S - F) := by
    simpa using specNorm_add_le (A - S) (S - F)
  have hterm := mul_le_mul hgramBudget (show specNorm S + δ / 4 ≤ 3 / 2 by linarith)
    (by positivity : 0 ≤ specNorm S + δ / 4) (by positivity : 0 ≤ δ / 3)
  change specNorm (A - F) ≤ δ
  change specNorm (S - F) ≤ _ at hrec
  linarith


/-- The matrix left by the level truncation for a partition with the given block labels. -/
def truncateToBlocks (label : Fin n → ℕ) (S : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => if label j < label i then 0 else S i j

private theorem triangle_sub (A B C : Matrix (Fin n) (Fin n) ℂ) :
    specNorm (A - C) ≤ specNorm (A - B) + specNorm (B - C) := by
  simpa only [sub_add_sub_cancel] using specNorm_add_le (A - B) (B - C)

private theorem truncate_error (label : Fin n → ℕ) (X Y : Matrix (Fin n) (Fin n) ℂ)
    {e ρ : ℝ} (he : specNorm (X - Y) ≤ e) (hρ : specNorm (truncateToBlocks label Y - Y) ≤ ρ) :
    specNorm (truncateToBlocks label X - Y) ≤ √(n : ℝ) * e + ρ := by
  have hF : frobNorm (truncateToBlocks label X - truncateToBlocks label Y) ≤ frobNorm (X - Y) := by
    apply frobNorm_le_of_norm_apply_le
    intro i j
    by_cases h : label j < label i <;> simp [truncateToBlocks, h]
  have hXY : frobNorm (X - Y) ≤ √(n : ℝ) * e :=
    (frobNorm_le_sqrt_card_mul_specNorm _).trans (by
      simpa only [Fintype.card_fin] using mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
  exact (triangle_sub _ (truncateToBlocks label Y) _).trans
    (add_le_add ((specNorm_le_frobNorm _).trans (hF.trans hXY)) hρ)

/-- The products before truncation approximate the similarity in the specified exact
unitary basis and the update of the stored accumulator. This retains the stronger
untruncated error needed for the two child spectra. [Colbrook2026, Section 7]. -/
theorem level_product_errors {E : Type} (dec : E → ℂ)
    {u Ω b : ℝ} {μ : ℕ → ℝ} {mm : MatMulMap E} (hmul : IsMatMulErr dec u 0 Ω μ mm)
    (Q S B H : Matrix (Fin n) (Fin n) E) (hH : H.map dec = (B.map dec)ᴴ)
    (V : Matrix (Fin n) (Fin n) ℂ) (hV : HasOrthonormalCols V)
    (hB : specNorm (B.map dec - V) ≤ b) (hb : b ≤ 1)
    (hq : 0 ≤ μ n * u) (hq1 : μ n * u ≤ 1)
    (hSΩ : 8 * specNorm (S.map dec) ≤ Ω) (hQΩ : 2 * specNorm (Q.map dec) ≤ Ω) :
    let q := μ n * u
    specNorm ((mm (mm H S) B).map dec - Vᴴ * S.map dec * V) ≤
      (12 * q + 3 * b) * specNorm (S.map dec) ∧
    specNorm ((mm Q B).map dec - Q.map dec * V) ≤ specNorm (Q.map dec) * (2 * q + b) := by
  intro q
  let D := S.map dec
  let Z := B.map dec
  let W := (mm H S).map dec
  have prod (A C : Matrix (Fin n) (Fin n) E)
      (h : specNorm (A.map dec) * specNorm (C.map dec) ≤ Ω) :
      specNorm ((mm A C).map dec - A.map dec * C.map dec) ≤
        q * (specNorm (A.map dec) * specNorm (C.map dec)) := by
    rw [specNorm_sub_comm]
    simpa only [max_self, max_eq_left (mul_nonneg (specNorm_nonneg _) (specNorm_nonneg _))] using
      hmul.specNorm_mul_sub_le A C h
  have z0 : 0 ≤ specNorm D := specNorm_nonneg _
  have hz : specNorm Z ≤ 2 := by
    have hh := specNorm_add_le (Z - V) V
    rw [sub_add_cancel] at hh
    exact hh.trans ((add_le_add hB hV.specNorm_le_one).trans (by linarith))
  have hh : specNorm (H.map dec) ≤ 2 := by rwa [hH, specNorm_conjTranspose]
  have hs := mul_le_mul_of_nonneg_right hh z0
  have hW := prod H S (hs.trans (by linarith))
  have heW : specNorm (W - H.map dec * D) ≤ q * (2 * specNorm D) :=
    hW.trans (mul_le_mul_of_nonneg_left hs hq)
  have hWn : specNorm W ≤ 4 * specNorm D := by
    have hn := specNorm_add_le (W - H.map dec * D) (H.map dec * D)
    rw [sub_add_cancel] at hn
    exact hn.trans ((add_le_add heW ((specNorm_mul_le _ _).trans hs)).trans (by
      linarith [mul_le_mul_of_nonneg_right hq1 (show 0 ≤ 2 * specNorm D by positivity)]))
  have heV : specNorm (W - Vᴴ * D) ≤ (2 * q + b) * specNorm D := by
    have hd : specNorm (H.map dec * D - Vᴴ * D) ≤ b * specNorm D := by
      rw [← Matrix.sub_mul, hH, ← Matrix.conjTranspose_sub]
      exact (specNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((specNorm_conjTranspose _).le.trans hB) z0)
    exact (triangle_sub _ (H.map dec * D) _).trans ((add_le_add heW hd).trans_eq (by ring))
  have hwb : specNorm W * specNorm Z ≤ 8 * specNorm D :=
    (mul_le_mul hWn hz (specNorm_nonneg _) (by positivity)).trans_eq (by ring)
  have hS' := (prod (mm H S) B (hwb.trans hSΩ)).trans (mul_le_mul_of_nonneg_left hwb hq)
  have hVn : specNorm (Vᴴ * D) = specNorm D := by
    rw [← specNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hV.specNorm_mul_right, specNorm_conjTranspose]
  have hrel : specNorm (W * Z - Vᴴ * D * V) ≤
      (4 * q + 3 * b) * specNorm D := by
    have h1 : specNorm (W * Z - Vᴴ * D * Z) ≤ ((2 * q + b) * specNorm D) * 2 := by
      rw [← Matrix.sub_mul]
      exact (specNorm_mul_le _ _).trans (mul_le_mul heV hz (specNorm_nonneg _)
        ((specNorm_nonneg _).trans heV))
    have h2 : specNorm (Vᴴ * D * Z - Vᴴ * D * V) ≤ specNorm D * b := by
      rw [← Matrix.mul_sub]
      exact (specNorm_mul_le _ _).trans (mul_le_mul hVn.le hB (specNorm_nonneg _) z0)
    exact (triangle_sub _ (Vᴴ * D * Z) _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hraw := (triangle_sub ((mm (mm H S) B).map dec) (W * Z) (Vᴴ * D * V)).trans
    ((add_le_add hS' hrel).trans_eq (show _ = (12 * q + 3 * b) * specNorm D by ring))
  refine ⟨hraw, ?_⟩
  have hQ := mul_le_mul_of_nonneg_left hz (specNorm_nonneg (Q.map dec))
  have hm := (prod Q B (hQ.trans (by linarith))).trans (mul_le_mul_of_nonneg_left hQ hq)
  have hd : specNorm (Q.map dec * Z - Q.map dec * V) ≤ specNorm (Q.map dec) * b := by
    rw [← Matrix.mul_sub]
    exact (specNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hB (specNorm_nonneg _))
  exact (triangle_sub _ (Q.map dec * Z) _).trans ((add_le_add hm hd).trans_eq (by ring))

/-- Restriction to a single computed child keeps every entry in that child. Its
compression error is bounded by the untruncated product error, including the
diagonal blocks of an empty-side cut. -/
theorem child_compression_error {m : ℕ} (label : Fin n → ℕ) (row : Fin m ↪ Fin n)
    (same : ∀ i j, label (row i) = label (row j)) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    specNorm ((truncateToBlocks label X).submatrix row row - Y.submatrix row row) ≤
      specNorm (X - Y) := by
  have he : (truncateToBlocks label X).submatrix row row = X.submatrix row row := by
    ext i j : 1
    simp [Matrix.submatrix_apply, truncateToBlocks, same i j]
  rw [he]
  exact specNorm_submatrix_le (X - Y) row.injective row.injective

/-- **Backward error of one full subdivision level.** Let the stored block basis be within
$b\le1$ of a unitary, and write $q=\mu(n)u\le1$ for the multiplication error factor.
If the strict lower blocks of the ideal transformed matrix together have norm at most
$\rho$, the three stored products and truncation give an exactly block-triangular matrix
and a tracked similarity step. Its basis error factor is $2q+b$ and its absolute backward
error is at most $\sqrt n(12q+3b)\|S\|_2+\rho$. This includes the couplings between
distinct parent blocks. [Colbrook2026, Section 7]. -/
theorem isTrackedUnitarySimilar_of_level_products {E : Type} (dec : E → ℂ)
    {u Ω b ρ : ℝ} {μ : ℕ → ℝ} {mm : MatMulMap E} (hmul : IsMatMulErr dec u 0 Ω μ mm)
    (Q S B H : Matrix (Fin n) (Fin n) E) (hH : H.map dec = (B.map dec)ᴴ)
    (V : Matrix (Fin n) (Fin n) ℂ) (hV : HasOrthonormalCols V)
    (hB : specNorm (B.map dec - V) ≤ b) (hb : b ≤ 1)
    (hq : 0 ≤ μ n * u) (hq1 : μ n * u ≤ 1)
    (hSΩ : 8 * specNorm (S.map dec) ≤ Ω) (hQΩ : 2 * specNorm (Q.map dec) ≤ Ω)
    (label : Fin n → ℕ)
    (hdrop : specNorm (truncateToBlocks label (Vᴴ * S.map dec * V) - Vᴴ * S.map dec * V) ≤ ρ) :
    let q := μ n * u
    let S' := truncateToBlocks label ((mm (mm H S) B).map dec)
    S'.BlockTriangular label ∧ IsTrackedUnitarySimilar (2 * q + b)
      (√(n : ℝ) * ((12 * q + 3 * b) * specNorm (S.map dec)) + ρ)
      (Q.map dec) (S.map dec) ((mm Q B).map dec) S' := by
  intro q S'
  obtain ⟨hraw,hacc⟩ := level_product_errors dec hmul Q S B H hH V hV hB hb hq hq1 hSΩ hQΩ
  exact ⟨fun i j hij => if_pos hij, V,
    IsPerturbedUnitarySimilarBy.of_specNorm_sub_le hV (truncate_error label _ _ hraw hdrop),
    hacc.trans_eq (mul_comm _ _)⟩

/-- Accumulator errors grow by at most twice the per-level error as long as the total
budget is at most one. Backward errors add over the levels. [Colbrook2026, Section 7]. -/
private theorem isTrackedUnitarySimilar_of_levels {L : ℕ} {a t : ℝ} (ha : 0 ≤ a)
    (hcap : 2 * L * a ≤ 1) (U S : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hlevel : ∀ j < L, IsTrackedUnitarySimilar a t (U j) (S j) (U (j + 1)) (S (j + 1))) :
    IsTrackedUnitarySimilar (2 * L * a) (L * t) (U 0) (S 0) (U L) (S L) := by
  have hprefix (j : ℕ) (hj : j ≤ L) :
      IsTrackedUnitarySimilar (2 * j * a) (j * t) (U 0) (S 0) (U j) (S j) := by
    induction j with
    | zero => simpa using IsTrackedUnitarySimilar.refl (U 0) (S 0)
    | succ j ih =>
      have hprev := ih (Nat.le_of_succ_le hj)
      have hstep := IsTrackedUnitarySimilar.trans ha hprev (hlevel j hj)
      have hsmall : 2 * (j : ℝ) * a ≤ 1 := by
        apply le_trans _ hcap
        gcongr
        exact Nat.le_of_succ_le hj
      apply hstep.mono
      · push_cast
        nlinarith only [mul_le_mul_of_nonneg_right hsmall ha]
      · push_cast
        linarith
  exact hprefix L le_rfl

/-- For a completed native execution, it suffices to budget the basis and backward
errors at each visited level. The input perturbation uses a separate quarter of the
tolerance. This implication uses the stored factors and no acceptance test.
[Colbrook2026, Section 9]. -/
theorem returnsApproxSchur_of_levels [Inhabited K] (dec : K → ℝ)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)}
    {τ : Tape K} {L c : ℕ} {x : (problem (K := K)).Input ![n, L, c]} {out : Mem K}
    {A : Matrix (Fin n) (Fin n) ℂ} {δ a t : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hA : specNorm A ≤ 1) (hr : schurProgram.run I R (problem (K := K)).formats τ ![n, L, c]
      (problem.initial ![n, L, c] x) = some out)
    (U S : ℕ → Matrix (Fin n) (Fin n) ℂ) {d : ℕ} (hU : U 0 = 1)
    (hpert : specNorm (A - S 0) ≤ δ / 4) (ha : 0 ≤ a) (hbud : 2 * d * a ≤ δ / 8)
    (ht : d * t ≤ δ / 4)
    (hlevel : ∀ j < d, IsTrackedUnitarySimilar a t (U j) (S j) (U (j + 1)) (S (j + 1)))
    {Q T : Matrix (Fin n) (Fin n) (K × K)} {flag : K} (hQ : U d = decodeMatrix dec Q)
    (hT : S d = decodeMatrix dec T) (htri : (S d).IsUpperTriangular) (hflag : dec flag = 0)
    (hread : out.readBlocks [(2, 0), (3, 0), (4, 0)] [2 * (n * n), 2 * (n * n), 1] =
      some [(EntryCodec.pair K).packFinMatrix Q, (EntryCodec.pair K).packFinMatrix T, [flag]]) :
    ReturnsApproxSchur dec A δ I R τ L c x := by
  have track := (isTrackedUnitarySimilar_of_levels ha (hbud.trans (by linarith)) U S hlevel).mono
    hbud ht
  rw [hU, hQ, hT] at track
  exact ⟨out, hr, storesApproxSchur_of_tracked dec hδ hδ1 hA hpert hread hflag (hT ▸ htri) track⟩

end NLAlib.SpectralSubdivision
