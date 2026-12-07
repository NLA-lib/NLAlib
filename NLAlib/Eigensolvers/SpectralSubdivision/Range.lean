/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Basic.OrthonormalBasis
public import NLAlib.Matrix.FinitePrecision.SpectralBisection.Split
public import NLAlib.Matrix.Perturbation.Continuity
public import NLAlib.Matrix.Perturbation.Pseudoinverse
public import NLAlib.Ops.Catalog.Random
public import NLAlib.Ops.Logic.EntryLayout
public import NLAlib.RandomMatrix.Gaussian.Complex.LeastSingularValue
public import NLAlib.RandomMatrix.Gaussian.Tape

/-!
# Gaussian range sampling at a complex spectral cut

The negative-half-plane projector can be oblique. Its row space still supplies an orthonormal
compression on which left multiplication by the projector is the identity. This controls the
smallest singular value presented to the range QR in a split.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_singularValues_mul_le_le_of_hasLaw_complexGaussianMatrix`
  bounds the probability of a poorly conditioned sketch of the projector.
* `NLAlib.SpectralSubdivision.measureReal_specNorm_sub_rangeProjector_gt_le_of_isIdempotentElem`
  controls the leading subspace and the lower-left block of the similarity in the stored QR
  basis on a visit determined by the tape prefix.
* `NLAlib.SpectralSubdivision.measureReal_exists_bad_adaptive_sketch_le` budgets all reached
  sketch visits, including data-dependent sizes, projectors and tape positions.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem exists_frame_conjTranspose_mul_eq {m r : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsIdempotentElem P) (hr : P.rank = r) :
    ∃ V : Matrix (Fin m) (Fin r) ℂ, HasOrthonormalCols V ∧ Vᴴ * P = Vᴴ := by
  obtain ⟨V, hV, he⟩ := exists_hasOrthonormalCols_range_eq (p := Fin r) Pᴴ
    ((Fintype.card_fin r).trans (hr.symm.trans (Matrix.rank_conjTranspose P).symm))
  obtain ⟨C, hC⟩ := range_le_iff_exists_mul.mp he.le
  refine ⟨V, hV, ?_⟩
  rw [hC, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, hP.eq]

/-- **Range sampling for an oblique spectral projector.** For a rank $r=k+1$ projector
and a standard complex Gaussian sketch with $r$ columns, the probability that the smallest
singular value of the sketched projector is at most $x$ is bounded by $e r x^2$.
[Colbrook2026, Section 6], using the complex Gaussian bound of [Shah2024, Lemma 3.1]. -/
theorem measureReal_singularValues_mul_le_le_of_hasLaw_complexGaussianMatrix {m r k : ℕ}
    {P : Matrix (Fin m) (Fin m) ℂ} (hP : IsIdempotentElem P) (hr : P.rank = r)
    {G : Ω → Matrix (Fin m) (Fin r) ℂ}
    (hG : HasLaw G (complexGaussianMatrix (Fin m) (Fin r)) μ)
    (hk : k + 1 = r) {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | singularValues (P * G ω) k ≤ x} ≤ Real.exp 1 * r * x ^ 2 := by
  obtain ⟨V, hV, hfix⟩ := exists_frame_conjTranspose_mul_eq hP hr
  have hlaw := hasLaw_conjTranspose_mul_of_hasLaw_complexGaussianMatrix hG hV
  have htail := measureReal_singularValues_le_le_exp_one_mul_of_hasLaw_complexGaussianMatrix
    hlaw (by simpa using hk : k + 1 = Fintype.card (Fin r)) hx
  simp only [Fintype.card_fin] at htail
  refine (measureReal_mono ?_).trans htail
  intro ω h
  change singularValues (Vᴴ * G ω) k ≤ x
  rw [← hfix, Matrix.mul_assoc]
  exact (singularValues_mul_le_specNorm_mul _ _ _).trans
    ((mul_le_of_le_one_left (singularValues_nonneg _ _)
      (by rw [specNorm_conjTranspose]; exact hV.specNorm_le_one)).trans h)

private theorem projector_eq_of_full_rank_product {m n r : ℕ}
    (P : Matrix (Fin m) (Fin n) ℂ) (G : Matrix (Fin n) (Fin r) ℂ)
    (h : (P * G).rank = P.rank) : rangeProjector (P * G) = rangeProjector P :=
  rangeProjector_inj.mpr
    (Submodule.eq_of_le_of_finrank_eq (range_le_iff_exists_mul.mpr ⟨G, rfl⟩) h)

private theorem mul_upper_eq_leading {m r : ℕ} (hr : r ≤ m)
    (Q : Matrix (Fin m) (Fin m) ℂ) {R : Matrix (Fin m) (Fin r) ℂ} (hR : IsUpperTrapezoidal R) :
    Q * R = Q.submatrix id (Fin.castLE hr) * R.submatrix (Fin.castLE hr) id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  symm
  refine Fintype.sum_of_injective (Fin.castLE hr) (Fin.castLE_injective hr) _ _ ?_ fun _ => rfl
  intro k hk
  have hkr : r ≤ (k : ℕ) := by
    by_contra h
    exact hk ⟨⟨k, by omega⟩, rfl⟩
  rw [hR.apply_eq_zero_of_le hkr, mul_zero]

/-- If the QR factors reproduce the ideal sketched projector to error $b$, and its
smallest singular value exceeds $s>b$, the first $r$ columns of the returned basis
span a space whose orthogonal projector differs from the target by at most $b/s$.
The target projector itself can be oblique. [StewartSun1990, Section III.3]. -/
theorem specNorm_sub_rangeProjector_leading_le {m r k : ℕ} (hr : r ≤ m) (hk : k + 1 = r)
    {P Q : Matrix (Fin m) (Fin m) ℂ} {G R : Matrix (Fin m) (Fin r) ℂ}
    (hrank : P.rank = r) (hR : IsUpperTrapezoidal R) {s b : ℝ}
    (hs : s < singularValues (P * G) k) (hb : specNorm (P * G - Q * R) ≤ b) (hbs : b < s) :
    specNorm (rangeProjector P - rangeProjector (Q.submatrix id (Fin.castLE hr))) ≤ b / s := by
  have hb0 := (specNorm_nonneg _).trans hb
  have hs0 := hb0.trans_lt hbs
  have hsig := (abs_le.mp (abs_singularValues_sub_le_specNorm (P * G) (Q * R) k)).2.trans hb
  have full (Y : Matrix (Fin m) (Fin r) ℂ) (hy : 0 < singularValues Y k) : Y.rank = r := by
    have h1 := (singularValues_pos_iff Y).mp hy
    have h2 := Y.rank_le_width
    omega
  have hPG := full _ (hs0.trans hs)
  have hQR := full (Q * R) (by linarith)
  have hlead := mul_upper_eq_leading hr Q hR
  have hQr : (Q.submatrix id (Fin.castLE hr)).rank = r := by
    have h1 := Matrix.rank_mul_le_left (Q.submatrix id (Fin.castLE hr))
      (R.submatrix (Fin.castLE hr) id)
    rw [← hlead, hQR] at h1
    exact le_antisymm (Q.submatrix id (Fin.castLE hr)).rank_le_width h1
  have hspace : rangeProjector (Q * R) = rangeProjector (Q.submatrix id (Fin.castLE hr)) := by
    rw [hlead]
    apply projector_eq_of_full_rank_product
    rwa [← hlead, hQr]
  rw [← hspace, ← projector_eq_of_full_rank_product P G (hPG.trans hrank.symm)]
  refine (specNorm_rangeProjector_sub_rangeProjector_le (hPG.trans hQR.symm)).trans ?_
  rw [specNorm_sub_comm (Q * R), div_eq_inv_mul]
  apply mul_le_mul _ hb (specNorm_nonneg _) (inv_nonneg.mpr hs0.le)
  refine (min_le_left _ _).trans ?_
  rw [specNorm_pinv _ (hk.trans hPG.symm)]
  exact inv_anti₀ hs0 hs.le

/-- Leakage out of the computed subspace in one cut. If $D$ commutes with the target
projector $P$ and the range projector of the leading basis $Y$ is within $a$ of the
orthogonal projector onto the range of $P$, its lower-left coupling has norm at most
$2a\|D\|_2$ in orthogonal coordinates. [Colbrook2026, Section 6]. -/
theorem specNorm_one_sub_rangeProjector_mul_mul_rangeProjector_le {m r : ℕ}
    (D P : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin m) (Fin r) ℂ) (hDP : Commute D P)
    {a : ℝ} (h : specNorm (rangeProjector P - rangeProjector Y) ≤ a) :
    specNorm ((1 - rangeProjector Y) * D * rangeProjector Y) ≤ 2 * a * specNorm D := by
  let E := rangeProjector P
  let F := rangeProjector Y
  have hDF : specNorm (F - E) ≤ a := by rwa [specNorm_sub_comm]
  obtain ⟨B, hB⟩ := range_le_iff_exists_mul.mp (range_rangeProjector P).le
  have hDE : E * (D * E) = D * E := by
    apply rangeProjector_mul_eq_self_iff.mpr
    refine range_le_iff_exists_mul.mpr ⟨D * B, ?_⟩
    change D * rangeProjector P = _
    rw [hB, ← Matrix.mul_assoc, hDP.eq, Matrix.mul_assoc]
  have heq : (1 - F) * D * F =
      (1 - F) * (D * (F - E)) + (E - F) * (D * E) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hDE]
    abel
  change specNorm ((1 - F) * D * F) ≤ _
  rw [heq]
  refine (specNorm_add_le _ _).trans ?_
  have h₁ := ((isStarProjection_one_sub_rangeProjector Y).specNorm_mul_le (D * (F - E))).trans
    ((specNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hDF (specNorm_nonneg D)))
  have h₂ := (specNorm_mul_le (E - F) (D * E)).trans (mul_le_mul h
    ((isStarProjection_rangeProjector P).specNorm_mul_right_le D) (specNorm_nonneg _)
    ((specNorm_nonneg _).trans h))
  linarith [add_le_add h₁ h₂]

private theorem specNorm_le_add_error {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    specNorm B ≤ specNorm A + specNorm (A - B) := by
  have h := specNorm_add_le A (B - A)
  rwa [add_sub_cancel, specNorm_sub_comm B A] at h

private theorem specNorm_lowerLeft_le {m r : ℕ} (hr : r ≤ m)
    (D V : Matrix (Fin m) (Fin m) ℂ) (hV : HasOrthonormalCols V) :
    let L := V.submatrix id (Fin.castLE hr)
    let tail := ((↑) : {i : Fin m // r ≤ i.val} → Fin m)
    specNorm ((Vᴴ * D * V).submatrix tail (Fin.castLE hr)) ≤
      specNorm ((1 - rangeProjector L) * D * rangeProjector L) := by
  intro L tail
  let Z := V.submatrix id tail
  have hL : HasOrthonormalCols L := hV.submatrix (Equiv.refl _) (Fin.castLE_injective hr)
  have hZ : HasOrthonormalCols Z := hV.submatrix (Equiv.refl _) Subtype.val_injective
  have hZL : Zᴴ * L = 0 := by
    change (V.submatrix id tail)ᴴ * V.submatrix id (Fin.castLE hr) = _
    rw [Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ tail id _ Function.bijective_id, hV]
    ext i j
    have hij : tail i ≠ Fin.castLE hr j := fun he => by
      have heq := congrArg Fin.val he
      have hi := i.2
      change i.val.val = j.val at heq
      have hj := j.isLt
      omega
    simp [Matrix.submatrix_apply, hij]
  have he : Zᴴ * (1 - rangeProjector L) = Zᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, hL.rangeProjector_eq, ← Matrix.mul_assoc, hZL,
      Matrix.zero_mul, sub_zero]
  have heq : (Vᴴ * D * V).submatrix tail (Fin.castLE hr) =
      Zᴴ * (((1 - rangeProjector L) * D * rangeProjector L) * L) := by
    rw [Matrix.mul_assoc ((1 - rangeProjector L) * D), rangeProjector_mul_self,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, he]
    rw [Matrix.submatrix_mul _ _ tail id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ tail id id Function.bijective_id, Matrix.submatrix_id_id]
    rfl
  rw [heq]
  have hzn : specNorm Zᴴ ≤ 1 := by rw [specNorm_conjTranspose]; exact hZ.specNorm_le_one
  refine (specNorm_mul_le _ _).trans ((mul_le_of_le_one_left (specNorm_nonneg _) hzn).trans ?_)
  exact (specNorm_mul_le _ _).trans (mul_le_of_le_one_right (specNorm_nonneg _) hL.specNorm_le_one)

private theorem specNorm_lowerLeft_stored_le {m r : ℕ} (hr : r ≤ m)
    (D P V Q : Matrix (Fin m) (Fin m) ℂ) (hDP : Commute D P) (hV : HasOrthonormalCols V)
    {a ε : ℝ} (hVQ : specNorm (V - Q) ≤ ε)
    (hs : specNorm (rangeProjector P - rangeProjector (V.submatrix id (Fin.castLE hr))) ≤ a) :
    let tail := ((↑) : {i : Fin m // r ≤ i.val} → Fin m)
    specNorm ((Qᴴ * D * Q).submatrix tail (Fin.castLE hr)) ≤
      (2 * a + ε * (2 + ε)) * specNorm D := by
  intro tail
  let B := fun U : Matrix (Fin m) (Fin m) ℂ => (Uᴴ * D * U).submatrix tail (Fin.castLE hr)
  have hV' : specNorm (B V) ≤ 2 * a * specNorm D := (specNorm_lowerLeft_le hr D V hV).trans
    (specNorm_one_sub_rangeProjector_mul_mul_rangeProjector_le D P _ hDP hs)
  have hQV : specNorm (B V - B Q) ≤ ε * (2 + ε) * specNorm D := by
    rw [specNorm_sub_comm]
    change specNorm ((Qᴴ * D * Q).submatrix _ _ - (Vᴴ * D * V).submatrix _ _) ≤ _
    change specNorm ((Qᴴ * D * Q - Vᴴ * D * V).submatrix tail (Fin.castLE hr)) ≤ _
    refine (specNorm_submatrix_le _ Subtype.val_injective (Fin.castLE_injective hr)).trans ?_
    rw [specNorm_sub_comm, mul_comm (ε * (2 + ε))]
    exact specNorm_conjTranspose_mul_mul_sub_le (A := D) le_rfl hV.specNorm_le_one hVQ
  rw [add_mul]
  exact (specNorm_le_add_error (B V) (B Q)).trans (add_le_add hV' hQV)

/-- Forward error of the product of the two stored QR factors in an interior subdivision
split. The four contributions are the errors in the projector and sketch, matrix multiplication,
and QR (including storage of its basis). All limits on operations are set before the product.
[Colbrook2026, Section 6], for the native dense kernel contracts. -/
theorem specNorm_mul_sub_stored_qr_le {K : Type*} (dec : K → ℂ)
    {mm : MatMulMap K} {qr : QRMap K} {u τ bound : ℝ} {μM μQ : ℕ → ℝ}
    (hmm : IsMatMulErr dec u τ bound μM mm) (hqr : IsQRErr dec u τ bound μQ qr)
    {m r : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (G : Matrix (Fin m) (Fin r) ℂ)
    (Ps : Matrix (Fin m) (Fin m) K) (Gs : Matrix (Fin m) (Fin r) K)
    {β H ρ : ℝ} (hP : specNorm (P - Ps.map dec) ≤ β) (hG : specNorm G ≤ H)
    (hs : specNorm (G - Gs.map dec) ≤ ρ)
    (hm0 : 0 ≤ μM (max m (max m r)) * u) (hq0 : 0 ≤ μQ (max m r) * u) :
    let a := specNorm (Ps.map dec)
    let z := a * (H + ρ)
    let d := μM (max m (max m r)) * u * max z τ
    let q := μQ (max m r) * u * max (z + d) τ
    z ≤ bound → z + d ≤ bound →
      let Q := (qr (mm Ps Gs)).1.map dec
      let R := (qr (mm Ps Gs)).2.map dec
      let b := β * H + a * ρ + d + q + μQ (max m r) * u * (z + d + q)
      IsUpperTrapezoidal R ∧ specNorm (P * G - Q * R) ≤ b ∧ ∃ V, HasOrthonormalCols V ∧
        specNorm (V - Q) ≤ μQ (max m r) * u ∧ specNorm (P * G - V * R) ≤ b := by
  intro a z d q hzm hzq
  let Y := (mm Ps Gs).map dec
  let Q := (qr (mm Ps Gs)).1.map dec
  let R := (qr (mm Ps Gs)).2.map dec
  have hz : a * specNorm (Gs.map dec) ≤ z := mul_le_mul_of_nonneg_left
    ((specNorm_le_add_error G _).trans (add_le_add hG hs)) (specNorm_nonneg _)
  have hmul : specNorm (Ps.map dec * Gs.map dec - Y) ≤ d :=
    (hmm.specNorm_mul_sub_le Ps Gs (hz.trans hzm)).trans
      (mul_le_mul_of_nonneg_left (max_le_max_right τ hz) hm0)
  have hY : specNorm Y ≤ z + d := (specNorm_le_add_error _ Y).trans
    (add_le_add ((specNorm_mul_le _ _).trans hz) hmul)
  obtain ⟨hR, V, hV, hQ, hback⟩ := hqr (mm Ps Gs) (hY.trans hzq)
  have hres : specNorm (Y - V * R) ≤ q :=
    hback.trans (mul_le_mul_of_nonneg_left (max_le_max_right τ hY) hq0)
  have hRn : specNorm R ≤ z + d + q := by
    rw [← hV.specNorm_mul_left R]
    exact (specNorm_le_add_error Y _).trans (add_le_add hY hres)
  have hpre : specNorm (P * G - V * R) ≤ β * H + a * ρ + d + q := by
    have heq : P * G - V * R = ((P - Ps.map dec) * G + Ps.map dec * (G - Gs.map dec)) +
        (Ps.map dec * Gs.map dec - Y) + (Y - V * R) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [heq]
    refine (specNorm_add_le _ _).trans (add_le_add ?_ hres)
    refine (specNorm_add_le _ _).trans (add_le_add ?_ hmul)
    exact (specNorm_add_le _ _).trans (add_le_add ((specNorm_mul_le _ _).trans
      (mul_le_mul hP hG (specNorm_nonneg _) ((specNorm_nonneg _).trans hP)))
      ((specNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hs (specNorm_nonneg _))))
  refine ⟨hR, ?_, V, hV, hQ, hpre.trans (le_add_of_nonneg_right
    (mul_nonneg hq0 ((specNorm_nonneg _).trans hRn)))⟩
  change specNorm (P * G - Q * R) ≤ _
  rw [show P * G - Q * R = (P * G - V * R) + (V - Q) * R by rw [Matrix.sub_mul]; abel]
  exact (specNorm_add_le _ _).trans (add_le_add hpre
    ((specNorm_mul_le _ _).trans (mul_le_mul hQ hRn (specNorm_nonneg _) hq0)))

private theorem specNorm_sample_sub_map_le {K : Type*} {m r : ℕ} (hr : r ≤ m)
    (G : Matrix (Fin m) (Fin r) ℂ) (word : ℂ → K) (dec : K → ℂ) {η H : ℝ}
    (hη : 0 ≤ η) (hG : specNorm G ≤ H) (hword : ∀ z : ℂ, ‖z‖ ≤ H → ‖z - dec (word z)‖ ≤ η) :
    specNorm (G - (G.map word).map dec) ≤ m * η := by
  let E := G - (G.map word).map dec
  refine (specNorm_le_frobNorm E).trans ?_
  refine (pow_le_pow_iff_left₀ (frobNorm_nonneg E) (by positivity) two_ne_zero).mp ?_
  rw [frobNorm_sq_eq_sum]
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin r, η ^ 2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
        (hword (G i j) ((norm_apply_le_specNorm G i j).trans hG)) 2
    _ ≤ (m : ℝ) * (m * η ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
    _ = _ := by ring

/-- The column-major word pairs read by the interior range sketch of
`NLAlib.SpectralSubdivision.splitBlock` at its current tape position. -/
def rangeSketchWords {F : Type} [Inhabited F] (tape : Ops.Tape F) (pos m r : ℕ) :
    Matrix (Fin m) (Fin r) (F × F) :=
  (Ops.EntryCodec.pair F).matrix m r (tape.window Ops.Stream.gauss pos (2 * m * r))

private noncomputable def normalizedSketch (tape : Ops.Tape ℝ) (pos : ℕ) {m r : ℕ} (hr : r ≤ m) :
    Matrix (Fin m) (Fin r) ℂ :=
  (Computation.tapeComplexMatrix (fun j => tape (pos + j) Ops.Stream.gauss) m).submatrix
    id (Fin.castLE hr)

private theorem rangeSketchWords_eq {F : Type} [Inhabited F] (tape : Ops.Tape ℝ)
    (round : ℝ → F) (pos : ℕ) {m r : ℕ} (hr : r ≤ m) :
    rangeSketchWords (fun p s => round (tape p s)) pos m r =
      (((Real.sqrt 2 : ℂ) • normalizedSketch tape pos hr).map
        (fun z => (round z.re, round z.im))) := by
  funext i j
  have hidx := Ops.Idx.add_lt_mul j.isLt i.isLt
  have hidx' : j.val * m + i.val < m * r := by simpa [Nat.mul_comm r m] using hidx
  let t : Ops.Tape F := fun p s => round (tape p s)
  change (Ops.vec (t.window Ops.Stream.gauss pos (2 * m * r)) ((j.val * m + i.val) * 2 + 0),
    Ops.vec (t.window Ops.Stream.gauss pos (2 * m * r)) ((j.val * m + i.val) * 2 + 1)) = _
  rw [Ops.vec_window t _ _ (by rw [Nat.mul_assoc]; omega),
    Ops.vec_window t _ _ (by rw [Nat.mul_assoc]; omega)]
  simp [t, normalizedSketch, Computation.tapeComplexMatrix, Matrix.smul_apply,
    Nat.mul_comm, Nat.add_comm, mul_div_cancel₀, Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2)]

private theorem measurable_normalizedSketch {Ω : Type} {ξ : Ω → Ops.Tape ℝ}
    (pos : ℕ) {m r : ℕ} (hr : r ≤ m) :
    Measurable[Ops.Tape.sigma ξ (Set.Ici pos)] (fun ω => normalizedSketch (ξ ω) pos hr) := by
  let := Ops.Tape.sigma ξ (Set.Ici pos)
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  let l := 2 * (i.val + m * j.val)
  change Measurable (fun ω => (⟨ξ ω (pos + l) Ops.Stream.gauss / √2,
    ξ ω (pos + (l + 1)) Ops.Stream.gauss / √2⟩ : ℂ))
  have h (a : ℕ) : Measurable (fun ω => ξ ω (pos + a) Ops.Stream.gauss) :=
    Ops.Tape.measurable_entry (Set.mem_Ici.mpr (Nat.le_add_right _ _)) _
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
    (((h l).div_const _).prodMk ((h (l + 1)).div_const _))

private theorem measureReal_bad_sketch_inter_le {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ} (htape : Ops.IsTapeLaw law μ ξ)
    {pos m r k : ℕ} (hr : r ≤ m) {visit : Set Ω} (hv : MeasurableSet[Ops.Tape.past ξ pos] visit)
    {P : Matrix (Fin m) (Fin m) ℂ} (hP : IsIdempotentElem P) (hrank : P.rank = r)
    (hgauss : law Ops.Stream.gauss = gaussianReal 0 1) (hk : k + 1 = r)
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    let G := fun ω => normalizedSketch (ξ ω) pos hr
    let C := Real.sqrt 2 * (Real.sqrt m + Real.sqrt r + t)
    μ.real (visit ∩ {ω | singularValues (P * G ω) k ≤ x ∨ C ≤ specNorm (G ω)}) ≤
      μ.real visit * (Real.exp 1 * r * x ^ 2 + 2 * Real.exp (-t ^ 2 / 2)) := by
  intro G C
  have := htape.isProbabilityMeasure
  have hG : HasLaw G (complexGaussianMatrix (Fin m) (Fin r)) μ :=
    hasLaw_submatrix_of_hasLaw_complexGaussianMatrix
      (Computation.hasLaw_complexGaussianMatrix_windowFn htape hgauss pos m)
      Function.injective_id (Fin.castLE_injective hr)
  have hsmall := measureReal_singularValues_mul_le_le_of_hasLaw_complexGaussianMatrix
    hP hrank hG hk hx
  have hlarge := measureReal_specNorm_ge_le_of_hasLaw_complexGaussianMatrix hG ht
  simp only [Fintype.card_fin] at hlarge
  have hmeas : MeasurableSet[Ops.Tape.sigma ξ (Set.Ici pos)]
      {ω | singularValues (P * G ω) k ≤ x ∨ C ≤ specNorm (G ω)} := by
    let := Ops.Tape.sigma ξ (Set.Ici pos)
    have hm := measurable_normalizedSketch (ξ := ξ) pos hr
    have hmul : Continuous (fun Y : Matrix (Fin m) (Fin r) ℂ => P * Y) := by fun_prop
    exact (measurableSet_le (((continuous_singularValues k).comp hmul).measurable.comp hm)
      measurable_const).union
        (measurableSet_le measurable_const (continuous_specNorm.measurable.comp hm))
  have hind := (htape.indep_sigma (Set.Iio_disjoint_Ici (le_refl pos))).indepSet_of_measurableSet
    hv hmeas
  rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans (add_le_add hsmall hlarge))
    ENNReal.toReal_nonneg

private theorem sketch_tail_budget {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {r : ℕ} (hr : 0 < r) :
    let x := Real.sqrt (p / (2 * Real.exp 1 * r))
    let t := Real.sqrt (2 * Real.log (4 / p))
    Real.exp 1 * r * x ^ 2 + 2 * Real.exp (-t ^ 2 / 2) = p := by
  intro x t
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hlog : 0 ≤ Real.log (4 / p) := Real.log_nonneg ((le_div_iff₀ hp).mpr (by linarith))
  dsimp only [x, t]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    show -(2 * Real.log (4 / p)) / 2 = -Real.log (4 / p) by ring,
    Real.exp_neg, Real.exp_log (by positivity)]
  field_simp
  ring

/-- The stored sketch and the exact unitary supplied by its QR contract obey the range and
lower-left error estimates simultaneously. The same unitary witnesses the downstream
backward-error and child-spectrum bounds. [Colbrook2026, Sections 6 and 8]. -/
theorem measureReal_bad_split_basis_le
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ}
    (htape : Ops.IsTapeLaw law μ ξ) (hgauss : law Ops.Stream.gauss = gaussianReal 0 1)
    (pos : ℕ) {visit : Set Ω} (hv : MeasurableSet[Ops.Tape.past ξ pos] visit)
    {F : Type} [Inhabited F] (decode : F → ℝ) (round : ℝ → F)
    {mm : MatMulMap (F × F)} {qr : QRMap (F × F)}
    {u τ bound : ℝ} {μM μQ : ℕ → ℝ} (hmm : IsMatMulErr (decodeComplex decode) u τ bound μM mm)
    (hqr : IsQRErr (decodeComplex decode) u τ bound μQ qr) {m r k : ℕ} (hr : r ≤ m) (hk : k + 1 = r)
    {P : Matrix (Fin m) (Fin m) ℂ} (hP : IsIdempotentElem P) (hrank : P.rank = r)
    (D : Matrix (Fin m) (Fin m) ℂ) (hDP : Commute D P)
    (Ps : Matrix (Fin m) (Fin m) (F × F)) {β : ℝ}
    (hβ : specNorm (P - Ps.map (decodeComplex decode)) ≤ β)
    {η p : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (hp1 : p ≤ 1)
    (hm0 : 0 ≤ μM (max m (max m r)) * u) (hq0 : 0 ≤ μQ (max m r) * u) :
    let x := Real.sqrt (p / (2 * Real.exp 1 * r))
    let t := Real.sqrt (2 * Real.log (4 / p))
    let C := Real.sqrt 2 * (Real.sqrt m + Real.sqrt r + t)
    let H := Real.sqrt 2 * C
    let a := specNorm (Ps.map (decodeComplex decode))
    let ρ := m * η
    let z := a * (H + ρ)
    let d := μM (max m (max m r)) * u * max z τ
    let q := μQ (max m r) * u * max (z + d) τ
    let b := β * H + a * ρ + d + q + μQ (max m r) * u * (z + d + q)
    (∀ y : ℝ, |y| ≤ H → |y - decode (round y)| ≤ η / 2) → z ≤ bound → z + d ≤ bound → b < x →
    let Q := fun ω => (qr (mm Ps (rangeSketchWords
      (fun p s => round (ξ ω p s)) pos m r))).1.map (decodeComplex decode)
    let tail := ((↑) : {i : Fin m // r ≤ i.val} → Fin m)
    let ε := μQ (max m r) * u
    μ.real (visit ∩ {ω | b / x < specNorm (rangeProjector P -
      rangeProjector ((Q ω).submatrix id (Fin.castLE hr))) ∨
      (2 * (b / x) + ε * (2 + ε)) * specNorm D <
        specNorm (((Q ω)ᴴ * D * Q ω).submatrix tail (Fin.castLE hr)) ∨
      ¬∃ V : Matrix (Fin m) (Fin m) ℂ, HasOrthonormalCols V ∧ specNorm (V - Q ω) ≤ ε ∧
        specNorm (rangeProjector P - rangeProjector (V.submatrix id (Fin.castLE hr))) ≤ b / x ∧
        specNorm ((Vᴴ * D * V).submatrix tail (Fin.castLE hr)) ≤ 2 * (b / x) * specNorm D}) ≤
      μ.real visit * p := by
  intro x t C H a ρ z d q b hround hzm hzq hbx Q tail ε
  have := htape.isProbabilityMeasure
  let G := fun ω => normalizedSketch (ξ ω) pos hr
  let dec := decodeComplex decode
  let word := fun w : ℂ => (round w.re, round w.im)
  have hword (w : ℂ) (hw : ‖w‖ ≤ H) : ‖w - dec (word w)‖ ≤ η := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |w.re - decode (round w.re)| + |w.im - decode (round w.im)| ≤ η
    linarith [hround _ ((Complex.abs_re_le_norm w).trans hw),
      hround _ ((Complex.abs_im_le_norm w).trans hw)]
  have htail := measureReal_bad_sketch_inter_le hr hv hP hrank hgauss hk (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (htape := htape) (t := t) (x := x)
  refine (measureReal_mono ?_).trans (htail.trans_eq
    (congrArg (μ.real visit * ·) (sketch_tail_budget hp hp1 (r := r) (by omega))))
  rintro ω ⟨hvisit, hbad⟩
  refine ⟨hvisit, ?_⟩
  by_contra hn
  change ¬ (singularValues (P * G ω) k ≤ x ∨ C ≤ specNorm (G ω)) at hn
  push Not at hn
  let raw := (Real.sqrt 2 : ℂ) • G ω
  have hnorm : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hraw : specNorm raw ≤ H := by
    rw [show specNorm raw = _ from specNorm_smul _ _, hnorm]
    exact mul_le_mul_of_nonneg_left hn.2.le (Real.sqrt_nonneg _)
  have hsig : x < singularValues (P * raw) k := by
    dsimp only [raw]
    rw [Matrix.mul_smul, singularValues_smul, hnorm]
    exact hn.1.trans_le (le_mul_of_one_le_left (singularValues_nonneg _ _) (by norm_num))
  obtain ⟨hR, hres, V, hV, hVQ, hVR⟩ := specNorm_mul_sub_stored_qr_le dec hmm hqr P raw Ps
    (raw.map word) hβ hraw (specNorm_sample_sub_map_le hr raw word dec hη hraw hword)
    hm0 hq0 hzm hzq
  have hQ : Q ω = ((qr (mm Ps (raw.map word))).1.map dec) := by
    dsimp only [Q]
    rw [rangeSketchWords_eq _ _ pos hr]
  simp only [Set.mem_ofPred_eq, hQ] at hbad
  have hangle := specNorm_sub_rangeProjector_leading_le hr hk hrank hR hsig hVR hbx
  rcases hbad with h | h | h
  · exact (not_lt_of_ge (specNorm_sub_rangeProjector_leading_le hr hk hrank hR hsig hres hbx)) h
  · exact (not_lt_of_ge (specNorm_lowerLeft_stored_le hr D P V _ hDP hV hVQ hangle)) h
  · exact h ⟨V, hV, hVQ, hangle, (specNorm_lowerLeft_le hr D V hV).trans
      (specNorm_one_sub_rangeProjector_mul_mul_rangeProjector_le D P _ hDP hangle)⟩

/-- **Accuracy of the stored range basis at a spectral cut.** An order $m$, rank $r$ oblique
projector is approximated by the input words. The rectangular sketch has paired standard
real Gaussian components, so its ideal matrix is $\sqrt 2$ times a standard complex Gaussian.
With a pointwise sample error at most $\eta$ up to the stated cutoff, and multiplication
and QR meeting their contracts, the first $r$ columns of the stored full QR basis span the
target range to projector error $b/x$. In the same basis, the lower-left block of the
similarity of any $D$ commuting with the target projector has norm at most
$(2b/x+\varepsilon(2+\varepsilon))\|D\|_2$, where $\varepsilon$ is the basis storage error.
For a requested failure budget $p$, take $x=\sqrt{p/(2er)}$ and $t=\sqrt{2\log(4/p)}$.
The probability of violating either bound on a visit is at most $p$ times the visit probability.
The range and precision budgets are fixed before the draw. [Colbrook2026, Section 6]. -/
theorem measureReal_specNorm_sub_rangeProjector_gt_le_of_isIdempotentElem
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ}
    (htape : Ops.IsTapeLaw law μ ξ) (hgauss : law Ops.Stream.gauss = gaussianReal 0 1)
    (pos : ℕ) {visit : Set Ω} (hv : MeasurableSet[Ops.Tape.past ξ pos] visit)
    {F : Type} [Inhabited F] (decode : F → ℝ) (round : ℝ → F)
    {mm : MatMulMap (F × F)} {qr : QRMap (F × F)}
    {u τ bound : ℝ} {μM μQ : ℕ → ℝ} (hmm : IsMatMulErr (decodeComplex decode) u τ bound μM mm)
    (hqr : IsQRErr (decodeComplex decode) u τ bound μQ qr) {m r k : ℕ} (hr : r ≤ m) (hk : k + 1 = r)
    {P : Matrix (Fin m) (Fin m) ℂ} (hP : IsIdempotentElem P) (hrank : P.rank = r)
    (D : Matrix (Fin m) (Fin m) ℂ) (hDP : Commute D P)
    (Ps : Matrix (Fin m) (Fin m) (F × F)) {β : ℝ}
    (hβ : specNorm (P - Ps.map (decodeComplex decode)) ≤ β)
    {η p : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (hp1 : p ≤ 1)
    (hm0 : 0 ≤ μM (max m (max m r)) * u) (hq0 : 0 ≤ μQ (max m r) * u) :
    let x := Real.sqrt (p / (2 * Real.exp 1 * r))
    let t := Real.sqrt (2 * Real.log (4 / p))
    let C := Real.sqrt 2 * (Real.sqrt m + Real.sqrt r + t)
    let H := Real.sqrt 2 * C
    let a := specNorm (Ps.map (decodeComplex decode))
    let ρ := m * η
    let z := a * (H + ρ)
    let d := μM (max m (max m r)) * u * max z τ
    let q := μQ (max m r) * u * max (z + d) τ
    let b := β * H + a * ρ + d + q + μQ (max m r) * u * (z + d + q)
    (∀ y : ℝ, |y| ≤ H → |y - decode (round y)| ≤ η / 2) → z ≤ bound → z + d ≤ bound → b < x →
    let Q := fun ω => (qr (mm Ps (rangeSketchWords
      (fun p s => round (ξ ω p s)) pos m r))).1.map (decodeComplex decode)
    let tail := ((↑) : {i : Fin m // r ≤ i.val} → Fin m)
    let ε := μQ (max m r) * u
    μ.real (visit ∩ {ω | b / x < specNorm (rangeProjector P -
      rangeProjector ((Q ω).submatrix id (Fin.castLE hr))) ∨
      (2 * (b / x) + ε * (2 + ε)) * specNorm D <
        specNorm (((Q ω)ᴴ * D * Q ω).submatrix tail (Fin.castLE hr))}) ≤
      μ.real visit * p := by
  intro x t C H a ρ z d q b hround hzm hzq hbx Q tail ε
  have := htape.isProbabilityMeasure
  apply le_trans (measureReal_mono ?_)
    (measureReal_bad_split_basis_le htape hgauss pos hv decode round hmm hqr hr hk hP hrank
      D hDP Ps hβ hη hp hp1 hm0 hq0 hround hzm hzq hbx)
  rintro ω ⟨hv, h | h⟩
  · exact ⟨hv, Or.inl h⟩
  · exact ⟨hv, Or.inr (Or.inl h)⟩

/-- Fresh Gaussian sketches over an adaptive subdivision tree. At each of at most $J$
visits the size, rank, projector and tape position may depend on the countably valued
stored state. The event of reaching a particular state is measurable from the tape before
its draw. A budget $p$ per visit bounds the probability of any ill-conditioned or oversized
sketch by $Jp$, including visits skipped on earlier failure.
[Colbrook2026, Section 6], for sequential draws from the Ops tape. -/
theorem measureReal_exists_bad_adaptive_sketch_le {Ω σ : Type} [MeasurableSpace Ω] [Countable σ]
    {ν : Measure Ω} {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ} (htape : Ops.IsTapeLaw law ν ξ)
    (hgauss : law Ops.Stream.gauss = gaussianReal 0 1) (J : ℕ) (pos m r : σ → ℕ)
    (visit : Fin J → σ → Set Ω) (hv : ∀ j w, MeasurableSet[Ops.Tape.past ξ (pos w)] (visit j w))
    (hdisj : ∀ j, Pairwise (Function.onFun Disjoint (visit j)))
    (P : (w : σ) → Matrix (Fin (m w)) (Fin (m w)) ℂ) (hP : ∀ w, IsIdempotentElem (P w))
    (hrank : ∀ w, (P w).rank = r w) (hr : ∀ w, r w ≤ m w) (hr0 : ∀ w, 0 < r w)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    let G := fun ω w => (Computation.tapeComplexMatrix
      (fun l => ξ ω (pos w + l) Ops.Stream.gauss) (m w)).submatrix id (Fin.castLE (hr w))
    let x := fun w => Real.sqrt (p / (2 * Real.exp 1 * r w))
    let t := Real.sqrt (2 * Real.log (4 / p))
    let C := fun w => Real.sqrt 2 * (Real.sqrt (m w) + Real.sqrt (r w) + t)
    ν.real {ω | ∃ j w, ω ∈ visit j w ∧ (singularValues (P w * G ω w) (r w - 1) ≤ x w ∨
      C w ≤ specNorm (G ω w))} ≤ J * p := by
  intro G x t C
  have := htape.isProbabilityMeasure
  let bad := fun w => {ω | singularValues (P w * G ω w) (r w - 1) ≤ x w ∨ C w ≤ specNorm (G ω w)}
  have hlocal (j : Fin J) (w : σ) : ν.real (visit j w ∩ bad w) ≤ ν.real (visit j w) * p := by
    have hk : r w - 1 + 1 = r w := Nat.sub_add_cancel (hr0 w)
    have hs := measureReal_bad_sketch_inter_le (x := x w) (t := t) htape (hr w) (hv j w)
      (hP w) (hrank w) hgauss hk (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact hs.trans_eq (congrArg (ν.real (visit j w) * ·) (sketch_tail_budget hp hp1 (hr0 w)))
  have hbound (j : Fin J) : ν.real (⋃ w, visit j w ∩ bad w) ≤ p := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hp.le).mp
    calc
      _ ≤ ∑' w, ν (visit j w ∩ bad w) := measure_iUnion_le _
      _ ≤ ∑' w, ν (visit j w) * ENNReal.ofReal p := ENNReal.tsum_le_tsum fun w => by
        have h := ENNReal.ofReal_le_ofReal (hlocal j w)
        rwa [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (measure_ne_top ν _),
          ofReal_measureReal (measure_ne_top ν _)] at h
      _ = ν (⋃ w, visit j w) * ENNReal.ofReal p := by
        rw [ENNReal.tsum_mul_right, measure_iUnion (hdisj j) (fun w => htape.sigma_le _ _ (hv j w))]
      _ ≤ 1 * ENNReal.ofReal p := mul_le_mul_left prob_le_one _
      _ = _ := one_mul _
  apply le_trans (measureReal_mono (μ := ν) (s₂ := ⋃ j, ⋃ w, visit j w ∩ bad w) ?_)
  · exact (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum (fun j _ => hbound j)).trans_eq (by simp))
  · rintro ω ⟨j, w, hw, hb⟩
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨w, hw, hb⟩⟩

end NLAlib.SpectralSubdivision
