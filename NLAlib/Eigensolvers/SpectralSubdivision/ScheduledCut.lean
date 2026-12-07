/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.CutAccuracy
public import NLAlib.Eigensolvers.SpectralSubdivision.CutPrecision

/-!
# Native cut with the conservative subdivision schedule

The kernel precision, range and Newton cap are uniform in the parent order.
The local spectral data come from the full iterate and the root grid.

## Main results

* `NLAlib.SpectralSubdivision.exists_projector_conservative_splitBlock` gives the
  successful stored rank, projector and basis on every tape at a separated parent.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops MeasureTheory ProbabilityTheory
open scoped Matrix

private theorem specNorm_cut_projector_le {k : ℕ} (V : Matrix (Fin k) (Fin k) ℂ)
    (hV : IsUnit V) (d : Fin k → ℂ) :
    specNorm (V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹) ≤
      pseudoConditionNumber V := by
  have hD := specNorm_diagonal_le (c := (1 : ℝ)) zero_le_one (d := fun i =>
    if (d i).re < 0 then (1 : ℂ) else 0) (fun i => by split <;> simp)
  rw [pseudoConditionNumber_of_isUnit hV]
  apply (specNorm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (specNorm_nonneg _)
  exact (specNorm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hD (specNorm_nonneg _)).trans_eq
    (mul_one _))

/-- At any separated parent with the root conditioning bound, the conservative schedule
and primitive precision contracts suffice for the native cut to finish on every tape.
Its true projector rank determines both the returned basis and the exact tape advance.
The only stochastic accuracy estimate still needed locally is that of the fresh sketch.
[Colbrook2026, Sections 5–7], with conservative schedule. -/
theorem exists_projector_conservative_splitBlock {K : Type} [Inhabited K] {M : Machine K}
    {dec : K → ℝ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {mm : MatMulMap (K × K)} {qr : QRMap (K × K)} {solve : RightUpperSolve K (K × K)}
    {u Ω : ℝ} {price : ℕ → ℝ} (hM : StdModel u dec M) (hone : dec (M.lit 1) = 1)
    (hhalf : dec (M.lit (1 / 2)) = 1 / 2)
    (hS : IsScalar M I) (hCmp : IsCmp dec I) (hL : IsIndexLit M I)
    (hCast : IsDimensionCast M I) (hNat : IsToNat dec I) (hSample : IsSample I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    (hTR : IsMatrixTrsm (EntryCodec.pair K) solve I)
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω price mm)
    (hqr : IsQRErr (decodeComplex dec) u 0 Ω price qr)
    (htr : IsTrsmErr (decodeComplex dec) (fun f => dec f = 0) u 0 Ω price solve)
    {n lo k axis b : ℕ} (hfit : lo + k ≤ n) (hnat : IsExactNatLit dec M k)
    (a : K) (A : ℕ → ℕ → K × K) {m : Mem K} {s center bad z rank : ℕ × ℕ} {flag : K}
    (hl : m.Live [s, center, bad, z, rank])
    (hsz : s.1 ≠ z.1) (hsr : s.1 ≠ rank.1) (hcz : center.1 ≠ z.1)
    (hcr : center.1 ≠ rank.1) (hbz : bad.1 ≠ z.1) (hbr : bad.1 ≠ rank.1) (hzr : z.1 ≠ rank.1)
    (hA : m.store.HoldsEntries (EntryCodec.pair K) ⟨s.1, s.2, n, n, n⟩ A)
    (hc : m.store.get center.1 center.2 = some a)
    (hf : m.store.get bad.1 bad.2 = some flag) (hf₀ : dec flag = 0)
    (hcap : z.2 + 2 * (k * k) ≤ m.store.len z.1) (hRank : rank.2 < m.store.len rank.1)
    (hu : 0 ≤ u) (hq : 0 ≤ price k * u) {scl : ℝ} (hs : 256 ≤ scl)
    (hb : scl = (2 : ℝ) ^ b) (hk : (k : ℝ) ≤ scl)
    (huS : u ≤ 1 / scl ^ 2500) (hqS : price k * u ≤ 1 / scl ^ 2500) (hΩ : scl ^ 360 ≤ Ω)
    {V : Matrix (Fin k) (Fin k) ℂ} {d : Fin k → ℂ} (hV : IsUnit V)
    (hK : pseudoConditionNumber V ≤ 2 * scl ^ 31) (hm : ∀ i, 1 / scl ^ 105 ≤ |(d i).re|) :
    let c := 110 * b
    let D := Matrix.of fun i j : Fin k => if axis = 0 then A (lo + i) (lo + j) else
      ((A (lo + i) (lo + j)).2, M.neg (A (lo + i) (lo + j)).1)
    let X := decodeMatrix dec D - (dec a : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)
    let P := V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹
    let r := P.rank
    let Id := Matrix.of fun i j : Fin k => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
    X * V = V * Matrix.diagonal d → specNorm X ≤ 10 →
    ∃ Ps : Matrix (Fin k) (Fin k) (K × K),
      cutProjectorWords M (fun f => decide (dec f = 0)) qr solve mm D a c = some Ps ∧
      specNorm (P - decodeMatrix dec Ps) ≤ 1 / scl ^ 160 ∧
      ∀ τ : Tape K, StoresSplitBasis I M τ m n lo k axis c r
        (if 0 < r * (k - r) then 2 * k * r else 0) s center bad z rank
        (if 0 < r * (k - r) then (qr (mm Ps (rangeSketchWords τ m.pos k r))).1 else Id) := by
  intro c D X P r Id hd hsize
  have hs0 : 0 < scl := by linarith
  have hs1 : 1 ≤ scl := by linarith
  have hP := specNorm_cut_projector_le V hV d
  have prec := conservative_cut_projector_error hs hb (m := (k : ℝ)) (by positivity) hk hu huS
    hq hqS (specNorm_nonneg X) hsize (pseudoConditionNumber_nonneg V) hK (specNorm_nonneg P)
    (hP.trans hK) hΩ
  obtain ⟨inv,range,start,first,iter,valid,err,trace,rank,room,sub⟩ := prec
  have hu1 := huS.trans (show 1 / scl ^ 2500 ≤ 1 by
    rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hs1))
  exact exists_projector_splitBlock_writes hM hone hhalf hS hCmp hL hCast hNat hSample hMM hQR
    hTR hmul hqr htr hfit hnat a A hl hsz hsr hcz hcr hbz hbr hzr hA hc hf hf₀ hcap hRank
    hu hu1 hq (one_le_pow₀ hs1) inv range hV (by positivity : 0 < 1 / scl ^ 105) (B := 10)
    (by norm_num) (by positivity : 0 < (1 / scl ^ 160) / 4) hm
    (fun i => (norm_le_specNorm_of_mem_spectrum (mem_spectrum_of_mul_eq_mul_diagonal hV hd i)).trans
      hsize) (conservative_cut_steps hs hb (pseudoConditionNumber_nonneg V) hK) room sub hd
    start first iter valid err trace rank

/-- The fresh sketch at an interior cut of any admitted order yields an exactly
unitary witness for both the returned basis and its lower-left coupling, with
per-visit failure allowance $s^{-6}$. The packed projector and word execution
are provided by `NLAlib.SpectralSubdivision.exists_projector_conservative_splitBlock`.
[Colbrook2026, Section 6]. -/
theorem measureReal_bad_conservative_splitBlock_le
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {law : ℕ → Measure ℝ} {ξ : Ω → Tape ℝ}
    (htape : IsTapeLaw law μ ξ) (hgauss : law Stream.gauss = gaussianReal 0 1)
    {K : Type} [Inhabited K] (dec : K → ℝ) (round : ℝ → K)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {M : Machine K} {m : Mem K}
    {visit : Set Ω} (hv : MeasurableSet[Tape.past ξ m.pos] visit)
    {mm : MatMulMap (K × K)} {qr : QRMap (K × K)}
    {u bound : ℝ} {price : ℕ → ℝ} (hmul : IsMatMulErr (decodeComplex dec) u 0 bound price mm)
    (hqr : IsQRErr (decodeComplex dec) u 0 bound price qr)
    {n lo k axis c r : ℕ} (hr₀ : 0 < r) (hr₁ : r < k)
    {s center bad z rank : ℕ × ℕ} {P : Matrix (Fin k) (Fin k) ℂ}
    (hP : IsIdempotentElem P) (hrank : P.rank = r)
    (D : Matrix (Fin k) (Fin k) ℂ) (hDP : Commute D P)
    (Ps : Matrix (Fin k) (Fin k) (K × K)) {scl : ℝ} (hs : 256 ≤ scl) (hk : (k : ℝ) ≤ scl)
    (hu : 0 ≤ u) (huS : u ≤ 1 / scl ^ 2500)
    (hq : 0 ≤ price k * u) (hqS : price k * u ≤ 1 / scl ^ 2500) (hΩ : scl ^ 360 ≤ bound)
    (hβ : specNorm (P - decodeMatrix dec Ps) ≤ 1 / scl ^ 160) (hPS : specNorm P ≤ 2 * scl ^ 31)
    (hround : ∀ y, |y - dec (round y)| ≤ u * |y|)
    (hwrite : ∀ τ : Tape K, StoresSplitBasis I M τ m n lo k axis c r (2 * k * r) s center bad z rank
      (qr (mm Ps (rangeSketchWords τ m.pos k r))).1) :
    let tail := ((↑) : {i : Fin k // r ≤ i.val} → Fin k)
    μ.real (visit ∩ {ω | ¬∃ Z : Matrix (Fin k) (Fin k) (K × K),
      Z = (qr (mm Ps (rangeSketchWords (fun i t => round (ξ ω i t)) m.pos k r))).1 ∧
      StoresSplitBasis I M (fun i t => round (ξ ω i t)) m n lo k axis c r (2 * k * r)
        s center bad z rank Z ∧
      ∃ V : Matrix (Fin k) (Fin k) ℂ, HasOrthonormalCols V ∧
        specNorm (V - decodeMatrix dec Z) ≤ price k * u ∧
        specNorm (rangeProjector P - rangeProjector (V.submatrix id (Fin.castLE hr₁.le))) ≤
          1 / scl ^ 150 ∧
        specNorm ((Vᴴ * D * V).submatrix tail (Fin.castLE hr₁.le)) ≤
          2 * (1 / scl ^ 150) * specNorm D}) ≤
      μ.real visit * (1 / scl ^ 6) := by
  intro tail
  have s0 : 0 < scl := by linarith
  have s1 : 1 ≤ scl := by linarith
  let p := 1 / scl ^ 6
  let x := Real.sqrt (p / (2 * Real.exp 1 * r))
  let H := Real.sqrt 2 * (Real.sqrt 2 * (Real.sqrt k + Real.sqrt r +
    Real.sqrt (2 * Real.log (4 / p))))
  let a := specNorm (decodeMatrix dec Ps)
  have hA : a ≤ 2 * scl ^ 31 + 1 / scl ^ 160 := by
    have h := specNorm_add_le P (decodeMatrix dec Ps - P)
    rw [add_sub_cancel, specNorm_sub_comm] at h
    exact h.trans (add_le_add hPS hβ)
  obtain ⟨hx,hH⟩ := conservative_sketch_thresholds hs (show (0 : ℝ) < r by exact_mod_cast hr₀)
    (show (r : ℝ) ≤ k by exact_mod_cast hr₁.le) hk
  have budget := conservative_sketch_error hs (by positivity : (0 : ℝ) ≤ k) hk
    (by dsimp [H]; positivity : 0 ≤ H) hH hx hu huS hq hqS (specNorm_nonneg _) hA hΩ
  obtain ⟨cap₁,cap₂,hlt,ratio⟩ := budget
  have pp : 0 < p := by dsimp [p]; positivity
  have pp1 : p ≤ 1 := by dsimp [p]; rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ s1)
  have localBound := measureReal_bad_splitBlock_le htape hgauss dec round hv hmul hqr hr₀ hr₁ hP
    hrank D hDP Ps hβ hwrite (η := 2*u*H) (by dsimp [H]; positivity) pp pp1 hq
    (fun y hy => (hround y).trans (by nlinarith only [mul_le_mul_of_nonneg_left hy hu]))
    cap₁ cap₂ hlt
  have := htape.isProbabilityMeasure
  apply (measureReal_mono ?_).trans localBound
  rintro ω ⟨hvω,hbad⟩
  refine ⟨hvω, ?_⟩
  rintro ⟨Z,eq,hZ,V,hV,hVZ,hangle,hc⟩
  exact hbad ⟨Z,eq,hZ,V,hV,hVZ,hangle.trans ratio,hc.trans (by gcongr)⟩

private theorem endpoint_geometry {k r : ℕ} {P D : Matrix (Fin k) (Fin k) ℂ}
    (hr : r ≤ k) (hrank : P.rank = r) (h : r = 0 ∨ r = k) :
    let U : Matrix (Fin k) (Fin k) ℂ := 1
    rangeProjector P = rangeProjector (U.submatrix id (Fin.castLE hr)) ∧
      (Uᴴ * D * U).submatrix ((↑) : {i : Fin k // r ≤ i.val} → Fin k) (Fin.castLE hr) = 0 := by
  intro U
  rcases h with h | h
  · subst h
    have hP := Matrix.rank_eq_zero.mp hrank
    have hZ : U.submatrix id (Fin.castLE hr) = 0 := by ext i j; exact j.elim0
    exact ⟨by rw [hP,hZ,rangeProjector_zero,rangeProjector_zero], by ext i j; exact j.elim0⟩
  · subst h
    have hunit : IsUnit P := Matrix.mulVec_injective_iff_isUnit.mp
      ((mulVec_injective_iff_rank_eq (A := P)).mpr (by simpa using hrank))
    have hU : U.submatrix id (Fin.castLE hr) = 1 := by ext i j : 1; rfl
    refine ⟨by rw [rangeProjector_of_isUnit hunit,hU,rangeProjector_one], ?_⟩
    ext i j : 1
    exact False.elim (Nat.not_le_of_lt i.val.isLt i.property)

/-- A diagonal spectral selector is idempotent and commutes with the matrix in its
original coordinates after undoing the scalar translation. -/
private theorem cut_projector_commutes {k : ℕ} {D V : Matrix (Fin k) (Fin k) ℂ} {d : Fin k → ℂ}
    (c : ℂ) (hV : IsUnit V) (hd : (D - c • 1) * V = V * Matrix.diagonal d) :
    let P := V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹
    IsIdempotentElem P ∧ Commute D P := by
  let Λ := Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0)
  intro P
  have hl : Λ * Λ = Λ := by
    dsimp only [Λ]; rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; by_cases hi : (d i).re < 0 <;> simp [hi]
  have hv := Matrix.nonsing_inv_mul V ((Matrix.isUnit_iff_isUnit_det _).mp hV)
  have hv' := Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det _).mp hV)
  have conj (A B : Matrix (Fin k) (Fin k) ℂ) :
      (V * A * V⁻¹) * (V * B * V⁻¹) = V * (A * B) * V⁻¹ := by
    calc
      _ = V * (A * (V⁻¹ * V) * B) * V⁻¹ := by simp only [mul_assoc]
      _ = _ := by rw [hv,mul_one]
  have hX : D - c • 1 = V * Matrix.diagonal d * V⁻¹ := by
    simpa only [Matrix.mul_assoc, hv', Matrix.mul_one] using congrArg (· * V⁻¹) hd
  refine ⟨(conj Λ Λ).trans (by rw [hl]), ?_⟩
  have hcomm : Commute (D - c • 1) P := by
    change (D - c • 1) * (V * Λ * V⁻¹) = (V * Λ * V⁻¹) * (D - c • 1)
    rw [hX,conj,conj]
    congr 2
    dsimp only [Λ]
    simp only [Matrix.diagonal_mul_diagonal, mul_comm]
  have hscalar : Commute (c • (1 : Matrix (Fin k) (Fin k) ℂ)) P := by
    change _ * _ = _ * _; rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  simpa only [sub_add_cancel] using hcomm.add_left hscalar

/-- A separated parent of any rank returns its true rank and an accurate full basis,
except on an event of probability at most $s^{-6}$ times the probability of reaching
that parent. Empty halves succeed on every tape. The estimate includes all instructions
in the native cut from the input block through QR and the triangular solve.
[Colbrook2026, Sections 5–7]. -/
theorem measureReal_bad_conservative_cut_le {K : Type} [Inhabited K] {M : Machine K}
    {Ωs : Type} [MeasurableSpace Ωs] {μ : Measure Ωs} {law : ℕ → Measure ℝ} {ξ : Ωs → Tape ℝ}
    (htape : IsTapeLaw law μ ξ) (hgauss : law Stream.gauss = gaussianReal 0 1)
    {dec : K → ℝ} (round : ℝ → K) {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {mm : MatMulMap (K × K)} {qr : QRMap (K × K)} {solve : RightUpperSolve K (K × K)}
    {u Ω : ℝ} {price : ℕ → ℝ} (hM : StdModel u dec M) (hone : dec (M.lit 1) = 1)
    (hhalf : dec (M.lit (1 / 2)) = 1 / 2)
    (hS : IsScalar M I) (hCmp : IsCmp dec I) (hL : IsIndexLit M I)
    (hCast : IsDimensionCast M I) (hNat : IsToNat dec I) (hSample : IsSample I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    (hTR : IsMatrixTrsm (EntryCodec.pair K) solve I)
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω price mm)
    (hqr : IsQRErr (decodeComplex dec) u 0 Ω price qr)
    (htr : IsTrsmErr (decodeComplex dec) (fun f => dec f = 0) u 0 Ω price solve)
    {n lo k axis b : ℕ} (hfit : lo + k ≤ n) (hnat : IsExactNatLit dec M k)
    (a : K) (A : ℕ → ℕ → K × K) {m : Mem K} {s center bad z rank : ℕ × ℕ} {flag : K}
    (hl : m.Live [s, center, bad, z, rank])
    (hsz : s.1 ≠ z.1) (hsr : s.1 ≠ rank.1) (hcz : center.1 ≠ z.1)
    (hcr : center.1 ≠ rank.1) (hbz : bad.1 ≠ z.1) (hbr : bad.1 ≠ rank.1) (hzr : z.1 ≠ rank.1)
    (hA : m.store.HoldsEntries (EntryCodec.pair K) ⟨s.1, s.2, n, n, n⟩ A)
    (hc : m.store.get center.1 center.2 = some a)
    (hf : m.store.get bad.1 bad.2 = some flag) (hf₀ : dec flag = 0)
    (hcap : z.2 + 2 * (k * k) ≤ m.store.len z.1) (hRank : rank.2 < m.store.len rank.1)
    {visit : Set Ωs} (hv : MeasurableSet[Tape.past ξ m.pos] visit)
    (hround : ∀ y, |y - dec (round y)| ≤ u * |y|)
    (hu : 0 ≤ u) (hq : 0 ≤ price k * u) {scl : ℝ} (hs : 256 ≤ scl)
    (hb : scl = (2 : ℝ) ^ b) (hk : (k : ℝ) ≤ scl)
    (huS : u ≤ 1 / scl ^ 2500) (hqS : price k * u ≤ 1 / scl ^ 2500) (hΩ : scl ^ 360 ≤ Ω)
    {V : Matrix (Fin k) (Fin k) ℂ} {d : Fin k → ℂ} (hV : IsUnit V)
    (hK : pseudoConditionNumber V ≤ 2 * scl ^ 31) (hm : ∀ i, 1 / scl ^ 105 ≤ |(d i).re|) :
    let c := 110 * b
    let D := Matrix.of fun i j : Fin k => if axis = 0 then A (lo + i) (lo + j) else
      ((A (lo + i) (lo + j)).2, M.neg (A (lo + i) (lo + j)).1)
    let X := decodeMatrix dec D - (dec a : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)
    let P := V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹
    let r := P.rank
    X * V = V * Matrix.diagonal d → specNorm X ≤ 10 →
    have hr : r ≤ k := by simpa only [Fintype.card_fin] using P.rank_le_width
    let draws := if 0 < r * (k-r) then 2*k*r else 0
    μ.real (visit ∩ {ω | ¬∃ Z : Matrix (Fin k) (Fin k) (K × K),
      cutBasisWords M (fun f => decide (dec f = 0)) qr solve mm D a c r
        (fun i t => round (ξ ω i t)) m.pos = some Z ∧
      StoresSplitBasis I M (fun i t => round (ξ ω i t)) m n lo k axis c r draws s center bad z
        rank Z ∧ ∃ U : Matrix (Fin k) (Fin k) ℂ, HasOrthonormalCols U ∧
        specNorm (U - decodeMatrix dec Z) ≤ price k * u ∧
        specNorm (rangeProjector P - rangeProjector (U.submatrix id (Fin.castLE hr))) ≤
          1 / scl ^ 150 ∧
        specNorm ((Uᴴ * decodeMatrix dec D * U).submatrix
          ((↑) : {i : Fin k // r ≤ i.val} → Fin k) (Fin.castLE hr)) ≤
          2 * (1 / scl ^ 150) * specNorm (decodeMatrix dec D)}) ≤
      μ.real visit * (1 / scl ^ 6) := by
  intro c D X P r hd hsize hr draws
  have s0 : 0 < scl := by linarith
  have := htape.isProbabilityMeasure
  let Id := Matrix.of fun i j : Fin k => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
  obtain ⟨Ps,compute,hPs,writes⟩ := exists_projector_conservative_splitBlock hM hone hhalf hS
    hCmp hL hCast hNat hSample hMM hQR hTR hmul hqr htr hfit hnat a A hl hsz hsr hcz hcr hbz hbr
    hzr hA hc hf hf₀ hcap hRank hu hq hs hb hk huS hqS hΩ hV hK hm hd hsize
  change cutProjectorWords M (fun f => decide (dec f = 0)) qr solve mm D a c = some Ps at compute
  change ∀ τ, StoresSplitBasis I M τ m n lo k axis c r (if 0 < r * (k-r) then 2*k*r else 0)
    s center bad z rank (if 0 < r * (k-r) then (qr (mm Ps (rangeSketchWords τ m.pos k r))).1
      else Id) at writes
  obtain ⟨hid,hcomm⟩ := cut_projector_commutes (dec a : ℂ) hV hd
  by_cases hint : 0 < r * (k-r)
  · have hr₀ : 0 < r := Nat.pos_of_mul_pos_right hint
    have hr₁ : r < k := by have := Nat.pos_of_mul_pos_left hint; omega
    have wh (τ : Tape K) : StoresSplitBasis I M τ m n lo k axis c r (2*k*r) s center bad z rank
        (qr (mm Ps (rangeSketchWords τ m.pos k r))).1 := by
      simpa only [if_pos hint] using writes τ
    simp only [draws, if_pos hint]
    have bound := measureReal_bad_conservative_splitBlock_le htape hgauss dec round hv hmul hqr
      hr₀ hr₁ hid rfl (decodeMatrix dec D) hcomm Ps hs hk hu huS hq hqS hΩ hPs
      ((specNorm_cut_projector_le V hV d).trans hK) hround wh
    refine (measureReal_mono ?_).trans bound
    rintro ω ⟨atVisit,fail⟩
    refine ⟨atVisit, ?_⟩
    rintro ⟨Z,eq,call,rest⟩
    exact fail ⟨Z,by simp only [cutBasisWords, compute, Option.map_some, if_pos hint,eq],call,rest⟩
  · have he : r = 0 ∨ r = k := by
      by_cases h : r = 0
      · exact Or.inl h
      · exact Or.inr (by by_contra hn; exact hint (Nat.mul_pos (by omega) (by omega)))
    have geom := endpoint_geometry (D := decodeMatrix dec D) hr (P := P) rfl he
    have idDec : decodeMatrix dec Id = 1 := by
      ext i j : 1
      by_cases heq : i = j <;>
        simp [Id,heq,Matrix.one_apply,decodeMatrix,decodeComplex,hM.zero,hone,Complex.ext_iff]
    refine (measureReal_mono (s₂ := (∅ : Set Ωs)) ?_).trans ?_
    swap
    · simp only [measureReal_empty]
      exact mul_nonneg measureReal_nonneg (by positivity)
    rintro ω ⟨_,hbad⟩
    refine hbad ⟨Id, ?_, ?_, 1, ?_, ?_, ?_, ?_⟩
    · simp only [cutBasisWords,compute,Option.map_some,if_neg hint,Id]
    · simpa only [draws,if_neg hint] using
        writes (fun i t => round (ξ ω i t))
    · rw [hasOrthonormalCols_iff]; simp
    · simpa only [idDec, sub_self, specNorm_zero] using hq
    · rw [geom.1, sub_self, specNorm_zero]; positivity
    · rw [geom.2, specNorm_zero]; positivity

end NLAlib.SpectralSubdivision
