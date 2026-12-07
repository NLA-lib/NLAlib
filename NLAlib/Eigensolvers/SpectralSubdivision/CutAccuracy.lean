/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Cut

/-!
# Accuracy of a stored spectral cut

The shifted block and the precision budget determine a projector before any sketch words
are read. On every tape the actual cut stores its true rank. Interior cuts return the full
QR basis of its fresh sketch and endpoint cuts return the identity.

## Main results

* `NLAlib.SpectralSubdivision.exists_projector_splitBlock_writes` proves successful execution
  from the cut margin and the arithmetic and kernel bounds.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- The cut returns, clears the status, writes the rank and packed basis, and advances
past precisely the words of its sketch. -/
def StoresSplitBasis {K : Type} [Inhabited K] (I : Interp DenseOp (CmpTst ⊕ IdxTst) K)
    (M : Machine K) (τ : Tape K) (m : Mem K) (n lo k axis c r draws : ℕ)
    (s center bad z rank : ℕ × ℕ) (Z : Matrix (Fin k) (Fin k) (K × K)) : Prop :=
  Writes .total I τ splitBlock (Env.frame [n, lo, k, axis, c] [s, center, bad, z, rank])
    (Store.inBlock z.1 z.2 (2 * (k * k)) ⊔ Store.inBlock rank.1 rank.2 1 ⊔
      Store.inBlock bad.1 bad.2 1)
    (fun out => out.pos = m.pos + draws ∧ out.store.get bad.1 bad.2 = some (M.lit 0) ∧
      out.store.get rank.1 rank.2 = some (M.lit (r : ℚ)) ∧
      out.store.readBlock z.1 z.2 (2 * (k * k)) = some ((EntryCodec.pair K).packFinMatrix Z)) m

/-- The projected word matrix is determined by the parent words, cutting coordinate
and kernel maps before the sketch starts. A failed solve propagates through the cap. -/
def cutProjectorWords {K : Type} {k : ℕ} (M : Machine K) (ok : K → Bool)
    (qr : QRMap (K × K)) (solve : RightUpperSolve K (K × K)) (mm : MatMulMap (K × K))
    (D : Matrix (Fin k) (Fin k) (K × K)) (a : K) (c : ℕ) :
    Option (Matrix (Fin k) (Fin k) (K × K)) :=
  let Id := Matrix.of fun i j : Fin k => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
  let Y := Matrix.of fun i j : Fin k => (if i = j then M.sub (D i j).1 a else (D i j).1, (D i j).2)
  (Ops.iter (fun _ => signNewtonWordStep M ok qr solve mm Id) c Y).map
    (halfCombine M M.sub (M.lit (1/2)) Id)

/-- The installed basis as a function of the parent and of precisely its own sketch
window. This exposes the words shared by visits with different scratch stores. -/
def cutBasisWords {K : Type} [Inhabited K] {k : ℕ} (M : Machine K) (ok : K → Bool)
    (qr : QRMap (K × K)) (solve : RightUpperSolve K (K × K)) (mm : MatMulMap (K × K))
    (D : Matrix (Fin k) (Fin k) (K × K)) (a : K) (c r : ℕ) (τ : Tape K) (pos : ℕ) :
    Option (Matrix (Fin k) (Fin k) (K × K)) :=
  (cutProjectorWords M ok qr solve mm D a c).map fun Ps =>
    if 0 < r*(k-r) then (qr (mm Ps (rangeSketchWords τ pos k r))).1
    else Matrix.of fun i j : Fin k => (if i = j then M.lit 1 else M.lit 0, M.lit 0)

/-- For a separated cut and sufficiently small roundoff, one tape-independent projector
approximates the negative - half - plane projector. For every tape the native cut completes,
writes the exact rank, and factors the fresh sketch precisely when the rank is interior.
All numerical hypotheses concern the input and the precision. [Colbrook2026, Section 5]. -/
theorem exists_projector_splitBlock_writes {K : Type} [Inhabited K] {M : Machine K}
    {dec : K → ℝ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {mm : MatMulMap (K × K)} {qr : QRMap (K × K)} {solve : RightUpperSolve K (K × K)}
    {u Ω S : ℝ} {price : ℕ → ℝ} (hM : StdModel u dec M) (hone : dec (M.lit 1) = 1)
    (hhalf : dec (M.lit (1 / 2)) = 1 / 2)
    (hS : IsScalar M I) (hCmp : IsCmp dec I) (hL : IsIndexLit M I)
    (hCast : IsDimensionCast M I) (hNat : IsToNat dec I) (hSample : IsSample I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    (hTR : IsMatrixTrsm (EntryCodec.pair K) solve I)
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω price mm)
    (hqr : IsQRErr (decodeComplex dec) u 0 Ω price qr)
    (htr : IsTrsmErr (decodeComplex dec) (fun f => dec f = 0) u 0 Ω price solve)
    {n lo k axis c : ℕ} (hfit : lo + k ≤ n) (hnat : IsExactNatLit dec M k)
    (a : K) (A : ℕ → ℕ → K × K) {m : Mem K} {s center bad z rank : ℕ × ℕ} {flag : K}
    (hl : m.Live [s, center, bad, z, rank])
    (hsz : s.1 ≠ z.1) (hsr : s.1 ≠ rank.1) (hcz : center.1 ≠ z.1)
    (hcr : center.1 ≠ rank.1) (hbz : bad.1 ≠ z.1) (hbr : bad.1 ≠ rank.1) (hzr : z.1 ≠ rank.1)
    (hA : m.store.HoldsEntries (EntryCodec.pair K) ⟨s.1, s.2, n, n, n⟩ A)
    (hc : m.store.get center.1 center.2 = some a)
    (hf : m.store.get bad.1 bad.2 = some flag) (hf₀ : dec flag = 0)
    (hcap : z.2 + 2 * (k * k) ≤ m.store.len z.1) (hRank : rank.2 < m.store.len rank.1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hq : 0 ≤ price k * u) (hSn : 1 ≤ S)
    (hinv : price k * u * S ^ 2 ≤ 1 / 8) (hΩ : 16 * S ≤ Ω)
    {V : Matrix (Fin k) (Fin k) ℂ} {d : Fin k → ℂ} (hV : IsUnit V)
    {g B η β : ℝ} (hg : 0 < g) (hB : 0 ≤ B) (hη : 0 < η)
    (hm : ∀ i, g ≤ |(d i).re|) (hsize : ∀ i, ‖d i‖ ≤ B)
    (hsteps : (B + 1) ^ 2 * Real.log (1 + pseudoConditionNumber V / η) ≤ 2 * g * 2 ^ c)
    (hroom : (k : ℝ) + 1 ≤ Ω) (hsub : u * ((k : ℝ) + 1) ≤ 1 / 8) :
    let D := Matrix.of fun i j : Fin k => if axis = 0 then A (lo + i) (lo + j) else
      ((A (lo + i) (lo + j)).2, M.neg (A (lo + i) (lo + j)).1)
    let X := decodeMatrix dec D - (dec a : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)
    let e₀ := u * specNorm X
    let H := pseudoConditionNumber V / g
    let J := 4 ^ c * (2 * H)
    let e := 36 * k * u * S + 25 * (price k * u) * S ^ 3
    let P := V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹
    let r := P.rank
    let Id := Matrix.of fun i j : Fin k => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
    X * V = V * Matrix.diagonal d → specNorm X + e₀ ≤ S →
    H * e₀ ≤ 1 / 2 → J + 2 * e ≤ S → 2 * J * e ≤ 1 / 2 →
    η + (c * (2 ^ c * (max 1 (2 * J ^ 2) * e)) + 2 ^ c * (max 1 (2 * H ^ 2) * e₀)) / 2 +
      k * (4 * u * (1 + S)) ≤ β →
    2 * (k * (specNorm P + β)) ≤ Ω → k * β + 2 * k * u * (k * (specNorm P + β)) ≤ 1 / 8 →
    ∃ Ps : Matrix (Fin k) (Fin k) (K × K),
      cutProjectorWords M (fun f => decide (dec f = 0)) qr solve mm D a c = some Ps ∧
      specNorm (P - decodeMatrix dec Ps) ≤ β ∧
      ∀ τ : Tape K, StoresSplitBasis I M τ m n lo k axis c r
        (if 0 < r * (k - r) then 2 * k * r else 0) s center bad z rank
        (if 0 < r * (k - r) then (qr (mm Ps (rangeSketchWords τ m.pos k r))).1 else Id) := by
  intro D X e₀ H J e P r Id hd hstart he₀ hJ hsmall hβ hΩr heRank
  let Y₀ := Matrix.of fun i j : Fin k =>
    (if i = j then M.sub (D i j).1 a else (D i j).1, (D i j).2)
  have hshift : specNorm (decodeMatrix dec Y₀ - X) ≤ e₀ := specNorm_sub_shiftedBlock_le hM hu a D
  have hinit : specNorm (decodeMatrix dec Y₀) ≤ S := by
    have h := specNorm_add_le (decodeMatrix dec Y₀ - X) X
    rw [sub_add_cancel] at h
    linarith
  have hId : decodeMatrix dec Id = 1 := by
    ext i j : 1
    by_cases h : i = j <;>
      simp [Id, h, Matrix.one_apply, decodeMatrix, decodeComplex, hM.zero, hone, Complex.ext_iff]
  let ok := fun f => decide (dec f = 0)
  have ht : IsTrsmErr (decodeComplex dec) (fun f => ok f = true) u 0 Ω price solve := by
    simp only [ok, decide_eq_true_eq]
    exact @htr
  obtain ⟨Y, hY, hword, hproj⟩ := exists_signProjector_of_kernel_bounds ok hM hqr ht hmul
    Id Y₀ hId hhalf hu hu1 hq hSn hinv hΩ hV hd hg hB hη hm hsize c hsteps hshift hinit
    he₀ hJ hsmall
  let Ps := halfCombine M M.sub (M.lit (1 / 2)) Id (Y c)
  have herr : specNorm (P - decodeMatrix dec Ps) ≤ β := hproj.trans hβ
  have hp : IsIdempotentElem P := by
    let Λ := Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0)
    have hΛ : Λ * Λ = Λ := by
      dsimp only [Λ]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases h : (d i).re < 0 <;> simp [h]
    have hv := Matrix.nonsing_inv_mul V ((Matrix.isUnit_iff_isUnit_det _).mp hV)
    change (V * Λ * V⁻¹) * (V * Λ * V⁻¹) = V * Λ * V⁻¹
    calc
      _ = V * (Λ * (V⁻¹ * V) * Λ) * V⁻¹ := by simp only [mul_assoc]
      _ = _ := by rw [hv, mul_one, hΛ]
  have hr : r ≤ k := by simpa only [r, Fintype.card_fin] using P.rank_le_width
  have compute (j) (hj : j ≤ c) :
      Ops.iter (fun _ => signNewtonWordStep M ok qr solve mm Id) j Y₀ = some (Y j) := by
    induction j with
    | zero => exact congrArg some hY.symm
    | succ j ih => simpa only [Ops.iter,ih (by omega),Option.bind_some] using hword j (by omega)
  refine ⟨Ps, ?_, herr, fun τ => ?_⟩
  · exact congrArg (Option.map (halfCombine M M.sub (M.lit (1/2)) Id)) (compute c le_rfl)
  exact splitBlock_writes (τ := τ) mm qr solve hS hCmp hL hCast hNat hSample hMM hQR hTR hfit
    hr a A Y hl hsz hsr hcz hcr hbz hbr hzr hA hc hf hf₀ hcap hRank (hnat _ hr) hY hword
    (fun _ hj => packed_rankGate_iff_of_projector_bound hM hone mm qr hmul hu hp le_rfl Ps
      herr hΩr heRank hroom hsub hnat hj)


open MeasureTheory ProbabilityTheory
open scoped Matrix

/-- On a visit determined before the draw, the probability that the interior cut fails
to return its rank and an accurate stored basis is at most the visit probability times
the sketch allowance. The same exact unitary witnesses the range and coupling bounds.
The execution premise is supplied for all tapes by
`NLAlib.SpectralSubdivision.exists_projector_splitBlock_writes`. -/
theorem measureReal_bad_splitBlock_le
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
    (Ps : Matrix (Fin k) (Fin k) (K × K)) {β : ℝ} (hβ : specNorm (P - decodeMatrix dec Ps) ≤ β)
    (hwrite : ∀ τ : Tape K, StoresSplitBasis I M τ m n lo k axis c r (2 * k * r) s center bad z rank
      (qr (mm Ps (rangeSketchWords τ m.pos k r))).1)
    {η p : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 ≤ price k * u) :
    let x := Real.sqrt (p / (2 * Real.exp 1 * r))
    let H := Real.sqrt 2 * (Real.sqrt 2 * (Real.sqrt k + Real.sqrt r +
      Real.sqrt (2 * Real.log (4 / p))))
    let a := specNorm (decodeMatrix dec Ps)
    let ρ := k * η
    let v := a * (H + ρ)
    let ε := price k * u
    let f := ε * max v 0
    let q := ε * max (v + f) 0
    let b := β * H + a * ρ + f + q + ε * (v + f + q)
    (∀ y : ℝ, |y| ≤ H → |y - dec (round y)| ≤ η / 2) →
    v ≤ bound → v + f ≤ bound → b < x →
    let tail := ((↑) : {i : Fin k // r ≤ i.val} → Fin k)
    μ.real (visit ∩ {ω | ¬∃ Z : Matrix (Fin k) (Fin k) (K × K),
      Z = (qr (mm Ps (rangeSketchWords (fun i t => round (ξ ω i t)) m.pos k r))).1 ∧
      StoresSplitBasis I M (fun i t => round (ξ ω i t)) m n lo k axis c r (2 * k * r)
        s center bad z rank Z ∧
      ∃ V : Matrix (Fin k) (Fin k) ℂ, HasOrthonormalCols V ∧
        specNorm (V - decodeMatrix dec Z) ≤ ε ∧
        specNorm (rangeProjector P - rangeProjector (V.submatrix id (Fin.castLE hr₁.le))) ≤ b / x ∧
        specNorm ((Vᴴ * D * V).submatrix tail (Fin.castLE hr₁.le)) ≤ 2 * (b / x) * specNorm D}) ≤
      μ.real visit * p := by
  intro x H a ρ v ε f q b hround hm₁ hm₂ hbx tail
  have := htape.isProbabilityMeasure
  have hk : r - 1 + 1 = r := Nat.sub_add_cancel hr₀
  have hmax : max k r = k := max_eq_left hr₁.le
  have hq' : 0 ≤ price (max k (max k r)) * u := by simpa only [hmax, max_self] using hq
  have hq'' : 0 ≤ price (max k r) * u := by simpa only [hmax] using hq
  have hlocal := measureReal_bad_split_basis_le htape hgauss m.pos hv dec round hmul hqr
    hr₁.le hk hP hrank D hDP Ps hβ hη hp hp1 hq' hq''
  dsimp only at hlocal
  simp only [hmax, max_self] at hlocal
  specialize hlocal hround hm₁ hm₂ hbx
  refine (measureReal_mono ?_).trans hlocal
  rintro ω ⟨hw, h⟩
  refine ⟨hw, Or.inr (Or.inr ?_)⟩
  intro hV
  exact h ⟨_,rfl,hwrite _,hV⟩

end NLAlib.SpectralSubdivision
