/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.ScheduledCut
public import NLAlib.Eigensolvers.SpectralSubdivision.Visit

/-!
# Probability of a complete native visit

A visit allocates its own cut workspace and installs the resulting child metadata
and basis in the level buffers. Its statistical charge remains the charge of the
sketch drawn at that parent.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_bad_conservative_visit_le` bounds failure
  of the whole visit, including the rank read and installation of both children.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops MeasureTheory ProbabilityTheory
open scoped Matrix

/-- On every tape the scheduled visit installs the basis determined by its parent
and its own sketch. All other contents of the scratch store are immaterial. -/
theorem conservative_visit_basis {K : Type} [Inhabited K] {M : Machine K}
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
    {n lo k b basis : ℕ} (hfit : lo + k ≤ n) (hnat : IsExactNatLit dec M k)
    (ax : Fin 2) (v : Fin 2 → K) (w : K) (A : ℕ → ℕ → K × K) {m : Mem K}
    (hbasis : 8 < basis) (hl : basis < m.store.length)
    (hsz : n ≤ m.store.len 5) (hc : 2 * n ≤ m.store.len 6) (hB : 2 * (n * n) ≤ m.store.len basis)
    (hA : m.store.HoldsEntries (EntryCodec.pair K) ⟨3, 0, n, n, n⟩ A)
    (hv₀ : m.store.readBlock 6 (2 * lo) 2 = some (List.ofFn v))
    (hw : m.store.get 7 ax = some w) {flag : K} (hf : m.store.get 4 0 = some flag)
    (hf₀ : dec flag = 0)
    (hu : 0 ≤ u) (hq : 0 ≤ price k * u) {scl : ℝ} (hs : 256 ≤ scl)
    (hb : scl = (2 : ℝ) ^ b) (hk : (k : ℝ) ≤ scl)
    (huS : u ≤ 1 / scl ^ 2500) (hqS : price k * u ≤ 1 / scl ^ 2500) (hΩ : scl ^ 360 ≤ Ω)
    {V : Matrix (Fin k) (Fin k) ℂ} {d : Fin k → ℂ} (hV : IsUnit V)
    (hK : pseudoConditionNumber V ≤ 2 * scl ^ 31) (hm : ∀ i, 1 / scl ^ 105 ≤ |(d i).re|) :
    let c := 110 * b
    let D := Matrix.of fun i j : Fin k => if ax.val = 0 then A (lo + i) (lo + j) else
      ((A (lo + i) (lo + j)).2, M.neg (A (lo + i) (lo + j)).1)
    let X := decodeMatrix dec D - (dec (v ax) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)
    let P := V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹
    let r := P.rank
    X * V = V * Matrix.diagonal d → specNorm X ≤ 10 →
    let draws := if 0 < r * (k-r) then 2*k*r else 0
    ∀ τ, ∃ Z, cutBasisWords M (fun f => decide (dec f = 0)) qr solve mm D (v ax) c r τ m.pos =
      some Z ∧ StoresVisit I M τ m n lo k c r draws basis ax v w Z := by
  intro c D X P r hd hsize draws τ
  have hr : r ≤ k := by simpa only [Fintype.card_fin] using P.rank_le_width
  let st := m.store.pushAll [2*k*k,1]
  let x : Mem K := ⟨st,m.pos⟩
  let b₀ := m.store.length
  have old : Store.Below b₀ m.store st := Store.below_pushAll _ _
  have lx : st.length = b₀+2 := Store.length_pushAll _ _
  have cap := Store.len_pushAll m.store [2*k*k,1]
  have cz := cap 0 (by simp)
  have cr := cap 1 (by simp)
  change st.len b₀ = 2*k*k at cz
  change st.len (b₀+1) = 1 at cr
  have Ax : st.HoldsEntries (EntryCodec.pair K) ⟨3, 0, n, n, n⟩ A :=
    old.keep (Store.readsOnly_holdsEntries _ _ _ le_rfl) (fun b _ h => by
      have eq : b = 3 := h.1
      omega) hA
  have c₀ := Store.get_of_readBlock hv₀ ax.isLt default
  have e : (List.ofFn v).getD ax default = v ax := by fin_cases ax <;> rfl
  rw [e] at c₀
  have hx := ((old 6 (by omega)).2 _).trans c₀
  have fx := ((old 4 (by omega)).2 0).trans hf
  obtain ⟨Ps,compute,_,writes⟩ := exists_projector_conservative_splitBlock (m := x) (s := (3,0))
    (center := (6,2*lo+ax)) (bad := (4,0)) (z := (b₀,0)) (rank := (b₀+1,0)) (axis := ax)
    hM hone hhalf hS hCmp hL hCast hNat hSample hMM hQR hTR hmul hqr htr
    hfit hnat (v ax) A (by room [x,b₀]) (by change 3 ≠ b₀; omega) (by change 3 ≠ b₀+1; omega)
    (by change 6 ≠ b₀; omega) (by change 6 ≠ b₀+1; omega)
    (by change 4 ≠ b₀; omega) (by change 4 ≠ b₀+1; omega) (by change b₀ ≠ b₀+1; omega)
    Ax hx fx hf₀ (by change 0+2*(k*k) ≤ st.len b₀; rw [cz]; simp [Nat.mul_assoc])
    (by change 0 < st.len (b₀+1); omega) hu hq hs hb hk huS hqS hΩ hV hK hm hd hsize
  change cutProjectorWords M (fun f => decide (dec f = 0)) qr solve mm D (v ax) c =
    some Ps at compute
  refine ⟨_, ?_,visitBlock_writes dec hL hS hCmp hNat hM.zero ax hr hnat hfit hbasis hl
    hsz hc hB v w hv₀ hw _ (writes τ)⟩
  simp only [cutBasisWords,compute,Option.map_some]
  rfl

/-- Each reached, separated parent incurs at most its probability of being
reached times the per-sketch budget. Successful visits install the true rank,
both occupied children and the local near-unitary basis in the assembled buffer.
[Colbrook2026, Sections 5–7]. -/
theorem measureReal_bad_conservative_visit_le {K : Type} [Inhabited K] {M : Machine K}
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
    {n lo k b basis : ℕ} (hfit : lo + k ≤ n) (hnat : IsExactNatLit dec M k)
    (ax : Fin 2) (v : Fin 2 → K) (w : K) (A : ℕ → ℕ → K × K) {m : Mem K}
    (hbasis : 8 < basis) (hl : basis < m.store.length)
    (hsz : n ≤ m.store.len 5) (hc : 2 * n ≤ m.store.len 6) (hB : 2 * (n * n) ≤ m.store.len basis)
    (hA : m.store.HoldsEntries (EntryCodec.pair K) ⟨3, 0, n, n, n⟩ A)
    (hv₀ : m.store.readBlock 6 (2 * lo) 2 = some (List.ofFn v))
    (hw : m.store.get 7 ax = some w) {flag : K} (hf : m.store.get 4 0 = some flag)
    (hf₀ : dec flag = 0)
    {visit : Set Ωs} (hv : MeasurableSet[Tape.past ξ m.pos] visit)
    (hround : ∀ y, |y - dec (round y)| ≤ u * |y|)
    (hu : 0 ≤ u) (hq : 0 ≤ price k * u) {scl : ℝ} (hs : 256 ≤ scl)
    (hb : scl = (2 : ℝ) ^ b) (hk : (k : ℝ) ≤ scl)
    (huS : u ≤ 1 / scl ^ 2500) (hqS : price k * u ≤ 1 / scl ^ 2500) (hΩ : scl ^ 360 ≤ Ω)
    {V : Matrix (Fin k) (Fin k) ℂ} {d : Fin k → ℂ} (hV : IsUnit V)
    (hK : pseudoConditionNumber V ≤ 2 * scl ^ 31) (hm : ∀ i, 1 / scl ^ 105 ≤ |(d i).re|) :
    let c := 110 * b
    let D := Matrix.of fun i j : Fin k => if ax.val = 0 then A (lo + i) (lo + j) else
      ((A (lo + i) (lo + j)).2, M.neg (A (lo + i) (lo + j)).1)
    let X := decodeMatrix dec D - (dec (v ax) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)
    let P := V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹
    let r := P.rank
    X * V = V * Matrix.diagonal d → specNorm X ≤ 10 →
    have hr : r ≤ k := by simpa only [Fintype.card_fin] using P.rank_le_width
    let draws := if 0 < r * (k-r) then 2*k*r else 0
    μ.real (visit ∩ {ω | ¬∃ Z : Matrix (Fin k) (Fin k) (K × K),
      cutBasisWords M (fun f => decide (dec f = 0)) qr solve mm D (v ax) c r
        (fun i t => round (ξ ω i t)) m.pos = some Z ∧
      StoresVisit I M (fun i t => round (ξ ω i t)) m n lo k c r draws basis ax v w Z ∧
      ∃ U : Matrix (Fin k) (Fin k) ℂ, HasOrthonormalCols U ∧
        specNorm (U - decodeMatrix dec Z) ≤ price k * u ∧
        specNorm (rangeProjector P - rangeProjector (U.submatrix id (Fin.castLE hr))) ≤
          1 / scl ^ 150 ∧
        specNorm ((Uᴴ * decodeMatrix dec D * U).submatrix
          ((↑) : {i : Fin k // r ≤ i.val} → Fin k) (Fin.castLE hr)) ≤
          2 * (1 / scl ^ 150) * specNorm (decodeMatrix dec D)}) ≤
      μ.real visit * (1 / scl ^ 6) := by
  intro c D X P r hd hsize hr draws
  let st := m.store.pushAll [2*k*k,1]
  let x : Mem K := ⟨st,m.pos⟩
  let b₀ := m.store.length
  have old : Store.Below b₀ m.store st := Store.below_pushAll _ _
  have lx : st.length = b₀+2 := Store.length_pushAll _ _
  have cap := Store.len_pushAll m.store [2*k*k,1]
  have cz := cap 0 (by simp)
  have cr := cap 1 (by simp)
  change st.len b₀ = 2*k*k at cz
  change st.len (b₀+1) = 1 at cr
  have Ax : st.HoldsEntries (EntryCodec.pair K) ⟨3, 0, n, n, n⟩ A :=
    old.keep (Store.readsOnly_holdsEntries _ _ _ le_rfl) (fun b _ h => by
      have eq : b = 3 := h.1
      omega) hA
  have c₀ := Store.get_of_readBlock hv₀ ax.isLt default
  have e : (List.ofFn v).getD ax default = v ax := by fin_cases ax <;> rfl
  rw [e] at c₀
  have hx := ((old 6 (by omega)).2 _).trans c₀
  have fx := ((old 4 (by omega)).2 0).trans hf
  have localBound := measureReal_bad_conservative_cut_le (m := x) (s := (3,0))
    (center := (6,2*lo+ax)) (bad := (4,0)) (z := (b₀,0)) (rank := (b₀+1,0)) (axis := ax)
    htape hgauss round hM hone hhalf hS hCmp hL hCast hNat hSample hMM hQR hTR hmul hqr htr
    hfit hnat (v ax) A (by room [x,b₀]) (by change 3 ≠ b₀; omega) (by change 3 ≠ b₀+1; omega)
    (by change 6 ≠ b₀; omega) (by change 6 ≠ b₀+1; omega)
    (by change 4 ≠ b₀; omega) (by change 4 ≠ b₀+1; omega) (by change b₀ ≠ b₀+1; omega)
    Ax hx fx hf₀ (by change 0+2*(k*k) ≤ st.len b₀; rw [cz]; simp [Nat.mul_assoc])
    (by change 0 < st.len (b₀+1); omega) hv hround hu hq hs hb hk huS hqS hΩ hV hK hm hd hsize
  have := htape.isProbabilityMeasure
  refine (measureReal_mono ?_).trans localBound
  rintro ω ⟨reach,fail⟩
  refine ⟨reach, ?_⟩
  rintro ⟨Z,eq,cut,geom⟩
  exact fail ⟨Z,eq,visitBlock_writes dec hL hS hCmp hNat hM.zero ax hr hnat hfit hbasis hl
    hsz hc hB v w hv₀ hw Z cut,geom⟩

end NLAlib.SpectralSubdivision
