/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Advance

/-!
# Conditional propagation of the full native state

At the conservative schedule every numerical bound and every shifted eigenspace needed
by a native level follow from its incoming state and the fixed input requests.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_bad_state_advance_le` bounds failure to return
  the next complete subdivision invariant on the actual native level.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision
open Ops MeasureTheory ProbabilityTheory
open scoped Matrix

/-- The full stored invariant propagates with conditional failure probability at most
`N/s^6` per level. The dimension and accuracy schedule supplies the cut and all error
budgets, including for the last round. -/
theorem measureReal_bad_state_advance_le {K Ωs : Type} [Inhabited K] [MeasurableSpace Ωs]
    {μ : Measure Ωs} {law : ℕ → Measure ℝ} {ξ : Ωs → Tape ℝ} (ht : IsTapeLaw law μ ξ)
    (gauss : law Stream.gauss = gaussianReal 0 1)
    {M : Machine K} {dec : K → ℝ} (round : ℝ → K) {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {mm : MatMulMap (K × K)} {qr : QRMap (K × K)} {solve : RightUpperSolve K (K × K)}
    {u Ω : ℝ} {price : ℕ → ℝ} (hm : StdModel u dec M) (one : dec (M.lit 1) = 1)
    (half : dec (M.lit (1 / 2)) = 1 / 2) (hS : IsScalar M I) (cmp : IsCmp dec I)
    (lit : IsIndexLit M I) (copy : IsIndexCopy I) (cast : IsDimensionCast M I)
    (nat : IsToNat dec I) (sample : IsSample I) (mul : IsMatrixMul (EntryCodec.pair K) mm I)
    (qrOp : IsMatrixQR (EntryCodec.pair K) qr I) (tr : IsMatrixTrsm (EntryCodec.pair K) solve I)
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω price mm)
    (hqr : IsQRErr (decodeComplex dec) u 0 Ω price qr)
    (htr : IsTrsmErr (decodeComplex dec) (fun f => dec f = 0) u 0 Ω price solve)
    {n j : ℕ} {δ p : ℚ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (normA : specNorm A ≤ 1)
    (m : Mem K) (length : 8 < m.store.length) (sz : n + 1 ≤ m.store.len 5)
    (ce : 2 * (n + 1) ≤ m.store.len 6) (done : 0 < m.store.len 8)
    (exactN : IsExactNatLit dec M (n + 1)) (hu : 0 ≤ u)
    (hround : ∀ y, |y - dec (round y)| ≤ u * |y|)
    {E : Set Ωs} (past : MeasurableSet[Tape.past ξ m.pos] E) :
    let N := n + 1
    let b := schedule?.ceilLog (64 * N / (δ * p))
    let s : ℝ := 2 ^ b
    ∀ (root : SubdivisionRoot dec A s δ u), LevelState (M := M) root j m.store →
    ∀ ax : Fin 2, ax.val = j - 2 * (j / 2) → j < (conservativeSchedule N δ p).depth →
    u ≤ 1 / s ^ 2500 → (∀ k ≤ N, 0 ≤ price k * u ∧ price k * u ≤ 1 / s ^ 2500) → s ^ 360 ≤ Ω →
    μ.real (E ∩ {ω | ¬Writes .total I (fun i t => round (ξ ω i t)) subdivideLevel
      (Env.frame [N,ax,110*b] [(3,0),(2,0),(5,0),(6,0),(7,0),(4,0),(8,0)])
      (fun h _ => 2 ≤ h ∧ h ≤ 8) (fun out => Nonempty (LevelState (M := M) root (j+1)
        out.store)) m}) ≤ μ.real E * (N * (1 / s ^ 6)) := by
  intro N b s root D ax native cap prec q hΩ
  have := ht.isProbabilityMeasure
  have hn : 0 < N := Nat.succ_pos n
  obtain ⟨hs,hnS,_,_,maxDepth⟩ := conservativeSchedule_scale_bounds hn hδ hδ' hp hp'
  change 256 ≤ s at hs
  have budget (t : ℕ) (within : t ≤ (conservativeSchedule N δ p).depth) :
      let e := 34 * t * (N : ℝ) / s ^ 150
      e ≤ (δ : ℝ) / 4 ∧ 6 * t / s ^ 2500 ≤ (δ : ℝ) / 8 ∧
      e ≤ (1 / s ^ 101) / (16 * N * s ^ 31) ∧ 16 * s ^ 31 * e ≤ 1 / s ^ 105 :=
    conservativeSchedule_accuracy_budget hn hδ hδ' hp hp' within
  have limits := budget j cap.le
  have next := budget (j+1) (Nat.succ_le_of_lt cap)
  dsimp only at limits next
  have dim : (N : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
  simp only [dim,Nat.cast_add,Nat.cast_one,mul_assoc (16 : ℝ)] at limits next
  have hδr : (δ : ℝ) < 1 / 2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hδ'
  have rootSize : specNorm root.matrix ≤ 3 / 2 := by
    have diff := root.error
    rw [specNorm_sub_comm] at diff
    have t := specNorm_add_le (root.matrix-A) A
    rw [sub_add_cancel] at t
    linarith
  have back : 34 * j * ((n:ℝ)+1) / s ^ 150 ≤ 1/2 := by linarith [limits.1]
  have size : specNorm (decodeMatrix dec D.T) ≤ 2 := by linarith [D.tracked.specNorm_le_add]
  have jcap : j < 204*b := cap
  have axCap : axisDepth j ax < 102*b := by
    fin_cases ax <;> simp [axisDepth] at native ⊢ <;> omega
  have axLe : axisDepth j ax ≤ j := by unfold axisDepth; split <;> omega
  have axS : (axisDepth j ax : ℝ) ≤ s ^ 2 :=
    (Nat.cast_le.mpr (axLe.trans cap.le)).trans maxDepth
  obtain ⟨cut,compatible⟩ := D.cuts hm hu half ax hs rfl prec axCap axS
    limits.2.2.2 size
  let C := EntryCodec.pair K
  have operand : m.store.HoldsEntries C ⟨3,0,N,N,N⟩ (matrixEntriesAt D.T) := by
    apply Store.holdsEntries_of_readBlock_packMatrix rfl
    rw [← C.packFinMatrix_eq_packMatrix, matrixEntriesAt_matrix]
    simpa only [Nat.mul_comm 2] using D.readT
  have bound := measureReal_bad_conservative_level_le ht gauss round hm one half hS cmp lit copy
    cast nat sample mul qrOp tr hmul hqr htr hn exactN length ax _ D.Q (matrixEntriesAt D.T)
    D.partition D.span D.slot D.used D.centers sz ce D.readQ operand (D.radii ax) done D.flag
    D.sizes
    D.readCenters cut past hround hu hs rfl hnS prec q hΩ
  apply (measureReal_mono ?_).trans bound
  rintro ω ⟨inE,fail⟩
  refine ⟨inE, fun run => fail (run.mono le_rfl ?_)⟩
  intro out _ result
  obtain ⟨R,output⟩ := result
  rw [matrixEntriesAt_matrix] at output
  exact D.of_output hm one hs hmul q hΩ rootSize (by linarith [limits.2.1]) back ax native
    compatible R output limits.2.2.2
    next.2.2.2 (by simpa only [mul_assoc (16 : ℝ)] using next.2.2.1)

end NLAlib.SpectralSubdivision
