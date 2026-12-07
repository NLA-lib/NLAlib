/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.InitTail

/-!
# The native traversal after allocation

All four private traversal buffers are allocated from the single memory reached after
the deterministic entry. Both accurate factors survive their release.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_bad_subdivide_le` gives original-input accuracy
  for the entire native subdivision call, including both root and traversal exceptions.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision
open Ops MeasureTheory ProbabilityTheory
open scoped Matrix

private theorem accurate_after_pop {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {δ : ℝ} {m : Mem ℝ}
    (len : m.store.length = 9) (good : StoresApproxSchur id A δ m) :
    StoresApproxSchur id A δ ⟨Store.pop^[4] m.store,m.pos⟩ := by
  obtain ⟨Q,T,f,reads,rest⟩ := good
  refine ⟨Q,T,f,?_,rest⟩
  apply Eq.trans (Mem.readBlocks_eq_of_below (m := m) (Store.below_iterate_pop (L := 5) 4 len) ?_)
    reads
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> decide

private theorem eval_allocated_subdivide {K : Type} (I : Interp DenseOp (CmpTst ⊕ IdxTst) K)
    (τ : Tape K) (N L c : ℕ) (m : Mem K) (hm : m.store.length = 5) :
    let ns := [N,2*N,2,1]
    eval I τ subdivide (Env.frame [N,L,c] [(1,0),(3,0),(2,0),(4,0)]) m =
      (eval I τ (subdivideWith subdivideLevel).splitAllocations.2 (subdivisionEnv N L c)
        ⟨m.store.pushAll ns,m.pos⟩).map fun y => ⟨Store.pop^[4] y.store,y.pos⟩ := by
  intro ns
  change eval I τ (Stmt.allocs [.var 0,.const 2 * .var 0,.const 2,.const 1] _)
    (Env.frame [N,L,c] [(1,0),(3,0),(2,0),(4,0)]) m = _
  rw [eval_allocs (ns := ns) (by rfl),hm]
  rfl

/-- At the conservative schedule the complete native subdivision call succeeds to the
requested original-input accuracy except on probability at most `p`. Its caller supplies
the initialized basis, scales and status; all private buffers and every draw are internal. -/
theorem measureReal_bad_subdivide_le {W Ωs : Type} [Countable W] [MeasurableSpace Ωs]
    [MeasurableSpace W] [MeasurableSingletonClass W] {μ : Measure Ωs} {law : ℕ → Measure ℝ}
    {ξ : Ωs → Tape ℝ} (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (unif : law Stream.unif = volume.restrict (Set.Ioc 0 1))
    (round : ℝ → W) (decode : W → ℝ) (hr : Measurable round) (M : Machine ℝ)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (solve : RightUpperSolve ℝ (ℝ × ℝ))
    {u Ω : ℝ} {price : ℕ → ℝ} (hm : StdModel u id M) (one : M.lit 1 = 1)
    (half : M.lit (1 / 2) = 1 / 2) (hu : 0 ≤ u) (err : ∀ y, |decode (round y) - y| ≤ u * |y|)
    (hmul : IsMatMulErr (decodeComplex id) u 0 Ω price mm)
    (hqr : IsQRErr (decodeComplex id) u 0 Ω price qr)
    (htr : IsTrsmErr (decodeComplex id) (fun f => f = 0) u 0 Ω price solve)
    {n : ℕ} (big : 1 < n + 1) (exactN : IsExactNatLit id M (n + 1))
    {δ p : ℚ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (normA : specNorm A ≤ 1)
    (input : specNorm (B - A) ≤ 2 * (n + 1 : ℕ) * u) (m : Mem ℝ) (len : m.store.length = 5)
    (readB : HoldsMatrix (3, 0) B m.store) (flag : m.store.get 4 0 = some (M.lit 0))
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) (ℝ × ℝ)) (eye : decodeMatrix id Q = 1)
    (readQ : m.store.readBlock 2 0 (2 * ((n + 1) * (n + 1))) =
      some ((EntryCodec.pair ℝ).packFinMatrix Q)) :
    let N := n + 1
    let b := schedule?.ceilLog (64*N/(δ*p))
    let s : ℝ := 2^b
    let τ := fun ω i t => decode (round (ξ ω i t))
    let I := denseInterp M id (EntryCodec.pair ℝ) mm qr solve
    u ≤ 1 / s ^ 2500 → (∀ k ≤ N, 0 ≤ price k * u ∧ price k * u ≤ 1 / s ^ 2500) → s ^ 360 ≤ Ω →
    m.store.get 1 0 = some (1 / s ^ 4) → m.store.get 1 1 = some (8 / s ^ 102) →
    μ.real {ω | ¬∃ out, eval I (τ ω) subdivide
      (Env.frame [N,204*b,110*b] [(1,0),(3,0),(2,0),(4,0)]) m = some out ∧
      StoresApproxSchur id A δ out} ≤ p := by
  intro N b s τ I prec priceBound range gamma spacing
  let ns := [N,2*N,2,1]
  let x : Mem ℝ := ⟨m.store.pushAll ns,m.pos⟩
  have below := m.store.below_pushAll ns
  rw [len] at below
  have length : x.store.length = 9 := by
    change (m.store.pushAll ns).length = 9
    rw [Store.length_pushAll,len]
    rfl
  have cap (i : ℕ) (hi : i < 4) := m.store.len_pushAll ns i hi
  rw [len] at cap
  let F := denseFunctions M (EntryCodec.pair ℝ) mm qr (solve := solve)
  obtain ⟨scalar,lit,mul,qrOp,sample,cmp,nat⟩ := denseInterp_contracts M id (EntryCodec.pair ℝ)
    mm qr solve
  have cast : IsDimensionCast M I := Interp.ofFns_isFn (Tst := CmpTst ⊕ IdxTst) F .total
    (.index .toScalar) AnyOperands
  have copy : IsIndexCopy I := Interp.ofFns_isFn (Tst := CmpTst ⊕ IdxTst) F .total
    (.index .copy) AnyOperands
  have tr : IsMatrixTrsm (EntryCodec.pair ℝ) solve I := Interp.ofFns_isFn
    (Tst := CmpTst ⊕ IdxTst) F .total (.matrix .trsm) AnyOperands
  have init := measureReal_bad_subdivisionInit_le ht hg unif M hm hu round hr decode err
    scalar lit cast sample big hδ hδ' hp hp' A B normA input x (by omega)
    ((cap 0 (by decide)).ge) ((cap 1 (by decide)).ge) ((cap 2 (by decide)).ge)
    (show 0 < x.store.len 8 from (cap 3 (by decide)).ge)
    (readB.of_below below (by decide)) (((below 4 (by decide)).2 0).trans flag) Q eye
    ((below.readBlock (by decide : 2 < 5) _ _).trans readQ)
    prec (((below 1 (by decide)).2 0).trans gamma) (((below 1 (by decide)).2 1).trans spacing)
  have bound := measureReal_bad_traversal_le ht hg round decode hr F (I := I) rfl hm one half
    scalar cmp lit copy cast nat sample mul qrOp tr hmul hqr htr hδ hδ' hp hp' normA x exactN
    hu (fun y => by rw [abs_sub_comm]; exact err y) _ prec priceBound range init
  have := ht.isProbabilityMeasure
  refine (measureReal_mono ?_).trans (bound.trans ?_)
  · intro ω fail
    rintro ⟨out,run,accurate⟩
    apply fail
    have shape := (Store.shape_eq_iff.mp (shape_store_of_run run)).1
    refine ⟨_,?_,accurate_after_pop (shape.trans length) accurate⟩
    rw [eval_allocated_subdivide I (τ ω) N (204*b) (110*b) m len]
    change (eval I (τ ω) _ _ x).map _ = _
    change eval I (τ ω) (subdivideWith subdivideLevel).splitAllocations.2
      (subdivisionEnv N (204*b) (110*b)) x = some out at run
    rw [run,Option.map_some]
  · have total := conservativeSchedule_failure_budget (Nat.succ_pos n) hδ hδ' hp hp'
    change (p:ℝ)/8 + 2/s^40 + (N:ℝ)/s^3 + ((conservativeSchedule N δ p).depth : ℝ)*N/s^6 ≤ p
      at total
    change 2/s^40 + (p:ℝ)/8 + (N:ℝ)/s^3 +
      ((conservativeSchedule N δ p).depth : ℝ) * (N * (1/s^6)) ≤ p
    apply le_trans (le_of_eq _) total
    ring

end NLAlib.SpectralSubdivision
