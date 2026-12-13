/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.UpLevelWork
public import NLAlib.Eigensolvers.SpectralBisection.UpOperationCount

/-!
# Instruction count at one upward spectral bisection level

The level allocates two scalar shift words, computes the shifts, then runs the scan priced
at the selected orders. Allocation, scalar instructions and the scan frame have constant
cost at each level.

## Main results

* `NLAlib.SpectralBisection.upLevel_operationCount_sum_le`: per-slot costs with level overhead.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops

local notation "Rs" => ResourceModel DenseOp (CmpTst ⊕ IdxTst)
local notation "direct" => Dense.resources (fun _ _ => 0) (fun _ _ => 0)
local notation "State" => Reference.State DenseOp (CmpTst ⊕ IdxTst)

private theorem cost_call {K : Type} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {τ : Tape K} {R : Rs} {a b : State K} {ρ : Env} {s : Stmt DenseOp (CmpTst ⊕ IdxTst)}
    {n C : ℕ} (hlen : ρ.idx.length = n)
    (hp : s.instrument.countPoly ((List.range n).map CountPoly.var) = [(C, [])])
    (hr : Reference.instrumented I R τ s ρ a = some b) :
    (direct).work b.cost ≤ (direct).work a.cost + C := by
  have h := evalCounted_weight_le_countPoly
    (Sum.elim (direct).operationWork (fun (_ : Bookkeeping) _ => 1))
    (fun (_ : CmpTst ⊕ IdxTst) _ => 1) (fun o ds => by cases o with
      | inl o => cases o <;> simp [Dense.resources]
      | inr o => exact le_rfl) (fun _ _ => le_rfl) hr
  simpa [ResourceModel.work, Dense.resources, hlen, hp, CountPoly.eval_cons,
    CountPoly.eval_nil, CountPoly.monoEval,
    List.map_nil, List.prod_nil, mul_one, add_zero] using h

section

variable {K Su Sg : Type} [Inhabited K] {M : Machine K} {dec : K → ℝ}
  (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (unif : K → Su → K) (normal : Sg → K × K)
  {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I) (hQ : IsToNat dec I)
  (hMM : IsMatrixMul (EntryCodec.pair K) mm I) {τ : Tape K} {m : Mem K}
  {n d : ℕ} {R : K} {ma lv ua qa ea sz kd kp c : ℕ × ℕ}
  (ks : ℕ → ℕ) (ws : ℕ → K) (steps : ∀ lo, EighStep K (ks lo))
  (children : (lo : ℕ) → (b : Bool) →
    Matrix (Fin ((steps lo).childSize b)) (Fin ((steps lo).childSize b)) (K × K) ×
      (Fin ((steps lo).childSize b) → K))
  (hl : m.Live [lv, ua, qa, ea, sz, kd, kp, c, ma])
  (hR : m.store.get lv.1 (lv.2 + 2 * d) = some R)
  (hTwo : m.store.get c.1 (c.2 + 1) = some (M.lit 2))
  (hSizes : m.store.HoldsVec sz.1 (sz.2 + n * d) n ws)
  (hDecode : ∀ lo < n, dec (ws lo) = ks lo) (hBound : ∀ lo < n, ks lo ≤ n - lo)
  (hSteps : ∀ lo < n, 0 < ks lo → StoresStep M R n d lo ma ua qa ea sz kd kp (steps lo) m)
  (hChildren : ∀ lo < n, 0 < ks lo → ∀ b, (steps lo).HasChild b →
    StoresResult n (d + 1) ((steps lo).childSlot lo b) ua ea (children lo b) m.store)
  (hLit : IsExactNatLit dec M (max n 4))
  (hRoom : ∀ lo < n, m.Room (resultOperands n d lo ua ea) (resultLengths (ks lo)))
  (hApart : ∀ lo < n, Fp.Apart
    (upNodeRegions n d lo ua qa ea kd kp (m.store.length, 0)) (upNodeRegionLengths n (ks lo)))
  (hSizesProtect : Fp.Disj (resultLevelFootprint n d ks ua ea)
    (Store.inBlock sz.1 (sz.2 + n * d) n))
  (hForward : ∀ j lo, j < lo → lo < n → 0 < ks lo →
    Fp.Disj (Fp.blocks (resultOperands n d j ua ea) (resultLengths (ks j)))
      (Fp.blocks (stepOutputs n d lo ma ua qa ea sz kd kp (steps lo))
        (stepOutputLengths (steps lo))))
  (hChildProtect : ∀ lo < n, ∀ b, (steps lo).HasChild b →
    Fp.Disj (resultLevelFootprint n d ks ua ea)
      (Fp.blocks (resultOperands n (d + 1) ((steps lo).childSlot lo b) ua ea)
        (resultLengths ((steps lo).childSize b))))

include mm qr unif normal hS hQ hMM hl hR hTwo hSizes hDecode hBound hSteps hChildren hLit
  hRoom hApart hSizesProtect hForward hChildProtect in
private theorem body_count (resources : Rs)
    {a b : State K} (ha : a.cur ≤ a.peak)
    (hLength : a.mem.store.length = m.store.length + 1)
    (hT : a.mem.store.len m.store.length = 2)
    (hBelow : Store.Below m.store.length m.store a.mem.store)
    (hr : Reference.instrumented I resources τ upLevelBody
      ⟨(Env.frame [n, d] [lv, ua, qa, ea, sz, kd, kp, c]).idx,
        (Env.frame [n, d] [lv, ua, qa, ea, sz, kd, kp, c]).buf ++ [m.store.length]⟩ a = some b) :
    (direct).work b.cost ≤ (direct).work a.cost + 100 +
      ∑ lo ∈ Finset.range n, (40 * (ks lo) ^ 2 + 48 * ks lo + 453) := by
  simp only [Mem.live_cons, Mem.live_nil, and_true] at hl
  let ρ := Env.frame [n, d] [lv, ua, qa, ea, sz, kd, kp, c]
  let ρt : Env := ⟨ρ.idx, ρ.buf ++ [m.store.length]⟩
  let v : ℕ → K := fun i => if i = 0 then M.div R (M.lit 2) else M.neg (M.div R (M.lit 2))
  let scalar : Stmt DenseOp (CmpTst ⊕ IdxTst) :=
    Stmt.scalarBlock (upLevelShiftInstructions.map ScalarIns.lift)
  have hR₀ := ((hBelow lv.1 hl.1).2 (lv.2 + 2 * d)).trans hR
  have hTwo₀ := ((hBelow c.1 hl.2.2.2.2.2.2.2.1).2 (c.2 + 1)).trans hTwo
  have hev : ScalarIns.evalBlock M.eval ρt upLevelShiftInstructions a.mem.store.cellFn =
      some ((List.range 2).map fun i => ((m.store.length, 0 + i), v i)) := by
    simp [upLevelShiftInstructions, v, ρt, ρ, ScalarIns.evalBlock, Operand.evalList, Operand.eval,
      Env.frame,
      IExp.eval, Store.cellFn, Machine.eval, hR₀, hTwo₀, List.range_succ]
  have hCall := writes_machineScalarBlock_readBlock (τ := τ) (m := a.mem)
    (z := (m.store.length, 0)) (n := 2) (v := v) hS hev
    (by simpa only [Nat.zero_add] using le_of_eq hT.symm)
  dsimp only [upLevelBody, upLevel, Stmt.splitAllocations, Stmt.alloc] at hr
  rw [Reference.instrumented_seq I resources τ _ _ _ _ ha] at hr
  obtain ⟨a₁, h₁, hr⟩ := Option.bind_eq_some_iff.mp hr
  have ha₁ := Reference.consistent_of_evalCounted h₁ ha
  rw [Reference.instrumented_seq I resources τ _ _ _ _ ha₁] at hr
  obtain ⟨a₂, h₂, hr⟩ := Option.bind_eq_some_iff.mp hr
  have ha₂ := Reference.consistent_of_evalCounted h₂ ha₁
  have h₁' := run_of_exec h₁
  have h₂' := run_of_exec h₂
  rw [run_instrument] at h₁' h₂'
  have hs : eval I τ scalar ρt a.mem = some a₂.mem := by
    change ((eval I τ _ _ a.mem).bind (eval I τ _ _)) = some a₂.mem
    exact Option.bind_eq_some_iff.mpr ⟨a₁.mem, h₁', h₂'⟩
  obtain ⟨m₂, hm₂, hpost⟩ := hCall
  obtain rfl := Option.some.inj (hm₂.symm.trans hs)
  obtain ⟨hfr, hp, hshift⟩ := hpost
  have hw₁ := cost_call (n := 10) (C := 13) rfl (by kernel_rfl) h₁
  have hw₂ := cost_call (n := 10) (C := 5) rfl (by kernel_rfl) h₂
  have hBelow₂ := hBelow.trans (hfr.below_of_above (L := m.store.length) (by
    rintro z i ⟨rfl, _, _⟩
    exact le_rfl))
  have hSizes₂ := hBelow₂.keep (Store.readsOnly_holdsVec _ _ _ _) (by
    rintro z i ⟨rfl, _, _⟩
    exact hl.2.2.2.2.1) hSizes
  have hShifts : a₂.mem.store.readBlock m.store.length 0 2 =
      some [M.div R (M.lit 2), M.neg (M.div R (M.lit 2))] := by
    simpa [v, List.range_succ] using hshift
  have hrNodes := instrumented_frame_body (d := [n, d])
    (xs := [ua, qa, ea, sz, kd, kp, (m.store.length, 0)]) rfl rfl ha₂ hr
  have hn := upNodes_operationCount_le_of_exec mm qr unif normal hS hQ hMM ks ws steps children
    (by room) hSizes₂ hDecode hBound
    (fun lo hlo hpos => (hSteps lo hlo hpos).of_below hBelow₂
      (live_stepOutputs (m := m) (by room) (steps lo)))
    (fun lo hlo hpos b hb => (hChildren lo hlo hpos b hb).of_below hBelow₂
      hl.2.1 hl.2.2.2.1) hLit hShifts (fun lo hlo => ?_) hApart hSizesProtect ?_
    hForward hChildProtect resources (a := Reference.charge _ a₂) rfl ha₂ hrNodes
  · simp only [Reference.charge] at hn hw₁ hw₂
    rw [map_add] at hn hw₁ hw₂
    have hframe : (direct).work (Reference.dimensions [.var 0, .var 1] +
        Reference.operands [⟨1, .var 3⟩, ⟨2, .var 4⟩, ⟨3, .var 5⟩, ⟨4, .var 6⟩,
          ⟨5, .var 7⟩, ⟨6, .var 8⟩, ⟨8, .const 0⟩] + Reference.core .frame) = 17 := by
      simp [Reference.dimensions, Reference.operands, Reference.index, Reference.core,
        ResourceModel.work, Count.one, Count.lift_single, Dense.resources]
    rw [hframe] at hn
    have hseq : (direct).work (Reference.core .sequence) = 1 := by
      simp [Reference.core, ResourceModel.work, Count.one, Count.lift_single, Dense.resources]
    rw [hseq] at hw₁ hw₂
    omega
  · rw [Mem.room_eq_of_below hBelow₂ (by
      intro z hz
      simp only [resultOperands, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hl.2.1
      · exact hl.2.2.2.1)]
    exact hRoom lo hlo
  · exact (disj_resultLevelFootprint_above hl.2.1 hl.2.2.2.1).mono le_rfl
      (fun z i h => by rcases h with ⟨rfl, _, _⟩; exact le_rfl)

include mm qr unif normal hS hQ hMM hl hR hTwo hSizes hDecode hBound hSteps hChildren hLit
  hRoom hApart hSizesProtect hForward hChildProtect in
/-- One instrumented upward level has constant overhead in addition to the quadratic
reconstruction charges at the actual stored node orders. -/
theorem upLevel_operationCount_sum_le (resources : Rs)
    {a b : State K} (hmem : a.mem = m) (ha : a.cur ≤ a.peak)
    (hr : Reference.instrumented I resources τ upLevel
      (Env.frame [n, d] [lv, ua, qa, ea, sz, kd, kp, c]) a = some b) :
    (direct).work b.cost ≤ (direct).work a.cost + 103 +
      ∑ lo ∈ Finset.range n, (40 * (ks lo) ^ 2 + 48 * ks lo + 453) := by
  subst m
  rw [show (upLevel : Stmt DenseOp (CmpTst ⊕ IdxTst)) = .allocAs .cell (.const 2) upLevelBody
    from rfl, Reference.instrumented_allocAs I resources τ _ _ _ _ _ ha rfl] at hr
  obtain ⟨final, he, rfl⟩ := Option.map_eq_some_iff.mp hr
  have hw := body_count (m := a.mem) mm qr unif normal hS hQ hMM ks ws steps children
    hl hR hTwo hSizes hDecode hBound hSteps hChildren hLit
    hRoom hApart hSizesProtect hForward hChildProtect resources (Nat.le_max_right _ _)
    (Store.length_push _ _) (Store.len_push_top _ _) (Store.below_push _ _) he
  simp [Reference.allocated, Reference.released, Reference.charge, map_add, Reference.core,
    Reference.index, ResourceModel.work, Count.one, Count.lift_single, Dense.resources] at hw ⊢
  omega

end

end NLAlib.SpectralBisection
