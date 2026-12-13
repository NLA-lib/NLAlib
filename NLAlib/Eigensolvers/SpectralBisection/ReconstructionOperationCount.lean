/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.LevelOperationCount
public import NLAlib.Eigensolvers.SpectralBisection.UpLevelReference
public import NLAlib.Eigensolvers.SpectralBisection.UpwardArenaWork

/-!
# Instruction count for reverse-depth reconstruction

At each level, the disjoint node intervals bound the sum of squared orders by the root
order squared. The scan also pays a constant per arena slot and per loop round.

## Main results

* `NLAlib.SpectralBisection.upwardPass_operationCount_le_reference`: direct operations
  of the instrumented reverse pass.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops

local notation "Rs" => ResourceModel DenseOp (CmpTst ⊕ IdxTst)
local notation "direct" => Dense.resources (fun _ _ => 0) (fun _ _ => 0)
local notation "Work" => ResourceModel.work direct
local notation "State" => Reference.State DenseOp (CmpTst ⊕ IdxTst)

section Reference

variable {K Su Sg : Type} [Inhabited K] (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K))
  (qr : QRMap (K × K)) (n base fuel : ℕ) (R0 eps beta : K) (ell : ℕ)
  (A : Matrix (Fin n) (Fin n) (K × K)) (d budget : ℕ) (τ : Tape K)

local notation "F" => tapeMachine M dec mm qr n base τ
local notation "X" => nodeAtSlot F n fuel R0 beta (EighNode.mk n A R0 eps ell) d
local notation "ST" => (fun lo => eighStep F n fuel R0 beta (EighNode.A (X lo))
  (EighNode.R (X lo)) (EighNode.ε (X lo)) (EighNode.ℓ (X lo)) (eighTapeSample n d lo))
local notation "KS" => (fun lo => EighNode.k (X lo))

/-- Disjoint node orders bound the instruction count of an entire level. -/
theorem upLevel_operationCount_le_reference (unif : K → Su → K) (normal : Sg → K × K)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I) (hQ : IsToNat dec I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) {m : Mem K}
    {ma lv ua qa ea sz kd kp c : ℕ × ℕ}
    (hLevel : StoresLevel M F n fuel R0 beta ⟨n, A, R0, eps, ell⟩ d ma sz lv m)
    (hRecords : StoresRecords M F n fuel R0 beta ⟨n, A, R0, eps, ell⟩
      d ma ua qa ea sz kd kp m)
    (hResults : StoresLevelResults F n fuel R0 beta ⟨n, A, R0, eps, ell⟩
      budget (d + 1) ua ea m.store)
    (hl : m.Live [lv, ua, qa, ea, sz, kd, kp, c, ma])
    (hTwo : m.store.get c.1 (c.2 + 1) = some (M.lit 2))
    (hLit : IsExactNatLit dec M (max n 4))
    (hRoom : ∀ lo < n, m.Room (resultOperands n d lo ua ea) (resultLengths (KS lo)))
    (hApart : ∀ lo < n, Fp.Apart
      (upNodeRegions n d lo ua qa ea kd kp (m.store.length, 0))
      (upNodeRegionLengths n (KS lo)))
    (hSizesProtect : Fp.Disj (resultLevelFootprint n d KS ua ea)
      (Store.inBlock sz.1 (sz.2 + n * d) n))
    (hForward : ∀ j lo, j < lo → lo < n → 0 < KS lo →
      Fp.Disj (Fp.blocks (resultOperands n d j ua ea) (resultLengths (KS j)))
        (Fp.blocks (stepOutputs n d lo ma ua qa ea sz kd kp (ST lo))
          (stepOutputLengths (ST lo))))
    (hChildProtect : ∀ lo < n, ∀ side, (ST lo).HasChild side →
      Fp.Disj (resultLevelFootprint n d KS ua ea)
        (Fp.blocks (resultOperands n (d + 1) ((ST lo).childSlot lo side) ua ea)
          (resultLengths ((ST lo).childSize side))))
    (R : Rs) {a b : State K} (hmem : a.mem = m) (ha : a.cur ≤ a.peak)
    (hrun : Reference.instrumented I R τ upLevel
      (Env.frame [n, d] [lv, ua, qa, ea, sz, kd, kp, c]) a = some b) :
    Work b.cost ≤ Work a.cost + 800 * (n + 1) ^ 2 := by
  have hBound := nodeAtSlot_k_le F n fuel R0 eps beta ell A d
  have hw := upLevel_operationCount_sum_le (τ := τ) (m := m)
    mm qr unif normal hS hQ hMM KS (fun lo => M.lit (KS lo : ℚ)) ST
    (fun lo => eighNodeChildren F n fuel R0 beta budget d lo (X lo))
    hl hLevel.radius_read hTwo hLevel.nodeAtSlot_sizes
    (fun lo _ => hLit _ (by dsimp only; have := hBound lo; omega))
    (fun lo _ => hBound lo) (fun _ _ hp => hRecords.nodeAtSlot_step hp)
    (fun _ _ hp => hResults.nodeAtSlot_children hp) hLit hRoom hApart
    hSizesProtect hForward hChildProtect R hmem ha hrun
  have hs := sum_slot_quadratic_le F n fuel R0 eps beta ell A d 40 48 453
  exact hw.trans ((Nat.add_le_add_left hs _).trans (by nlinarith))

end Reference

section Reference

variable {K Su Sg : Type} [Inhabited K] (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K))
  (qr : QRMap (K × K)) (n base fuel L : ℕ) (R0 eps beta : K) (ell : ℕ)
  (A : Matrix (Fin n) (Fin n) (K × K)) (τ : Tape K)
  (ma lv ua qa ea sz kd kp c : ℕ × ℕ)

local notation "F" => tapeMachine M dec mm qr n base τ
local notation "X" => (fun d => nodeAtSlot F n fuel R0 beta (EighNode.mk n A R0 eps ell) d)
local notation "KS" => (fun d lo => EighNode.k (X d lo))
local notation "ST" => (fun d lo => eighStep F n fuel R0 beta (EighNode.A (X d lo))
  (EighNode.R (X d lo)) (EighNode.ε (X d lo)) (EighNode.ℓ (X d lo)) (eighTapeSample n d lo))
local notation "REG" => (fun d => resultLevelFootprint n d (KS d) ua ea)
local notation "PRE" => (fun r => Fp.loopPrefix (fun j => REG (L - j)) r)

private theorem upwardPass_count_of_levels (unif : K → Su → K) (normal : Sg → K × K)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I) (hQ : IsToNat dec I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) {m : Mem K}
    (hl : m.Live [lv, ua, qa, ea, sz, kd, kp, c, ma])
    (hBottom : StoresLevelResults F n fuel R0 beta ⟨n, A, R0, eps, ell⟩
      0 (L + 1) ua ea m.store)
    (hLit : IsExactNatLit dec M (max n 4))
    (G : ℕ → Fp)
    (hLevel : ∀ d ≤ L,
      StoresLevel M F n fuel R0 beta ⟨n, A, R0, eps, ell⟩ d ma sz lv m)
    (hRecords : ∀ d ≤ L,
      StoresRecords M F n fuel R0 beta ⟨n, A, R0, eps, ell⟩
        d ma ua qa ea sz kd kp m)
    (hTwo : m.store.get c.1 (c.2 + 1) = some (M.lit 2))
    (hLevelRead : ∀ d ≤ L, Store.ReadsOnly (G d) (fun s =>
      StoresLevel M F n fuel R0 beta ⟨n, A, R0, eps, ell⟩ d ma sz lv ⟨s, m.pos⟩))
    (hRecordsRead : ∀ d ≤ L, Store.ReadsOnly (G d) (fun s =>
      StoresRecords M F n fuel R0 beta ⟨n, A, R0, eps, ell⟩
        d ma ua qa ea sz kd kp ⟨s, m.pos⟩))
    (hConstant : ∀ d ≤ L, Store.inBlock c.1 (c.2 + 1) 1 ≤ G d)
    (hShallow : ∀ r < L + 1, Fp.Disj (PRE r) (G (L - r)))
    (hRoom : ∀ r < L + 1, ∀ m' : Mem K, m.store.EqOff (PRE r) m'.store → ∀ lo < n,
      m'.Room (resultOperands n (L - r) lo ua ea) (resultLengths (KS (L - r) lo)))
    (hApart : ∀ r < L + 1, ∀ m' : Mem K, m.store.EqOff (PRE r) m'.store → ∀ lo < n,
      Fp.Apart (upNodeRegions n (L - r) lo ua qa ea kd kp (m'.store.length, 0))
        (upNodeRegionLengths n (KS (L - r) lo)))
    (hDisj : ∀ d ≤ L, ∀ lo < n, ∀ j < n, lo ≠ j →
      Fp.Disj (Fp.blocks (resultOperands n d lo ua ea) (resultLengths (KS d lo)))
        (Fp.blocks (resultOperands n d j ua ea) (resultLengths (KS d j))))
    (hSizesProtect : ∀ d ≤ L, Fp.Disj (REG d) (Store.inBlock sz.1 (sz.2 + n * d) n))
    (hForward : ∀ d ≤ L, ∀ j lo, j < lo → lo < n → 0 < KS d lo →
      Fp.Disj (Fp.blocks (resultOperands n d j ua ea) (resultLengths (KS d j)))
        (Fp.blocks (stepOutputs n d lo ma ua qa ea sz kd kp (ST d lo))
          (stepOutputLengths (ST d lo))))
    (hChildProtect : ∀ d ≤ L, ∀ lo < n, ∀ side, (ST d lo).HasChild side →
      Fp.Disj (REG d)
        (Fp.blocks (resultOperands n (d + 1) ((ST d lo).childSlot lo side) ua ea)
          (resultLengths ((ST d lo).childSize side))))
    (R : Rs)
    (hLevelWeight : ∀ r < L + 1, ∀ a b : State K,
      m.store.EqOff (PRE r) a.mem.store →
      (a.mem.pos = m.pos ∧ StoresLevelResults F n fuel R0 beta
        ⟨n, A, R0, eps, ell⟩ r (L + 1 - r) ua ea a.mem.store) →
      a.cur ≤ a.peak → Reference.instrumented I R τ upLevel
        (Env.frame [n, L - r] [lv, ua, qa, ea, sz, kd, kp, c]) a = some b →
      Work b.cost ≤ Work a.cost + 800 * (n + 1) ^ 2)
    {a b : State K} (hmem : a.mem = m) (ha : a.cur ≤ a.peak)
    (hrun : Reference.instrumented I R τ upwardPass
      (Env.frame [n, L] [lv, ua, qa, ea, sz, kd, kp, c]) a = some b) :
    Work b.cost ≤ Work a.cost + (L + 1) * (1000 * (n + 1) ^ 2) := by
  let ρ := Env.frame [n, L] [lv, ua, qa, ea, sz, kd, kp, c]
  let P := fun r (m' : Mem K) => m'.pos = m.pos ∧ StoresLevelResults F n fuel R0 beta
    ⟨n, A, R0, eps, ell⟩ r (L + 1 - r) ua ea m'.store
  have h0 : P 0 a.mem := by
    rw [hmem]
    exact ⟨rfl, by simpa only [Nat.sub_zero] using hBottom⟩
  have hdims (r : ℕ) : IExp.evalList (ρ.pushIdx r).idx [.var 0, .var 1 - .var 10] =
      some [n, L - r] := rfl
  have hargs (r : ℕ) : Operand.evalList (ρ.pushIdx r)
      [⟨0, .var 2⟩, ⟨1, .var 3⟩, ⟨2, .var 4⟩, ⟨3, .var 5⟩,
        ⟨4, .var 6⟩, ⟨5, .var 7⟩, ⟨6, .var 8⟩, ⟨7, .var 9⟩] =
      some [lv, ua, qa, ea, sz, kd, kp, c] := rfl
  change Reference.instrumented I R τ (.loop (.var 1 + .const 1) _) ρ a = some b at hrun
  have hb := instrumented_loop_weight_of_writes (ρ := ρ) (a := a) (b := b)
    (n := .var 1 + .const 1) (N := L + 1) rfl PRE
    (fun r _ b i ⟨j, hj, hc⟩ => ⟨j, by omega, hc⟩)
    P h0 (fun r hr m' hfr hp => ?_) Work (fun _ => 800 * (n + 1) ^ 2 + 21)
    (fun r hr x y hfr hp hx hxy => ?_) ha hrun
  · have hc (k : Bookkeeping) : Work (Reference.core k) = 1 := by
      simp [Reference.core, ResourceModel.work, Count.one, Count.lift_single, Dense.resources]
    change Work b.cost ≤ Work a.cost + Work (Reference.index (.add (.var 1) (.const 1)) +
      Reference.core .loop) + _ at hb
    simp [Reference.index, hc, Finset.sum_const, Finset.card_range] at hb
    exact hb.trans (by ring_nf; omega)
  · rw [hmem] at hfr
    rcases hp with ⟨hp, hResults⟩
    have hd : L + 1 - r = (L - r) + 1 := by omega
    have hd' : L + 1 - (r + 1) = L - r := by omega
    rw [hd] at hResults
    have hL := hfr.keep (hLevelRead (L - r) (by omega)) (hShallow r hr)
      (hLevel (L - r) (by omega))
    have hRec := hfr.keep (hRecordsRead (L - r) (by omega)) (hShallow r hr)
      (hRecords (L - r) (by omega))
    have hRec' : StoresRecords M F n fuel R0 beta ⟨n, A, R0, eps, ell⟩
        (L - r) ma ua qa ea sz kd kp m' := by
      intro path lo x hx hy hz
      exact StoresStep.of_store_eq (μ := ⟨m'.store, m.pos⟩) (ν := m') rfl
        (hRec path lo x hx hy hz)
    have hC := hfr.keep ((Store.readsOnly_get _ _ _).mono (hConstant (L - r) (by omega)))
      (hShallow r hr) hTwo
    have hl' := hl.congr hfr.length_eq
    have hLive : m'.Live [lv, ua, qa, ea, sz, kd, kp, c] := by
      intro z hz
      exact hl' z (List.mem_append_left [ma] hz)
    have hw := upLevel_writes_eighAux (M := M) (dec := dec) (mm := mm) (qr := qr)
      (n := n) (base := base) (fuel := fuel) (R0 := R0) (eps := eps) (beta := beta)
      (ell := ell) (A := A) (d := L - r) (budget := r) (τ := τ) (m := m')
      unif normal hS hQ hMM hL hRec' hResults hl' hC hLit
      (hRoom r hr m' hfr) (hApart r hr m' hfr)
      (hDisj _ (by omega)) (hSizesProtect _ (by omega))
      (hForward _ (by omega)) (hChildProtect _ (by omega))
    refine (writes_frame (hdims r) (hargs r) hLive hw).mono
      (fun b i hc => ⟨r, by omega, hc⟩) ?_
    intro m'' _ ⟨hp', hs⟩
    exact ⟨hp'.trans hp, by simpa only [P, hd'] using hs⟩
  · rw [hmem] at hfr
    have he := instrumented_frame_body (hdims r) (hargs r) hx hxy
    have hw := hLevelWeight r hr (Reference.charge _ x) y hfr hp hx he
    have hc (k : Bookkeeping) : Work (Reference.core k) = 1 := by
      simp [Reference.core, ResourceModel.work, Count.one, Count.lift_single, Dense.resources]
    change Work y.cost ≤ Work (x.cost + _) + _ at hw
    simp [Reference.dimensions, Reference.operands, Reference.index, hc,
      show ∀ u v : IExp, u - v = .sub u v from fun _ _ => rfl] at hw
    omega

end Reference

section Reference

variable {K Su Sg : Type} [Inhabited K] (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K))
  (qr : QRMap (K × K)) (n base fuel L : ℕ) (R0 eps beta : K) (ell : ℕ)
  (A : Matrix (Fin n) (Fin n) (K × K)) (τ : Tape K)
  (c ma ua qa ea sz kd kp lv su sg : ℕ × ℕ)

local notation "F" => tapeMachine M dec mm qr n base τ
local notation "X" => (fun d => nodeAtSlot F n fuel R0 beta (EighNode.mk n A R0 eps ell) d)
local notation "KS" => (fun d lo => EighNode.k (X d lo))
local notation "ST" => (fun d lo => eighStep F n fuel R0 beta (EighNode.A (X d lo))
  (EighNode.R (X d lo)) (EighNode.ε (X d lo)) (EighNode.ℓ (X d lo)) (eighTapeSample n d lo))

/-- The reverse pass adds at most a quadratic direct-operation budget per visited depth. -/
theorem upwardPass_operationCount_le_reference (unif : K → Su → K) (normal : Sg → K × K)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I) (hQ : IsToNat dec I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) {m : Mem K}
    (hl : m.Live (arenaOperands c ma ua qa ea sz kd kp lv su sg))
    (hRoom : m.Room (arenaOperands c ma ua qa ea sz kd kp lv su sg) (arenaLengths n L))
    (hAP : Fp.Apart (arenaOperands c ma ua qa ea sz kd kp lv su sg) (arenaLengths n L))
    (hLevel : ∀ d ≤ L, StoresLevel M F n fuel R0 beta ⟨n, A, R0, eps, ell⟩ d ma sz lv m)
    (hRecords : ∀ d ≤ L, StoresRecords M F n fuel R0 beta ⟨n, A, R0, eps, ell⟩
      d ma ua qa ea sz kd kp m)
    (hBottom : StoresLevelResults F n fuel R0 beta ⟨n, A, R0, eps, ell⟩
      0 (L + 1) ua ea m.store)
    (hTwo : m.store.get c.1 (c.2 + 1) = some (M.lit 2))
    (hLit : IsExactNatLit dec M (max n 4))
    (R : Rs) {a b : State K} (hmem : a.mem = m) (ha : a.cur ≤ a.peak)
    (hrun : Reference.instrumented I R τ upwardPass
      (Env.frame [n, L] [lv, ua, qa, ea, sz, kd, kp, c]) a = some b) :
    Work b.cost ≤ Work a.cost + (L + 1) * (1000 * (n + 1) ^ 2) := by
  have hBound (d lo : ℕ) := nodeAtSlot_k_le F n fuel R0 eps beta ell A d lo
  have hSlot (d lo : ℕ) (hlo : lo < n) : lo + KS d lo ≤ n := by
    dsimp only
    have := hBound d lo
    omega
  have hLive : m.Live [lv, ua, qa, ea, sz, kd, kp, c, ma] := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hl _ (by simp [arenaOperands])
  apply upwardPass_count_of_levels (M := M) (dec := dec) (mm := mm) (qr := qr)
    (n := n) (base := base) (fuel := fuel) (L := L) (R0 := R0) (eps := eps) (beta := beta)
    (ell := ell) (A := A) (τ := τ) (ma := ma) (lv := lv) (ua := ua) (qa := qa)
    (ea := ea) (sz := sz) (kd := kd) (kp := kp) (c := c) (m := m)
    unif normal hS hQ hMM hLive hBottom hLit
    (fun d => upReadRegion n d ma lv ua qa ea sz kd kp c) hLevel hRecords hTwo
    (fun d _ => readsOnly_storesLevel_upReadRegion M F n fuel R0 eps beta ell d A
      ma lv ua qa ea sz kd kp c m.pos)
    (fun d _ => readsOnly_storesRecords_upReadRegion M dec mm qr n base fuel τ
      R0 eps beta ell d A ma lv ua qa ea sz kd kp c m.pos)
    (fun d _ => constant_le_upReadRegion n d ma lv ua qa ea sz kd kp c)
    (fun r hr => disj_upwardPrefix_upReadRegion (by omega) KS (fun d _ => hSlot d)
      c ma ua qa ea sz kd kp lv su sg hAP)
    (fun r _ m' hfr lo hlo => room_result_of_arenas (by omega) (hSlot (L - r) lo hlo)
      c ma ua qa ea sz kd kp lv su sg (hRoom.congr hfr.len_eq))
    (fun r hr m' hfr lo hlo => apart_upNode_of_arenas (by omega) hlo
      (hSlot (L - r) lo hlo) c ma ua qa ea sz kd kp lv su sg (hl.congr hfr.length_eq) hAP)
    (fun d hd lo hlo j hj hne => disj_results_of_arenas (by omega)
      (hSlot d lo hlo) (hSlot d j hj)
      (disjoint_nodeAtSlot_intervals F n fuel R0 eps beta ell A d lo j hne)
      c ma ua qa ea sz kd kp lv su sg hAP)
    (fun d hd => disj_resultLevel_sizes_of_arenas (by omega) (KS d) (hSlot d)
      c ma ua qa ea sz kd kp lv su sg hAP)
    (fun d hd j lo hjl hlo hp => disj_results_step_of_arenas M dec mm qr base fuel τ
      R0 beta (X d lo) hd (hSlot d j (by omega)) (hSlot d lo hlo) hp
      (disjoint_nodeAtSlot_intervals F n fuel R0 eps beta ell A d j lo (by omega))
      c ma ua qa ea sz kd kp lv su sg hAP)
    (fun d hd lo hlo side _ => disj_resultLevel_child_of_arenas hd (KS d) (hSlot d)
      (ST d lo) (hSlot d lo hlo) side c ma ua qa ea sz kd kp lv su sg hAP)
    R ?_ hmem ha hrun
  intro r hr x y hfr ⟨hp, hResults⟩ hx hxy
  have hd : L + 1 - r = (L - r) + 1 := by omega
  rw [hd] at hResults
  have hG := disj_upwardPrefix_upReadRegion (r := r) (by omega) KS (fun d _ => hSlot d)
    c ma ua qa ea sz kd kp lv su sg hAP
  have hL := hfr.keep
    (readsOnly_storesLevel_upReadRegion M F n fuel R0 eps beta ell (L - r) A
      ma lv ua qa ea sz kd kp c m.pos) hG (hLevel (L - r) (by omega))
  have hRec := hfr.keep
    (readsOnly_storesRecords_upReadRegion M dec mm qr n base fuel τ
      R0 eps beta ell (L - r) A ma lv ua qa ea sz kd kp c m.pos)
    hG (hRecords (L - r) (by omega))
  have hRec' : StoresRecords M F n fuel R0 beta ⟨n, A, R0, eps, ell⟩
      (L - r) ma ua qa ea sz kd kp x.mem := by
    intro path lo z hx hy hz
    exact StoresStep.of_store_eq (μ := ⟨x.mem.store, m.pos⟩) (ν := x.mem) rfl
      (hRec path lo z hx hy hz)
  have hC := hfr.keep ((Store.readsOnly_get _ _ _).mono
    (constant_le_upReadRegion n (L - r) ma lv ua qa ea sz kd kp c)) hG hTwo
  exact upLevel_operationCount_le_reference (M := M) (dec := dec) (mm := mm) (qr := qr)
    (n := n) (base := base) (fuel := fuel) (R0 := R0) (eps := eps) (beta := beta)
    (ell := ell) (A := A) (d := L - r) (budget := r) (τ := τ) (m := x.mem)
    unif normal hS hQ hMM hL hRec' hResults (hLive.congr hfr.length_eq) hC hLit
    (fun lo hlo => room_result_of_arenas (by omega) (hSlot (L - r) lo hlo)
      c ma ua qa ea sz kd kp lv su sg (hRoom.congr hfr.len_eq))
    (fun lo hlo => apart_upNode_of_arenas (by omega) hlo (hSlot (L - r) lo hlo)
      c ma ua qa ea sz kd kp lv su sg (hl.congr hfr.length_eq) hAP)
    (disj_resultLevel_sizes_of_arenas (by omega) (KS (L - r)) (hSlot (L - r))
      c ma ua qa ea sz kd kp lv su sg hAP)
    (fun j lo hjl hlo hp => disj_results_step_of_arenas M dec mm qr base fuel τ
      R0 beta (X (L - r) lo) (by omega) (hSlot (L - r) j (by omega))
      (hSlot (L - r) lo hlo) hp
      (disjoint_nodeAtSlot_intervals F n fuel R0 eps beta ell A (L - r) j lo (by omega))
      c ma ua qa ea sz kd kp lv su sg hAP)
    (fun lo hlo side _ => disj_resultLevel_child_of_arenas (by omega)
      (KS (L - r)) (hSlot (L - r)) (ST (L - r) lo) (hSlot (L - r) lo hlo) side
      c ma ua qa ea sz kd kp lv su sg hAP) R rfl hx hxy

end Reference

end NLAlib.SpectralBisection
