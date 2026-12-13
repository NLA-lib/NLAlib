/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.UpOperationCount
public import NLAlib.Eigensolvers.SpectralBisection.BottomArena

/-!
# Instruction work of the terminal spectral bisection level

At the recursion boundary each occupied slot writes an identity basis and zero spectrum of
its own order. Earlier writes preserve the size words used to charge the following slots.

## Main results

* `NLAlib.SpectralBisection.bottomLevel_operationCount_le_reference`: quadratic terminal cost.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops

local notation "Work" => ResourceModel.work (Dense.resources (fun _ _ => 0) (fun _ _ => 0))

section

variable {K : Type}
  (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
  {n L D fuel base : ℕ} {τ : Tape K} {μ : Mem K}
  (R0 eps beta : K) (A : Matrix (Fin n) (Fin n) (K × K))
  {c ma ua qa ea sz kd kp lv su sg : ℕ × ℕ}

local notation "F" => tapeMachine M dec mm qr n base τ
local notation "nodes" => (fun lo => nodeAtSlot F n fuel R0 beta (EighNode.mk n A R0 eps L) D lo)
local notation "KS" => (fun lo => EighNode.k (nodes lo))

/-- The instrumented terminal scan, with valid arenas and stored sizes, has quadratic
non-kernel work at root order `n`. -/
theorem bottomLevel_operationCount_le_reference {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    (hS : IsScalar M I) (hQ : IsToNat dec I) (hexact : IsExactNatLit dec M (max n 4))
    (hD : D ≤ L + 1) (hl : μ.Live [sz, ua, ea])
    (hLevel : StoresLevel M F n fuel R0 beta ⟨n, A, R0, eps, L⟩ D ma sz lv μ)
    (hAP : Fp.Apart (arenaOperands c ma ua qa ea sz kd kp lv su sg) (arenaLengths n L))
    (hRoom : μ.Room (arenaOperands c ma ua qa ea sz kd kp lv su sg) (arenaLengths n L))
    (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    {a b : Reference.State DenseOp (CmpTst ⊕ IdxTst) K} (hmem : a.mem = μ) (ha : a.cur ≤ a.peak)
    (hr : Reference.instrumented I R τ bottomLevel (Env.frame [n, D] [sz, ua, ea]) a = some b) :
    Work b.cost ≤ Work a.cost + 1000 * (n + 1) ^ 2 := by
  subst μ
  have hbound (lo : ℕ) : KS lo ≤ n - lo :=
    nodeAtSlot_k_le F n fuel R0 eps beta L A D lo
  have hslot (lo : ℕ) (hlo : lo < n) : lo + KS lo ≤ n := by
    have := hbound lo
    omega
  have hThree := apart_resultLevel_size_of_arenas hD c ma ua qa ea sz kd kp lv su sg hAP
  have hUE : Fp.Disj (Store.inBlock ua.1 (ua.2 + 2 * (n * n) * D) (2 * (n * n)))
      (Store.inBlock ea.1 (ea.2 + n * D) n) := hThree.1.mono le_rfl le_sup_left
  have hBothSize : Fp.Disj (resultLevelSpan n D ua ea)
      (Store.inBlock sz.1 (sz.2 + n * D) n) := by
    simpa [resultLevelSpan, Fp.blocks_cons, Fp.blocks_nil, sup_bot_eq] using
      (hThree.take_drop (by simp) 2).2.2
  have hSub : bottomFootprint n D KS ua ea ≤ resultLevelSpan n D ua ea := by
    rintro buf off ⟨lo, hlo, hc⟩
    apply resultSlot_le_span (hslot lo hlo) ua ea buf off
    simpa only [bottomSlotFootprint, resultOperands, resultLengths, Fp.blocks_cons,
      Fp.blocks_nil, sup_bot_eq] using hc
  simp only [Mem.live_cons, Mem.live_nil, and_true] at hl
  let region := resultLevelSpan n D ua ea
  have hSizes := hLevel.nodeAtSlot_sizes
  have hw := instrumented_loop_weight_of_writes
    (body := slotIteration (bottomLevel (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst)))
    (ρ := Env.frame [n, D] [sz, ua, ea]) (n := .var 0) (a := a) (b := b) rfl
    (fun _ => region) (fun _ _ => le_rfl) (fun _ _ => True) trivial
    (fun lo hlo m' hfr _ => ?_) Work (fun lo => 12 * KS lo ^ 2 + 18 * KS lo + 62)
    (fun lo hlo x y hfr _ hx hxy => ?_) ha hr
  · have hsum := sum_slot_quadratic_le F n fuel R0 eps beta L A D 12 18 63
    have hcost (k : Bookkeeping) : Work (Reference.core k) = 1 := by
      simp [Reference.core, ResourceModel.work, Count.one, Count.lift_single, Dense.resources]
    have hs (k : ℕ) : 1 + (12 * k ^ 2 + 18 * k + 62) = 12 * k ^ 2 + 18 * k + 63 := by omega
    simp only [Reference.index, map_add, hcost, hs] at hw
    exact hw.trans ((Nat.add_le_add_left hsum _).trans (by nlinarith))
  · have hs' := hfr.keep (Store.readsOnly_holdsVec _ _ _ _) hBothSize hSizes
    have hd := hexact (KS lo) (by have := hbound lo; omega)
    refine writes_bindIdx_of_decode_nat hQ rfl rfl (hs' lo hlo) hd (hbound lo) ?_
    refine writes_ifPos rfl ?_
    split_ifs with hk
    · have hc := room_result_of_arenas hD (hslot lo hlo) c ma ua qa ea sz kd kp lv su sg hRoom
      have hroomU : ua.2 + 2*(n*n)*D + 2*n*lo + 2*(KS lo*KS lo) ≤ m'.store.len ua.1 := by
        simpa [Mem.Room, resultOperands, resultLengths, ← hfr.len_eq] using hc.1
      have hroomE : ea.2 + n*D + lo + KS lo ≤ m'.store.len ea.1 := by
        simpa [Mem.Room, resultOperands, resultLengths, ← hfr.len_eq] using hc.2.1
      apply (writes_frame rfl rfl (by room) (bottomResult_writes
        (k := KS lo) hS (by room) hroomU hroomE
        (hUE.mono (resultMatrix_le_level (hslot lo hlo) ua)
          (resultValues_le_level (hslot lo hlo) ea)))).mono
      · intro buf i hi
        exact hSub buf i ⟨lo, hlo, hi⟩
      · exact fun _ _ _ => trivial
  · have hs' := hfr.keep (Store.readsOnly_holdsVec _ _ _ _) hBothSize hSizes
    exact bottomSlot_operationCount_le_of_exec hQ (hs' lo hlo)
      (hexact (KS lo) (by have := hbound lo; omega)) (hbound lo) hx hxy

end

end NLAlib.SpectralBisection
