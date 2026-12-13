/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.DownwardWork
public import NLAlib.Ops.LoopOperationCount

/-!
# Non-kernel work of the downward spectral-bisection traversal

The bounded size query selects the order of each occupied block. The instrumented subtree
charges its index arithmetic and control at the selected order; summing the local quadratic
terms uses the disjoint partition at each depth.

## Main results

* `NLAlib.SpectralBisection.downSlot_operationCount_le_of_exec`: local instrumented slot work.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops

local notation "direct" => Dense.resources (fun _ _ => 0) (fun _ _ => 0)

private abbrev selectedSlot : Stmt DenseOp (CmpTst ⊕ IdxTst) :=
  match downSlotsBody (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst) with
  | .bindIdx _ _ _ body => body
  | _ => .abort

private theorem selectedSlot_countPoly :
    selectedSlot.instrument.countPoly ((List.range 19).map CountPoly.var) =
      [(1547, [18, 18]), (688, [18]), (218, [2]), (362, [2, 18, 18]),
        (146, [2, 18]), (1945, [])] := by
  kernel_rfl

/-- On a successful slot visit whose stored size decodes to `k`, non-kernel operations,
queries and structural instructions cost at most the displayed polynomial in `k` and the
Newton–Schulz update cap. The stored root order only bounds the size query. -/
theorem downSlot_operationCount_le_of_exec {K : Type}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {dec : K → ℝ} (hQ : IsToNat dec I)
    (resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) {τ : Tape K} {n L cap d lo k : ℕ}
    {par lv su sg ma ua qa ea sz kd kp c t : ℕ × ℕ} {word : K}
    {a b : Reference.State DenseOp (CmpTst ⊕ IdxTst) K}
    (hSize : a.mem.store.get sz.1 (sz.2 + n * d + lo) = some word)
    (hDecode : dec word = k) (hBound : k ≤ n - lo) (ha : a.cur ≤ a.peak)
    (hr : Reference.instrumented I resources τ downSlotsBody
      ((Env.frame [n, L, cap, d] [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c, t]).pushIdx lo)
      a = some b) :
    (direct).work b.cost ≤ (direct).work a.cost +
      5000 * (cap + 1) * (k + 1) ^ 2 := by
  let ρ := (Env.frame [n, L, cap, d] [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c, t]).pushIdx lo
  have hidx := hQ.index_eq_of_decode_nat (m := a.mem)
    (x := (sz.1, sz.2 + n * d + lo)) hSize hDecode
  change Reference.instrumented I resources τ (.bindIdx _ _ _ selectedSlot) ρ a = some b at hr
  rw [Reference.instrumented_bindIdx I resources τ _ _ _ _ ρ a ha
    (xs := [(sz.1, sz.2 + n * d + lo)]) (n := n - lo) (v := k)
    (by simp [ρ, Operand.evalList, Operand.eval, Env.frame, Env.pushIdx, IExp.eval, Nat.add_assoc])
    rfl hidx hBound] at hr
  have hw := evalCounted_weight_le_countPoly
    (Sum.elim (direct).operationWork (direct).coreWork) (direct).queryWork
    (fun o ds => by cases o with
      | inl o => cases o <;> simp [Dense.resources]
      | inr o => exact le_rfl) (fun _ _ => le_rfl) hr
  rw [show (ρ.pushIdx k).idx.length = 19 by rfl, selectedSlot_countPoly] at hw
  change (direct).work b.cost ≤ (direct).work (Reference.charge _ a).cost + _ at hw
  simp only [Reference.charge, map_add] at hw
  have hbu : (ρ.pushIdx k).idx.getD 18 0 = k := rfl
  have hcap : (ρ.pushIdx k).idx.getD 2 0 = cap := rfl
  simp only [CountPoly.eval, CountPoly.monoEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, hbu, hcap, mul_one, add_zero] at hw
  apply hw.trans
  simp only [Nat.add_assoc, Nat.add_le_add_iff_left]
  simp [show ∀ a b : IExp, a + b = .add a b from fun _ _ => rfl,
    show ∀ a b : IExp, a * b = .mul a b from fun _ _ => rfl,
    show ∀ a b : IExp, a - b = .sub a b from fun _ _ => rfl,
    Reference.index, Reference.operands, Reference.core, ResourceModel.work, Count.test,
    Count.one, Count.lift_single, Dense.resources]
  ring_nf
  omega


/-- On one actual downward scan, sum the costs at the decoded block orders, including the
loop entry and its round instructions. -/
theorem downNodes_operationCount_sum_le_of_exec {K : Type} [Inhabited K]
    (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I) (hL : DimensionLiterals M I)
    (hC : IsCmp dec I) [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I)
    (hQR : IsMatrixQR (EntryCodec.pair K) qr I) (hQ : IndexQueries dec I)
    {τ : Tape K} {μ : Mem K} {n L fuel d : ℕ}
    {par lv su sg ma ua qa ea sz kd kp c t : ℕ × ℕ}
    (ks : ℕ → ℕ) (A : (lo : ℕ) → Matrix (Fin (ks lo)) (Fin (ks lo)) (K × K))
    (R0 beta R eps : K) (U : ℕ → K) (S : ℕ → ℕ → K × K)
    (hslot : ∀ lo < n, lo + ks lo ≤ n) (hexact : IsExactNatLit dec M (max n 4))
    (hsizes : ∀ lo < n, μ.store.get sz.1 (sz.2 + n * d + lo) = some (M.lit (ks lo : ℕ)))
    (hread : ∀ lo < n, 0 < ks lo →
      μ.readBlocks (nodeInputs n d lo par lv su sg ma c) (nodeInputLengths n (ks lo)) =
        some (nodeInputWords M n R0 beta R eps (U lo) S (A lo)))
    (hG : DownLevelGeometry n d ks par lv su sg ma ua qa ea sz kd kp c t μ.store)
    (resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    {a b : Reference.State DenseOp (CmpTst ⊕ IdxTst) K} (hmem : a.mem = μ) (ha : a.cur ≤ a.peak)
    (hr : Reference.instrumented I resources τ (downNodes (node (Op := DenseOp)
      (Tst := CmpTst ⊕ IdxTst)))
      (Env.frame [n, L, fuel, d] [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c, t]) a = some b) :
    (direct).work b.cost ≤ (direct).work a.cost + 2 +
      ∑ lo ∈ Finset.range n, (1 + 5000 * (fuel + 1) * (ks lo + 1) ^ 2) := by
  subst μ
  let region := fun lo => downRegion n d lo (ks lo) ma ua qa ea sz kd kp
  let pre :=  fun i => Fp.loopPrefix region i ⊔ Store.inBlock t.1 (t.2 + 4) 1
  have hsize (lo : ℕ) (hlo : lo < n) (ν : Mem K)
      (hfr : a.mem.store.EqOff (pre lo) ν.store) :=
    hfr.keep (Store.readsOnly_get sz.1 (sz.2 + n * d + lo) _)
      ((hG.pending lo hlo).mono le_rfl le_sup_left) (hsizes lo hlo)
  have hb := instrumented_loop_weight_of_writes (I := I) (R := resources) (a := a) (b := b)
    (body := downSlotsBody) (n := .var 0) (N := n)
    (ρ := Env.frame [n, L, fuel, d]
      [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c, t]) rfl pre (fun i _ => sup_le_sup
      (fun z j ⟨k, hk, hc⟩ => ⟨k, by omega, hc⟩) le_rfl)
    (fun _ _ => True) trivial ?_ (direct).work
    (fun lo => 5000 * (fuel + 1) * (ks lo + 1) ^ 2) ?_ ha hr
  · simpa [Reference.index, Reference.core, ResourceModel.work, Count.one, Count.lift_single,
      Dense.resources] using hb
  · intro lo hlo ν hfr _
    have hg := hG.congr hfr.length_eq hfr.len_eq
    have hi : 0 < ks lo → Fp.Disj (pre lo)
        (Fp.blocks (nodeInputs n d lo par lv su sg ma c) (nodeInputLengths n (ks lo))) := by
      intro hp
      have h := hG.pending lo hlo
      rw [if_pos hp] at h
      exact h.mono le_rfl le_sup_right
    have hw := downSlot_writes M dec mm qr (τ := τ) (μ := ν)
      (n := n) (L := L) (fuel := fuel) (d := d) (lo := lo)
      hS hL hC hMM hQR hQ (A lo) R0 beta R eps (U lo) S (hslot lo hlo) hexact
      hg.live hg.scratch_room (hsize lo hlo ν hfr)
      (fun hp => Mem.readBlocks_of_eqOff hfr (hi hp) (hread lo hlo hp))
      (fun hp => (hi hp).mono le_sup_right le_rfl) (fun hp =>
        ⟨⟨(hg.nodes lo hlo hp).1.1.congr (fun _ => rfl), (hg.nodes lo hlo hp).1.2⟩,
          fun r hr => ⟨((hg.nodes lo hlo hp).2 r hr).1.congr (fun _ => rfl),
            ((hg.nodes lo hlo hp).2 r hr).2⟩⟩)
    refine hw.mono (sup_le ?_ le_sup_right) (fun _ _ _ => trivial)
    exact (activeStepFp_le_downRegion M dec mm qr (hslot lo hlo)
      R0 beta R eps (U lo) S (A lo) ma ua qa ea sz kd kp).trans
      (fun z j hj => Or.inl ⟨lo, by omega, hj⟩)
  · intro lo hlo x y hfr _ hx hxy
    exact downSlot_operationCount_le_of_exec hQ resources (hsize lo hlo x.mem hfr)
      (hexact (ks lo) (by have := hslot lo hlo; omega))
      (by have := hslot lo hlo; omega) hx hxy


private theorem downPrepare_countPoly :
    (downPrepare (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst)).instrument.countPoly
      ((List.range 8).map CountPoly.var) = [(6, [0]), (129, []), (24, [0, 0])] := by
  kernel_rfl

/-- Level preparation adds quadratic work in the root order for draws and parameter updates.
The following slot scan retains its sizes individually. -/
theorem downLevelBody_operationCount_sum_le_of_exec {K : Type} [Inhabited K]
    (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I) (hL : DimensionLiterals M I)
    (hC : IsCmp dec I) [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I)
    (hQR : IsMatrixQR (EntryCodec.pair K) qr I) (hQ : IndexQueries dec I) (hSample : IsSample I)
    {τ : Tape K} {μ : Mem K} {n L fuel d : ℕ}
    {par lv su sg ma ua qa ea sz kd kp c t : ℕ × ℕ}
    (ks : ℕ → ℕ) (A : (lo : ℕ) → Matrix (Fin (ks lo)) (Fin (ks lo)) (K × K))
    (R0 eps0 beta R eps : K) (hslot : ∀ lo < n, lo + ks lo ≤ n)
    (hexact : IsExactNatLit dec M (max n 4))
    (hsizes : ∀ lo < n, μ.store.get sz.1 (sz.2 + n * d + lo) = some (M.lit (ks lo : ℕ)))
    (hmat : ∀ lo < n, 0 < ks lo →
      μ.store.readBlock ma.1 (ma.2 + 2 * (n * n) * d + 2 * n * lo)
        (2 * (ks lo * ks lo)) = some ((EntryCodec.pair K).packFinMatrix (A lo)))
    (hpar : μ.store.readBlock par.1 par.2 3 = some [R0, eps0, beta])
    (hlv : μ.store.readBlock lv.1 (lv.2 + 2 * d) 2 = some [R, eps])
    (hc : μ.store.readBlock c.1 c.2 5 =
      some [M.lit 1, M.lit 2, M.div (M.lit 1) (M.lit 2), M.neg (M.lit 1), M.sqrtHalf])
    (hG : DownLevelGeometry n d ks par lv su sg ma ua qa ea sz kd kp c t μ.store)
    (resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    {a b : Reference.State DenseOp (CmpTst ⊕ IdxTst) K} (hmem : a.mem = μ) (ha : a.cur ≤ a.peak)
    (hr : Reference.instrumented I resources τ (downLevelBody (node (Op := DenseOp)
      (Tst := CmpTst ⊕ IdxTst)))
      (Env.frame [n, L, fuel, d] [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c, t]) a = some b) :
    (direct).work b.cost ≤ (direct).work a.cost + (24 * n ^ 2 + 6 * n + 250) +
      ∑ lo ∈ Finset.range n, (1 + 5000 * (fuel + 1) * (ks lo + 1) ^ 2) := by
  subst μ
  have hl := hG.live
  simp only [Mem.live_cons, Mem.live_nil, and_true] at hl
  rcases hl with ⟨hparl, hlvl, hsul, hsgl, hmal, hual, hqal, heal, hszl, hkdl, hkpl, hcl, htl⟩
  have hp := downPrepare_writes (τ := τ) (m := a.mem) (L := L) hS hL hSample
    (M.lit 1) (M.lit 2) (M.div (M.lit 1) (M.lit 2)) R eps (by room) hG.prepare_apart
    (by simpa using Store.readBlock_sub hc (o := 0) (n := 3) (by omega)) hlv
    hG.next_room hG.uniform_room hG.gaussian_room (by have := hG.scratch_room; omega)
  change Reference.instrumented I resources τ (.seq _ _) _ a = some b at hr
  rw [Reference.instrumented_seq I resources τ _ _ _ a ha] at hr
  obtain ⟨mid, hprep, hscan⟩ := Option.bind_eq_some_iff.mp hr
  have hprep' := instrumented_frame_body (R := resources)
    (a := Reference.charge (Reference.core .sequence) a) (d := [n, L, d])
    (xs := [c, lv, su, sg, t]) rfl rfl ha hprep
  have hm := Reference.consistent_of_evalCounted hprep ha
  have hmemPrep := run_of_exec hprep'
  rw [run_instrument] at hmemPrep
  obtain ⟨m, hm', hfr, hpost⟩ := hp
  have hmemEq := Option.some.inj (hm'.symm.trans hmemPrep)
  subst m
  have hprepCost := evalCounted_weight_le_countPoly
    (Sum.elim (direct).operationWork (direct).coreWork) (direct).queryWork
    (fun o ds => by cases o with
      | inl o => cases o <;> simp [Dense.resources]
      | inr o => exact le_rfl) (fun _ _ => le_rfl) hprep'
  rw [show (Env.frame [n, L, d] [c, lv, su, sg, t]).idx.length = 8 by rfl,
    downPrepare_countPoly] at hprepCost
  obtain ⟨hsizes', hread'⟩ := downScan_inputs_of_prepare M ks A R0 eps0 beta R eps
    (τ.window Stream.unif a.mem.pos n) (τ.window Stream.gauss (a.mem.pos + n) (4 * (n * n)))
    hslot hsizes hmat hpar hlv hc hG.prepare_read hfr hpost.2.2.1 hpost.2.2.2
  have hscan' := instrumented_frame_body (R := resources) (d := [n, L, fuel, d])
    (xs := [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c, t]) rfl rfl hm hscan
  have hw := downNodes_operationCount_sum_le_of_exec (a := Reference.charge _ mid) M dec mm qr
    hS hL hC hMM hQR hQ
    ks A R0 beta R eps (fun lo => vec (τ.window Stream.unif a.mem.pos n) lo)
    (fun i j => (EntryCodec.pair K).entry
      (τ.window Stream.gauss (a.mem.pos + n) (4 * (n * n))) (j * n + i))
    hslot hexact hsizes' hread' (hG.congr hfr.length_eq hfr.len_eq) resources rfl hm hscan'
  have hcharge : (direct).work mid.cost ≤ (direct).work a.cost + (24 * n ^ 2 + 6 * n + 200) := by
    change (direct).work mid.cost ≤ (direct).work (Reference.charge _ _).cost + _ at hprepCost
    apply hprepCost.trans
    simp [Reference.charge, Reference.core, Reference.dimensions, Reference.operands,
      Reference.index, ResourceModel.work, Count.one, Count.lift_single, Dense.resources,
      CountPoly.eval, CountPoly.monoEval, Env.frame, pow_two]
    omega
  apply hw.trans
  simp only [Nat.add_le_add_iff_right]
  simp [Reference.charge, Reference.core, Reference.dimensions, Reference.operands,
    Reference.index, ResourceModel.work, Count.one, Count.lift_single, Dense.resources] at hcharge ⊢
  omega

private theorem sum_node_operationCount_le (ks : ℕ → ℕ) (fuel n : ℕ)
    (hlin : ∑ i ∈ Finset.range n, ks i ≤ n) (hsq : ∑ i ∈ Finset.range n, ks i ^ 2 ≤ n ^ 2) :
    ∑ i ∈ Finset.range n, (1 + 5000 * (fuel + 1) * (ks i + 1) ^ 2) ≤
      30000 * (fuel + 1) * (n + 1) ^ 2 := by
  have hterm (k : ℕ) : 1 + 5000 * (fuel + 1) * (k + 1) ^ 2 =
      (1 + 5000 * (fuel + 1)) + 10000 * (fuel + 1) * k + 5000 * (fuel + 1) * k ^ 2 := by
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  calc
    _ ≤ n * (1 + 5000 * (fuel + 1)) + 10000 * (fuel + 1) * n +
          5000 * (fuel + 1) * n ^ 2 := by
        gcongr
        ring_nf
        rfl
    _ ≤ _ := by ring_nf; omega

section

variable {K : Type} [Inhabited K]
  (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
  {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {μ : Mem K}
  {n L fuel d base : ℕ} {par lv su sg ma ua qa ea sz kd kp c : ℕ × ℕ}
  (R0 eps0 beta : K) (A : Matrix (Fin n) (Fin n) (K × K))

local notation "F" => tapeMachine M dec mm qr n base τ
local notation "root" => EighNode.mk n A R0 eps0 L
local notation "nodes" => (fun lo => nodeAtSlot F n fuel R0 beta root d lo)

/-- The non-kernel work of an allocated downward level is quadratic in the root order
and linear in the per-node Newton–Schulz cap. All control and framing instructions of
the canonical executor are included. -/
theorem downLevel_operationCount_le_of_exec (hS : IsScalar M I) (hL : DimensionLiterals M I)
    (hC : IsCmp dec I) [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I)
    (hQR : IsMatrixQR (EntryCodec.pair K) qr I) (hQ : IndexQueries dec I) (hSample : IsSample I)
    (hexact : IsExactNatLit dec M (max n 4))
    (hl : μ.Live [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c])
    (hLevel : StoresLevel M F n fuel R0 beta root d ma sz lv μ)
    (hpar : μ.store.readBlock par.1 par.2 3 = some [R0, eps0, beta])
    (hc : μ.store.readBlock c.1 c.2 5 =
      some [M.lit 1, M.lit 2, M.div (M.lit 1) (M.lit 2), M.neg (M.lit 1), M.sqrtHalf])
    (hGeometry : ∀ s : Store K, s.length = μ.store.length + 1 →
      s.len μ.store.length = 5 → Store.Below μ.store.length μ.store s →
        DownLevelGeometry n d (fun lo => (nodes lo).k)
          par lv su sg ma ua qa ea sz kd kp c (μ.store.length, 0) s)
    (resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    {a b : Reference.State DenseOp (CmpTst ⊕ IdxTst) K}
    (hmem : a.mem = μ) (ha : a.cur ≤ a.peak)
    (hr : Reference.instrumented I resources τ
      (downLevel (node (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst)))
      (Env.frame [n, L, fuel, d] [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c]) a = some b) :
    (direct).work b.cost ≤ (direct).work a.cost + 50000 * (fuel + 1) * (n + 1) ^ 2 := by
  subst μ
  change Reference.instrumented I resources τ (.allocAs .cell (.const 5) _) _ a = some b at hr
  rw [Reference.instrumented_allocAs I resources τ _ _ _ _ _ ha (n := 5) rfl] at hr
  obtain ⟨final, hInner, rfl⟩ := Option.map_eq_some_iff.mp hr
  let inner := Reference.allocated .cell 5 (Reference.charge (Reference.index (.const 5)) a)
  have hcur : inner.cur ≤ inner.peak := Nat.le_max_right _ _
  have hBelow := Store.below_push a.mem.store 5
  have hGeo := hGeometry inner.mem.store (Store.length_push _ _) (Store.len_push_top _ _) hBelow
  have hLevel' : StoresLevel M F n fuel R0 beta root d ma sz lv inner.mem :=
    hLevel.of_below hBelow (hl ma (by simp)) (hl sz (by simp)) (hl lv (by simp))
  have hBody := instrumented_frame_body (a := inner) (R := resources) (body := (downLevelBody
      (node (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst))))
    (d := [n, L, fuel, d])
    (xs := [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c, (a.mem.store.length, 0)])
    rfl rfl hcur hInner
  have hslot (lo : ℕ) (hlo : lo < n) : lo + (nodes lo).k ≤ n := by
    have h := nodeAtSlot_k_le F n fuel R0 eps0 beta L A d lo
    change (nodes lo).k ≤ n - lo at h
    omega
  have hWork := downLevelBody_operationCount_sum_le_of_exec (a := Reference.charge _ inner)
    M dec mm qr hS hL hC hMM hQR hQ hSample (fun lo => (nodes lo).k) (fun lo => (nodes lo).A)
    R0 eps0 beta (eighLevelParams F R0 eps0 L d).1 (eighLevelParams F R0 eps0 L d).2
    hslot hexact (fun lo hlo => hLevel'.nodeAtSlot_size hlo)
    (fun _ _ hp => hLevel'.nodeAtSlot_matrix hp)
    ((hBelow.readBlock (hl par (by simp)) _ _).trans hpar) hLevel'.2.2
    ((hBelow.readBlock (hl c (by simp)) _ _).trans hc) hGeo resources rfl hcur hBody
  have hsq := sum_slotWork_le F n fuel R0 eps0 beta L A d
    (T := fun k => k ^ 2) (fun _ _ h => Nat.pow_le_pow_left h _)
    (fun x y => by simp only [add_sq]; omega)
  have hlin := sum_slotWork_le F n fuel R0 eps0 beta L A d
    (T := fun k => k) (fun _ _ h => h) (fun _ _ => le_rfl)
  have hsum := sum_node_operationCount_le (fun lo => (nodes lo).k) fuel n hlin hsq
  have h := hWork.trans (Nat.add_le_add_left hsum _)
  simp [inner, Reference.allocated, Reference.released, Reference.charge, Reference.core,
    Reference.dimensions, Reference.operands, Reference.index, ResourceModel.work,
    Count.one, Count.lift_single, Dense.resources] at h ⊢
  ring_nf at h ⊢
  omega

end

section

variable {K : Type} [Inhabited K]
  (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
  {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {μ : Mem K} {n L fuel base : ℕ}
  {par lv su sg ma ua qa ea sz kd kp c : ℕ × ℕ}
  (R0 eps0 beta : K) (A : Matrix (Fin n) (Fin n) (K × K))

local notation "F" => tapeMachine M dec mm qr n base τ
local notation "root" => EighNode.mk n A R0 eps0 L
local notation "nodes" => (fun d lo => nodeAtSlot F n fuel R0 beta root d lo)
local notation "region" => (fun d => downLevelOutputFp n d lv su sg ma ua qa ea sz kd kp)

/-- Over all downward levels, the canonical non-kernel work is at most quadratic in the
matrix order and linear in the depth and Newton–Schulz caps. The statement includes loop
entry, iteration and frame instructions at their actual execution multiplicities. -/
theorem downwardPass_operationCount_le_of_exec
    (hS : IsScalar M I) (hL : DimensionLiterals M I) (hC : IsCmp dec I)
    [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    (hQ : IndexQueries dec I) (hSample : IsSample I)
    (hexact : IsExactNatLit dec M (max n 4))
    (hl : μ.Live [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c])
    (hPos : μ.pos = base)
    (hLevel : StoresLevel M F n fuel R0 beta root 0 ma sz lv μ)
    (hpar : μ.store.readBlock par.1 par.2 3 = some [R0, eps0, beta])
    (hc : μ.store.readBlock c.1 c.2 5 =
      some [M.lit 1, M.lit 2, M.div (M.lit 1) (M.lit 2), M.neg (M.lit 1), M.sqrtHalf])
    (hZero : ∀ e, 1 ≤ e → e ≤ L + 1 → ∀ lo < n,
      μ.store.get sz.1 (sz.2 + n * e + lo) = some (M.lit 0))
    (hRoom : μ.Room (arenaOperands c ma ua qa ea sz kd kp lv su sg) (arenaLengths n L))
    (hAP : Fp.Apart (arenaOperands c ma ua qa ea sz kd kp lv su sg) (arenaLengths n L))
    (hPar : Fp.Disj (Store.inBlock par.1 par.2 3)
      (Fp.blocks (arenaOperands c ma ua qa ea sz kd kp lv su sg) (arenaLengths n L)))
    (resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    {a b : Reference.State DenseOp (CmpTst ⊕ IdxTst) K}
    (hmem : a.mem = μ) (ha : a.cur ≤ a.peak)
    (hr : Reference.instrumented I resources τ (downwardPass (node (Op := DenseOp)
      (Tst := CmpTst ⊕ IdxTst)))
      (Env.frame [n, L, fuel] [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c]) a = some b) :
    (direct).work b.cost ≤ (direct).work a.cost +
      (L + 1) * (100000 * (fuel + 1) * (n + 1) ^ 2) := by
  subst μ
  let pre := Fp.loopPrefix region
  let P := fun i (ν : Mem K) => ν.pos = base + i * levelSampleSize n ∧
    ν.store.readBlock par.1 par.2 3 = some [R0, eps0, beta] ∧
    ν.store.readBlock c.1 c.2 5 =
      some [M.lit 1, M.lit 2, M.div (M.lit 1) (M.lit 2), M.neg (M.lit 1), M.sqrtHalf] ∧
    StoresLevel M F n fuel R0 beta root i ma sz lv ν ∧
    ∀ e, i + 1 ≤ e → e ≤ L + 1 → ∀ lo < n,
      ν.store.get sz.1 (sz.2 + n * e + lo) = some (M.lit 0)
  have hGeom (i : ℕ) (hi : i ≤ L) (ν : Mem K) (hfr : a.mem.store.EqOff (pre i) ν.store)
      (s : Store K) (hSlength : s.length = ν.store.length + 1)
      (hTlen : s.len ν.store.length = 5) (hBelow : Store.Below ν.store.length ν.store s) :
      DownLevelGeometry n i (fun lo => (nodes i lo).k)
        par lv su sg ma ua qa ea sz kd kp c (ν.store.length, 0) s := by
    have hl' : ν.Live (par :: arenaOperands c ma ua qa ea sz kd kp lv su sg) := by
      intro z hz
      exact (hl.congr hfr.length_eq) z (by simp [arenaOperands] at hz ⊢; tauto)
    apply downLevelGeometry_of_arenas hi ?_ hl' (hRoom.congr hfr.len_eq) hAP hPar.symm
      hSlength hTlen hBelow
    intro lo hlo
    have hk := nodeAtSlot_k_le F n fuel R0 eps0 beta L A i lo
    change (nodes i lo).k ≤ n - lo at hk
    omega
  have h0 : P 0 a.mem := ⟨by simpa using hPos, hpar, hc, hLevel, hZero⟩
  have hb := instrumented_loop_weight_of_writes (I := I) (R := resources) (a := a) (b := b)
    (n := .var 1 + .const 1) (N := L + 1)
    (ρ := Env.frame [n, L, fuel] [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c])
    rfl pre (fun i _ z j ⟨k, hk, hx⟩ => ⟨k, by omega, hx⟩) P h0 ?_
    (direct).work (fun _ => 50000 * (fuel + 1) * (n + 1) ^ 2 + 100) ?_ ha hr
  · apply hb.trans
    simp [Finset.sum_const, smul_eq_mul, Reference.index, Reference.core, ResourceModel.work,
      Count.one, Count.lift_single, Dense.resources]
    ring_nf
    omega
  · intro i hi ν hfr hp
    have hLive := hl.congr hfr.length_eq
    have hw := downLevel_writes M dec mm qr R0 eps0 beta A
      (τ := τ) (L := L) (fuel := fuel) (d := i) (base := base)
      hS hL hC hMM hQR hQ hSample hexact hLive hp.1 hp.2.2.2.1 hp.2.1 hp.2.2.1
      (hp.2.2.2.2 (i + 1) le_rfl (by omega)) (hGeom i (by omega) ν hfr)
    refine (hw.in_frame rfl rfl hLive).mono (fun z j hj => ⟨i, by omega, hj⟩) ?_
    intro ξ hstep hNew
    refine ⟨hNew.1, ?_, ?_, hNew.2.2, ?_⟩
    · exact hstep.keep (Store.readsOnly_readBlock par.1 par.2 3 _)
        (hPar.symm.mono (downLevelOutputFp_le_arenas (by omega)) le_rfl) hp.2.1
    · exact hstep.keep (Store.readsOnly_readBlock c.1 c.2 5 _)
        (disj_downLevelOutputFp_constants (by omega) hAP) hp.2.2.1
    · intro e he hbound lo hlo
      exact hstep.keep (Store.readsOnly_get sz.1 (sz.2 + n * e + lo) _)
        ((disj_downLevelOutputFp_futureSizes (by omega) hbound (by omega) hAP).mono le_rfl
          (Fp.inBlock_le_inBlock (by omega) (by omega)))
        (hp.2.2.2.2 e (by omega) hbound lo hlo)
  · intro i hi x y hfr hp hx hxy
    have hf := instrumented_frame_body (R := resources) (d := [n, L, fuel, i])
      (xs := [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c]) rfl rfl hx hxy
    have h := downLevel_operationCount_le_of_exec (a := Reference.charge _ x)
      M dec mm qr R0 eps0 beta A hS hL hC hMM hQR hQ hSample hexact (hl.congr hfr.length_eq)
      hp.2.2.2.1 hp.2.1 hp.2.2.1 (hGeom i (by omega) x.mem hfr) resources rfl hx hf
    apply h.trans
    simp [Reference.charge, Reference.dimensions, Reference.operands, Reference.index,
      Reference.core, ResourceModel.work, Count.one, Count.lift_single, Dense.resources]
    omega

end

end NLAlib.SpectralBisection
