/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.OperationCount
public import NLAlib.Eigensolvers.SpectralBisection.BottomOperationCount
public import NLAlib.Eigensolvers.SpectralBisection.SharpWork
public import NLAlib.Eigensolvers.SpectralBisection.ReconstructionOperationCount
public import NLAlib.Ops.Logic.AllocatedRun

/-!
# Size-sensitive scalar and structural work of the Hermitian bisection solver

The downward pass, the recursion boundary and the reconstruction pass are charged on the
same instrumented execution as the scalar initialization and root output copies.

## Main results

* `NLAlib.SpectralBisection.bisectionProgram_operationCount_le_of_exec` bounds the native
  program's work with zero-priced matrix kernels.
-/

@[expose] public section
namespace NLAlib.SpectralBisection
open Ops
local notation "Work" => ResourceModel.work (Dense.resources (fun _ _ => 0) (fun _ _ => 0))
local notation "State" => Reference.State DenseOp (CmpTst ⊕ IdxTst)
local notation "StmtD" => Stmt DenseOp (CmpTst ⊕ IdxTst)

private theorem post_from_run {K : Type} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)} {τ : Tape K} {ρ : Env}
    {s : StmtD} {a b : State K} {Q : Mem K → Prop}
    (hr : Reference.instrumented I R τ s ρ a = some b) (h : Wp .total I τ s ρ Q a.mem) :
    Q b.mem := h.post_of_instrumented hr

private theorem work_core (k : Bookkeeping) (ds : List ℕ) :
    Work (Reference.core k ds) = 1 := by
  simp [Reference.core, ResourceModel.work, Count.one, Count.lift_single, Dense.resources]

private theorem init_work {K : Type} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)} {τ : Tape K} {a b : State K}
    {n L : ℕ} {i p c m s l : ℕ × ℕ}
    (h : Reference.instrumented I R τ initializeArenas (Env.frame [n, L] [i, p, c, m, s, l]) a =
      some b) : Work b.cost ≤ Work a.cost + (7*n*L + 14*n + 20*n*n + 110) := by
  let poly : CountPoly := [(7,[0,1]),(14,[0]),(20,[0,0]),(110,[])]
  have hp : (initializeArenas : StmtD).instrument.countPoly ((List.range 8).map CountPoly.var)
      = poly := by kernel_rfl
  have hw := evalCounted_weight_le_countPoly
    (Sum.elim (Dense.resources (fun _ _ => 0) (fun _ _ => 0)).operationWork (fun _ _ => 1))
    (fun _ _ => 1) (fun o _ => by
      rcases o with (o | k)
      · cases o <;> simp [Dense.resources]
      · exact le_rfl)
    (fun _ _ => le_rfl) h
  change Work b.cost ≤ Work a.cost + CountPoly.eval _
    ((initializeArenas : StmtD).instrument.countPoly ((List.range 8).map CountPoly.var)) at hw
  rw [hp] at hw
  simpa [poly, Env.frame, CountPoly.eval, CountPoly.monoEval, Nat.mul_assoc, Nat.add_assoc] using hw

private theorem copy_work {K : Type} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)} {τ : Tape K} {a b : State K}
    {n : ℕ} {u e q v : ℕ × ℕ}
    (h : Reference.instrumented I R τ rootResultCopy (Env.frame [n] [u, e, q, v]) a = some b) :
    Work b.cost ≤ Work a.cost + (20*n*n + 28 + 10*n) := by
  let poly : CountPoly := [(20,[0,0]),(28,[]),(10,[0])]
  have hp : (rootResultCopy : StmtD).instrument.countPoly ((List.range 5).map CountPoly.var)
      = poly := by kernel_rfl
  have hw := evalCounted_weight_le_countPoly
    (Sum.elim (Dense.resources (fun _ _ => 0) (fun _ _ => 0)).operationWork (fun _ _ => 1))
    (fun _ _ => 1) (fun o _ => by
      rcases o with (o | k)
      · cases o <;> simp [Dense.resources]
      · exact le_rfl)
    (fun _ _ => le_rfl) h
  change Work b.cost ≤ Work a.cost + CountPoly.eval _ ((rootResultCopy : StmtD).instrument.countPoly
    ((List.range 5).map CountPoly.var)) at hw
  rw [hp] at hw
  simpa [poly, Env.frame, CountPoly.eval, CountPoly.monoEval, Nat.mul_assoc, Nat.add_assoc] using hw

private theorem allocs_work {K : Type} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)} {τ : Tape K} {ρ : Env}
    {allocations : List (StorageFormat × IExp)} {body : StmtD} {ns : List ℕ} {a b : State K}
    (hn : IExp.evalList ρ.idx (allocations.map Prod.snd) = some ns)
    (ha : a.cur ≤ a.peak)
    (hr : Reference.instrumented I R τ (Stmt.allocsAs allocations body) ρ a = some b) :
    ∃ x y : State K, Reference.instrumented I R τ body
        ⟨ρ.idx, ρ.buf ++ (List.range ns.length).map (a.mem.store.length + ·)⟩ x = some y ∧
      x.mem = ⟨Store.pushAll a.mem.store ns, a.mem.pos⟩ ∧ x.cur ≤ x.peak ∧
      Work x.cost = Work a.cost +
        (allocations.map (fun e => Work (Reference.index e.2) + 1)).sum ∧
      Work b.cost = Work y.cost + allocations.length := by
  induction allocations generalizing ρ ns a b with
  | nil =>
    simp only [List.map_nil, IExp.evalList_nil, Option.some.injEq] at hn
    subst hn
    exact ⟨a, b, by simpa [Stmt.allocsAs] using hr, rfl, ha, by simp, by simp⟩
  | cons e es ih =>
    rw [List.map_cons, IExp.evalList_cons] at hn
    obtain ⟨n, hlen, hn⟩ := Option.bind_eq_some_iff.mp hn
    obtain ⟨ns, hns, rfl⟩ := Option.map_eq_some_iff.mp hn
    rw [Stmt.allocsAs, Reference.instrumented_allocAs _ _ _ _ _ _ _ _ ha hlen] at hr
    obtain ⟨last, hlast, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨x, y, hbody, hmem, hx, hw, hy⟩ :=
      ih (by simpa only [Env.idx_pushBuf] using hns) (Nat.le_max_right _ _) hlast
    have he : (⟨ρ.idx, ρ.buf ++
        (List.range (n :: ns).length).map (a.mem.store.length + ·)⟩ : Env) =
        ⟨(ρ.pushBuf a.mem.store.length).idx, (ρ.pushBuf a.mem.store.length).buf ++
          (List.range ns.length).map ((a.mem.store.push n).length + ·)⟩ := by
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        Env.idx_pushBuf, Env.buf_pushBuf, Store.length_push, List.append_assoc,
        List.singleton_append, Nat.add_zero]
      congr 3
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]
      omega
    refine ⟨x, y, he ▸ hbody, hmem, hx, ?_, ?_⟩
    · simpa [Reference.charge, Reference.allocated, work_core, Nat.add_assoc] using hw
    · simp [Reference.released, work_core, hy, Nat.add_assoc]

section

variable {K : Type} [Inhabited K]
  (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
  {n L fuel base : ℕ} {τ : Tape K} {μ : Mem K}
  (R0 eps beta : K) (A : Matrix (Fin n) (Fin n) (K × K))
  {c ma ua qa ea sz kd kp lv su sg u dv : ℕ × ℕ}

local notation "F" => tapeMachine M dec mm qr n base τ
local notation "root" => EighNode.mk n A R0 eps L

/-- Combining recursion-boundary initialization, the reverse pass and the root copies costs
quadratic work in the input order per bisection level. -/
private theorem reconstructResult_operationCount_le_of_arenas
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I)
    (hQ : IsToNat dec I) (hMM : IsMatrixMul (EntryCodec.pair K) mm I)
    (hLit : IsExactNatLit dec M (max n 4))
    (hl : μ.Live (arenaOperands c ma ua qa ea sz kd kp lv su sg))
    (hRoom : μ.Room (arenaOperands c ma ua qa ea sz kd kp lv su sg) (arenaLengths n L))
    (hAP : Fp.Apart (arenaOperands c ma ua qa ea sz kd kp lv su sg) (arenaLengths n L))
    (hLevels : ∀ d ≤ L + 1, StoresLevel M F n fuel R0 beta root d ma sz lv μ)
    (hRecords : ∀ d ≤ L, StoresRecords M F n fuel R0 beta root d ma ua qa ea sz kd kp μ)
    (hTwo : μ.store.get c.1 (c.2 + 1) = some (M.lit 2))
    (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) {a b : State K}
    (hmem : a.mem = μ) (ha : a.cur ≤ a.peak)
    (hrun : Reference.instrumented I R τ (reconstructResult : StmtD)
      (Env.frame [n, L] [c, ua, qa, ea, sz, kd, kp, lv, u, dv]) a = some b) :
    Work b.cost ≤ Work a.cost + (L+1) * (10000*(n+1)^2) := by
  subst μ
  have hlArena := hl
  simp only [arenaOperands, Mem.live_cons, Mem.live_nil, and_true] at hl
  rcases hl with ⟨hc, hma, hua, hqa, hea, hsz, hkd, hkp, hlv, hsu, hsg⟩
  dsimp only [reconstructResult] at hrun
  rw [Reference.instrumented_seq _ _ _ _ _ _ _ ha] at hrun
  obtain ⟨a₁, hBottomRun, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  have ha₁ := Reference.consistent_of_evalCounted hBottomRun ha
  rw [Reference.instrumented_seq _ _ _ _ _ _ _ ha₁] at hrun
  obtain ⟨a₂, hUpRun, hCopyRun⟩ := Option.bind_eq_some_iff.mp hrun
  have ha₂ := Reference.consistent_of_evalCounted hUpRun ha₁
  have hBottomRaw := instrumented_frame_body (d := [n, L + 1])
    (xs := [sz, ua, ea]) rfl rfl (by exact ha) hBottomRun
  have hBottom := bottomLevel_writes_stored (μ := a.mem) M dec mm qr R0 eps beta A
    hS hQ hLit (D := L + 1) (by omega) (by room) (hLevels _ le_rfl) hAP hRoom
  have hBottomCost := bottomLevel_operationCount_le_reference (μ := a.mem) M dec mm qr R0 eps beta A
    hS hQ hLit (D := L + 1) (by omega) (by room) (hLevels _ le_rfl) hAP hRoom
    R (by rfl) (by exact ha) hBottomRaw
  obtain ⟨hfr, hp, hBottomResults⟩ := post_from_run hBottomRaw hBottom
  have ⟨hLevels₁, hRecords₁, hTwo₁⟩ := stored_upwardInputs_of_bottom_frame
    (μ := a.mem) (ν := a₁.mem) M dec mm qr R0 eps beta A hAP hLevels hRecords hTwo hfr hp
  have hUpRaw := instrumented_frame_body (d := [n, L])
    (xs := [lv, ua, qa, ea, sz, kd, kp, c]) rfl rfl (by exact ha₁) hUpRun
  have hUp : Work a₂.cost ≤ Work a₁.cost + 100 + (L+1)*(1000*(n+1)^2) := by
    have h := upwardPass_operationCount_le_reference (m := a₁.mem)
      M dec mm qr n base fuel L R0 eps beta L A τ
      c ma ua qa ea sz kd kp lv su sg M.mul (fun z : K × K => M.normalWords z.1 z.2)
      hS hQ hMM (hlArena.congr hfr.length_eq) (hRoom.congr hfr.len_eq) hAP
      hLevels₁ hRecords₁ hBottomResults hTwo₁ hLit R (by rfl) (by exact ha₁) hUpRaw
    simp [Reference.charge, Reference.dimensions, Reference.operands, Reference.index,
      work_core] at h
    omega
  have hCopyRaw := instrumented_frame_body (d := [n]) (xs := [ua, ea, u, dv])
    rfl rfl (by exact ha₂) hCopyRun
  have hCopyCost := copy_work hCopyRaw
  simp [Reference.charge, Reference.dimensions, Reference.operands, Reference.index, work_core]
    at hBottomCost hCopyCost
  nlinarith only [hCopyCost, hUp, hBottomCost, Nat.zero_le (L*n^2), Nat.zero_le (L*n),
    Nat.zero_le L, Nat.zero_le (n^2), Nat.zero_le n]

end

section

variable {K : Type} [Inhabited K]
  (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
  {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {μ : Mem K}
  {n L fuel base : ℕ} {input par u dv c ma ua qa ea sz kd kp lv su sg : ℕ × ℕ}
  (R0 eps beta : K) (A : Matrix (Fin n) (Fin n) (K × K))

local notation "F" => tapeMachine M dec mm qr n base τ
local notation "ARENA" => Fp.blocks (arenaOperands c ma ua qa ea sz kd kp lv su sg)
  (arenaLengths n L)

private theorem solveBody_operationCount_le_of_arenas
    (hS : IsScalar M I) (hL : DimensionLiterals M I) (hC : IsCmp dec I)
    [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    (hQ : IndexQueries dec I) (hSample : IsSample I) (hLit : IsExactNatLit dec M (max n 4))
    (hPos : μ.pos = base)
    (hl : μ.Live ([input, par, u, dv] ++ arenaOperands c ma ua qa ea sz kd kp lv su sg))
    (hA : μ.store.readBlock input.1 input.2 (2 * (n * n)) =
      some ((EntryCodec.pair K).packFinMatrix A))
    (hPar : μ.store.readBlock par.1 par.2 3 = some [R0, eps, beta])
    (hRoom : μ.Room (arenaOperands c ma ua qa ea sz kd kp lv su sg) (arenaLengths n L))
    (hAP : Fp.Apart (arenaOperands c ma ua qa ea sz kd kp lv su sg) (arenaLengths n L))
    (hProtect : Fp.Disj ARENA (Fp.blocks [input, par] [2 * (n * n), 3]))
    (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) {start finish : State K}
    (hmem : start.mem = μ) (ha : start.cur ≤ start.peak)
    (hr : Reference.instrumented I R τ (solveBody (node : StmtD))
      (Env.frame [n, L, fuel] [input, par, u, dv, c, ma, ua, qa, ea, sz, kd, kp, lv, su, sg])
      start = some finish) :
    Work finish.cost ≤ Work start.cost + 200000 * (L+1) * (fuel+1) * (n+1)^2 := by
  subst μ
  have hlArena : start.mem.Live (arenaOperands c ma ua qa ea sz kd kp lv su sg) :=
    ((Mem.live_append start.mem _ _).mp hl).2
  simp only [arenaOperands, List.cons_append, List.nil_append, Mem.live_cons,
    Mem.live_nil, and_true] at hl
  rcases hl with ⟨hi, hp, hu, hdv, hc, hma, hua, hqa, hea, hsz, hkd, hkp, hlv, hsu, hsg⟩
  have hInit := initializeArenas_writes_stored (μ := start.mem) (τ := τ)
    M F fuel R0 eps beta A hS hL (by room) hRoom hAP hProtect hA hPar
  dsimp only [solveBody] at hr
  rw [Reference.instrumented_seq _ _ _ _ _ _ _ ha] at hr
  obtain ⟨first, hInitRun, hr⟩ := Option.bind_eq_some_iff.mp hr
  have ha₁ := Reference.consistent_of_evalCounted hInitRun ha
  rw [Reference.instrumented_seq _ _ _ _ _ _ _ ha₁] at hr
  obtain ⟨second, hDownRun, hReconRun⟩ := Option.bind_eq_some_iff.mp hr
  have ha₂ := Reference.consistent_of_evalCounted hDownRun ha₁
  have hInitRaw := instrumented_frame_body (d := [n, L])
    (xs := [input, par, c, ma, sz, lv]) rfl rfl (by exact ha) hInitRun
  obtain ⟨hfr₁, hp₁, hPar₁, hC₁, hLevel₁, hZero₁⟩ := post_from_run hInitRaw hInit
  have hParSep : Fp.Disj (Store.inBlock par.1 par.2 3) ARENA :=
    hProtect.symm.mono (by fp_sub) le_rfl
  have hDownRaw := instrumented_frame_body (d := [n, L, fuel])
    (xs := [par, lv, su, sg, ma, ua, qa, ea, sz, kd, kp, c]) rfl rfl (by exact ha₁) hDownRun
  have hDownWord := downwardPass_writes_of_arenas (μ := first.mem) (τ := τ)
    (n := n) (L := L) (fuel := fuel) (base := base)
    M dec mm qr R0 eps beta A hS hL hC hMM hQR hQ hSample hLit (by room)
    (hp₁.trans hPos) hLevel₁ hPar₁ hC₁ hZero₁ (hRoom.congr hfr₁.len_eq) hAP hParSep
  have hDown : Work second.cost ≤ Work first.cost + 100 +
      (L+1) * (100000 * (fuel+1) * (n+1)^2) := by
    have h := downwardPass_operationCount_le_of_exec (μ := first.mem) (τ := τ)
      (n := n) (L := L) (fuel := fuel) (base := base)
      M dec mm qr R0 eps beta A hS hL hC hMM hQR hQ hSample hLit (by room)
      (hp₁.trans hPos) hLevel₁ hPar₁ hC₁ hZero₁ (hRoom.congr hfr₁.len_eq) hAP hParSep
      R (by rfl) (by exact ha₁) hDownRaw
    simp [Reference.charge, Reference.dimensions, Reference.operands, Reference.index,
      work_core] at h
    omega
  obtain ⟨hfr₂, _, _, hC₂, hLevels₂, hRecords₂⟩ := post_from_run hDownRaw hDownWord
  have hTwo₂ := Store.get_of_readBlock hC₂ (j := 1) (by simp) (M.lit 0)
  have hReconRaw := instrumented_frame_body (d := [n, L])
    (xs := [c, ua, qa, ea, sz, kd, kp, lv, u, dv]) rfl rfl (by exact ha₂) hReconRun
  have hRecon := reconstructResult_operationCount_le_of_arenas (μ := second.mem) (τ := τ)
    (n := n) (L := L) (fuel := fuel) (base := base)
    M dec mm qr R0 eps beta A hS hQ hMM hLit
    (hlArena.congr (hfr₂.length_eq.trans hfr₁.length_eq))
    (hRoom.congr fun buf => (hfr₂.len_eq buf).trans (hfr₁.len_eq buf)) hAP
    hLevels₂ hRecords₂ (by simpa using hTwo₂) R (by rfl) (by exact ha₂) hReconRaw
  have hInitCost := init_work hInitRaw
  simp [Reference.charge, Reference.dimensions, Reference.operands, Reference.index, work_core]
    at hInitCost hRecon
  nlinarith only [hInitCost, hDown, hRecon, Nat.zero_le (L*n^2), Nat.zero_le (L*n),
    Nat.zero_le L, Nat.zero_le (n^2), Nat.zero_le n, Nat.zero_le (fuel*n^2),
    Nat.zero_le (fuel*n), Nat.zero_le fuel, Nat.zero_le (L*fuel*n^2), Nat.zero_le (L*fuel*n),
    Nat.zero_le (L*fuel)]

end

section Source

variable {K : Type} [Inhabited K]

/-- Block-sensitive nonmatrix work on an actual solve frame and its resident operands. -/
theorem solve_operationCount_le_of_exec
    (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (R0 eps beta : K) {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    (hS : IsScalar M I) (hL : DimensionLiterals M I) (hC : IsCmp dec I)
    [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    (hQ : IndexQueries dec I) (hSample : IsSample I)
    {τ : Tape K} {μ : Mem K} {L fuel : ℕ} {input par u dv : ℕ × ℕ}
    (hLit : IsExactNatLit dec M (max n 4)) (hl : μ.Live [input, par, u, dv])
    (hA : μ.store.readBlock input.1 input.2 (2 * (n * n)) =
      some ((EntryCodec.pair K).packFinMatrix A))
    (hPar : μ.store.readBlock par.1 par.2 3 = some [R0, eps, beta])
    (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) {start finish : State K}
    (hmem : start.mem = μ) (ha : start.cur ≤ start.peak)
    (hr : Reference.instrumented I R τ (solve (node : StmtD))
      (Env.frame [n, L, fuel] [input, par, u, dv]) start = some finish) :
    Work finish.cost ≤ Work start.cost + 1000000 * (L+1) * (fuel+1) * (n+1)^2 := by
  subst μ
  let statement := solve (node (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst))
  let z := fun i : ℕ => (start.mem.store.length + i, 0)
  let arenas := arenaOperands (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)
    (z 6) (z 7) (z 8) (z 9) (z 10)
  have hArena : (List.range (arenaLengths n L).length).map z = arenas := by
    simp [arenas, z, arenaOperands, arenaLengths, List.range_succ]
  obtain ⟨inner, final, hInner, hmem, hcur, hcost, hfinal⟩ :=
    allocs_work (allocations := statement.splitAllocations.1)
      (body := statement.splitAllocations.2) (ns := arenaLengths n L)
      (ρ := Env.frame [n, L, fuel] [input, par, u, dv]) (a := start) (b := finish) (by rfl)
      ha (by rw [Stmt.allocsAs_splitAllocations]; exact hr)
  have hlength : inner.mem.store.length = start.mem.store.length + (arenaLengths n L).length := by
    rw [hmem]; exact Store.length_pushAll _ _
  have hlens (i : ℕ) (hi : i < (arenaLengths n L).length) :
      inner.mem.store.len (start.mem.store.length + i) = (arenaLengths n L)[i] := by
    rw [hmem]; exact Store.len_pushAll _ _ _ hi
  have hBelow : Store.Below start.mem.store.length start.mem.store inner.mem.store := by
    rw [hmem]; exact Store.below_pushAll _ _
  have hpos : inner.mem.pos = start.mem.pos := by rw [hmem]
  have hsAbove : Fp.blocks arenas (arenaLengths n L) ≤ Fp.above start.mem.store.length := by
    apply Fp.blocks_le_above
    intro b hb
    rw [← hArena] at hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact Nat.le_add_right _ _
  have hsRoom : inner.mem.Room arenas (arenaLengths n L) := by
    rw [← hArena]
    exact Mem.room_allocs inner.mem start.mem.store.length (arenaLengths n L) hlens
  have hsApart : Fp.Apart arenas (arenaLengths n L) := by
    rw [← hArena]
    exact Fp.apart_allocs start.mem.store.length (arenaLengths n L)
  have hsLive : inner.mem.Live arenas := by
    rw [← hArena]
    exact Mem.live_allocs inner.mem start.mem.store.length (arenaLengths n L) hlength
  have hlOld : inner.mem.Live [input, par, u, dv] := by
    intro b hb
    exact (hl b hb).trans_le (by rw [hlength]; exact Nat.le_add_right _ _)
  have hlBody := (Mem.live_append inner.mem _ _).mpr ⟨hlOld, hsLive⟩
  have hlInputs : start.mem.Live [input, par] :=
    fun b hb => hl b (List.mem_append_left [u, dv] hb)
  have hProtect : Fp.Disj (Fp.blocks arenas (arenaLengths n L))
      (Fp.blocks [input, par] [2 * (n * n), 3]) :=
    (Fp.blocks_disj_above hlInputs).symm.mono hsAbove le_rfl
  have hBodyRaw := instrumented_frame_body
    (body := solveBody (node (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst)))
    (d := [n, L, fuel]) (xs := [input, par, u, dv] ++ arenas) rfl rfl hcur hInner
  have hWork := solveBody_operationCount_le_of_arenas (μ := inner.mem) (τ := τ)
    (n := n) (L := L) (fuel := fuel) (base := start.mem.pos)
    (input := input) (par := par) (u := u) (dv := dv)
    (c := z 0) (ma := z 1) (ua := z 2) (qa := z 3) (ea := z 4) (sz := z 5)
    (kd := z 6) (kp := z 7) (lv := z 8) (su := z 9) (sg := z 10)
    M dec mm qr R0 eps beta A hS hL hC hMM hQR hQ hSample hLit hpos hlBody
    ((hBelow.readBlock (hl input (by simp)) _ _).trans hA)
    ((hBelow.readBlock (hl par (by simp)) _ _).trans hPar)
    hsRoom hsApart hProtect R (by rfl) (by exact hcur) hBodyRaw
  change Work inner.cost = Work start.cost + _ at hcost
  change Work finish.cost = Work final.cost + 11 at hfinal
  have hentry : Work inner.cost ≤ Work start.cost + 100 := by
    change Work inner.cost = Work start.cost + (List.map _ _).sum at hcost
    simp [statement, solve, Stmt.splitAllocations, Reference.index, work_core] at hcost
    omega
  simp [Reference.charge, Reference.dimensions, Reference.operands, Reference.index, work_core]
    at hWork
  nlinarith only [hWork, hentry, hfinal, Nat.zero_le (L*n^2), Nat.zero_le (L*n),
    Nat.zero_le L, Nat.zero_le (n^2), Nat.zero_le n, Nat.zero_le (fuel*n^2),
    Nat.zero_le (fuel*n), Nat.zero_le fuel, Nat.zero_le (L*fuel*n^2), Nat.zero_le (L*fuel*n),
    Nat.zero_le (L*fuel)]

end Source

section Canonical

variable {K : Type} [Inhabited K]
  {domain : (Fin 3 → ℕ) → Prop} {admitted : ∃ d, domain d}

/-- A canonical native spectral-bisection run has quadratic scalar and structural overhead
per level and Newton–Schulz update, priced with zero work for the matrix kernels. -/
theorem bisectionProgram_operationCount_le_of_exec
    (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    (hS : IsScalar M I) (hL : DimensionLiterals M I) (hC : IsCmp dec I)
    [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    (hQ : IndexQueries dec I) (hSample : IsSample I)
    (d : Fin 3 → ℕ) (x : (problem (K := K) domain admitted).Input d)
    (hLit : IsExactNatLit dec M (max (d 0) 4))
    (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) {τ : Tape K}
    {st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) K}
    (hr : exec (bisectionProgram (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst)) I R
      (problem (K := K) domain admitted).formats τ d
      ((problem (K := K) domain admitted).initial d x) = some st) :
    Work st.cost ≤ 1000000 * (d 1 + 1) * (d 2 + 1) * (d 0 + 1)^2 := by
  unfold exec at hr
  split_ifs at hr with ht
  obtain ⟨raw, hraw, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨hl, _, _, _, _⟩ := initial_problem_geometry d x
  have h := solve_operationCount_le_of_exec M dec mm qr
    (x.val.1.2 0) (x.val.1.2 1) (x.val.1.2 2) (inputMatrix d x)
    hS hL hC hMM hQR hQ hSample (τ := τ) (L := d 1) (fuel := d 2)
    (input := (0, 0)) (par := (1, 0)) (u := (2, 0)) (dv := (3, 0)) hLit hl
    (initial_readBlock_inputMatrix d x) (initial_parameter_words d x)
    R rfl (by simp [St.init]) hraw
  simpa only [St.init, map_zero, Nat.zero_add, St.reserveQueries] using h

end Canonical

end NLAlib.SpectralBisection
