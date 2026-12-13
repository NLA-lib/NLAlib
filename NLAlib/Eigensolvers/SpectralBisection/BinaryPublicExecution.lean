/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryPreparationExecution

/-!
# Counted nonzero Shah execution on incoming stored words

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.nonzeroResult`
  identifies the output of the complete counted operation
  program from the separate contracts of its schedule, normalization and inner solve.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

/-- Public program state after the maximum scan and allocation of the solver workspace. -/
def setupMemory {K : Type} {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) (δ p peak : K) :
    Mem K :=
  let initial := memory A δ p
  let scan := (⟨initial.store.push 1, initial.pos⟩ : Mem K).upd (5, 0) peak
  ⟨scan.store.pushAll [3, 2, 2 * (n * n), 4], scan.pos⟩

/-- The fixed parameter cells, including the two independently readable index words. -/
def ParameterTrace.memory {K : Type} {F : WordFormat K} {n : ℕ} {δ p : K}
    (tr : ParameterTrace F n δ p) (m : Mem K) : Mem K :=
  (m.updBlock (6, 0) [tr.word (6, 0), tr.word (6, 1), tr.word (6, 2)]).updBlock (7, 0)
    [tr.word (7, 0), tr.word (7, 1)]

/-- The memory seen by the inner solver. It depends only on the public input and the
deterministic finite-word trace, so it is fixed across random tapes. -/
def solverMemory {K : Type} [Inhabited K] {F : WordFormat K} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (K × K)) (δ p peak : K) (tr : ParameterTrace F n δ p)
    (v : MatrixPreparation F (2 * (n * n)) (vec ((EntryCodec.pair K).packFinMatrix A)) peak)
    : Mem K := v.memory (tr.memory (setupMemory A δ p peak))

private theorem scheduled_eq {K O : Type} {F : WordFormat K} {I : Interp O ScalarIndex.Queries K}
    {lower : Table AutomaticOp O ScalarIndex.Queries} {τ : Tape K} {n : ℕ} {δ p : K}
    (tr : ParameterTrace F n δ p) {m : Mem K}
    (hs : Writes .total I τ ((automaticSchedule (Op := AutomaticOp)).link lower) (parameterFrame n)
      (Fp.cells parameterOutputs) (fun t => t.pos = m.pos ∧ ∀ z ∈ parameterOutputs,
        t.store.cellFn z = some (tr.word z)) m) :
    eval I τ ((automaticSchedule (Op := AutomaticOp)).link lower) (parameterFrame n) m =
      some (tr.memory m) := by
  obtain ⟨t, ht, fr, pos, facts⟩ := hs
  have val (b i : ℕ) (h : (b, i) ∈ parameterOutputs) :
      t.store.get b i = some (tr.word (b, i)) := facts _ h
  have fr' : Store.EqOff (Store.inBlock 6 0 3 ⊔ Store.inBlock 7 0 2) m.store t.store := by
    apply fr.mono
    intro b i hi
    simp only [Fp.cells, parameterOutputs, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi | hi | hi | hi <;> cases hi <;> simp [Store.inBlock]
  have par : t.store.readBlock 6 0 3 =
      some [tr.word (6, 0), tr.word (6, 1), tr.word (6, 2)] := by
    simp [Store.readBlock, val 6 0 (by simp [parameterOutputs]),
      val 6 1 (by simp [parameterOutputs]), val 6 2 (by simp [parameterOutputs])]
  have lim : t.store.readBlock 7 0 2 = some [tr.word (7, 0), tr.word (7, 1)] := by
    simp [Store.readBlock, val 7 0 (by simp [parameterOutputs]),
      val 7 1 (by simp [parameterOutputs])]
  have eq : t = tr.memory m := congrArg₂ Mem.mk (fr'.eq_updBlock₂ par lim) pos
  rwa [eq] at ht

private theorem setup_facts {K : Type} {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K))
    (δ p peak : K) :
    let s := setupMemory A δ p peak
    s.store.length = 10 ∧ s.store.len 6 = 3 ∧ s.store.len 7 = 2 ∧
      s.store.len 8 = 2 * (n * n) ∧ s.store.len 9 = 4 ∧ s.store.len 4 = n ∧
      s.store.get 1 0 = some δ ∧ s.store.get 2 0 = some p ∧ s.store.get 5 0 = some peak ∧
      s.store.readBlock 0 0 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix A) := by
  dsimp only
  refine ⟨by simp [setupMemory, memory, Store.pushAll, Store.push], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · exact List.length_replicate
  · rfl
  · exact List.length_replicate
  · rfl
  · rfl
  · rfl
  · exact (Store.readBlock_congr (s' := (setupMemory A δ p peak).store)
      (s := (memory A δ p).store) (b := 0) (fun _ _ => rfl)).trans
      (memory_matrix A δ p)

/-- Both parameter stages are invoked on their actual incoming words and allocated capacities. -/
theorem kernelSchedule_input {K : Type} [Inhabited K] (F : WordFormat K)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (K × K)) (δ p peak : K) (tr : ParameterTrace F n δ p)
    (τ : Tape K) :
    Writes .total (kernelInterp F mm qr) τ
      ((automaticSchedule (Op := AutomaticOp)).link kernelTable)
      (parameterFrame n) (Fp.cells parameterOutputs) (fun t => t.pos = 0 ∧ ∀ z ∈ parameterOutputs,
        t.store.cellFn z = some (tr.word z)) (setupMemory A δ p peak) := by
  obtain ⟨sz, pc, lc, _, _, _, hd, hp, _⟩ := setup_facts A δ p peak
  exact kernelSchedule_writes F mm qr tr τ sz hd hp pc.ge lc.ge

/-- The scalar-linked schedule has the same checked readback as the supplied-kernel variant. -/
theorem scalarSchedule_input {K : Type} (F : WordFormat K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (K × K)) (δ p peak : K) (tr : ParameterTrace F n δ p)
    (τ : Tape K) :
    Writes .total (SampledBinary.interp F) τ ((automaticSchedule (Op := AutomaticOp)).link
      (automaticScalarTable.comp scheduleTable)) (parameterFrame n) (Fp.cells parameterOutputs)
      (fun t => t.pos = 0 ∧ ∀ z ∈ parameterOutputs, t.store.cellFn z = some (tr.word z))
      (setupMemory A δ p peak) := by
  obtain ⟨sz, pc, lc, _, _, _, hd, hp, _⟩ := setup_facts A δ p peak
  exact schedule_writes F tr τ sz hd hp pc.ge lc.ge

/-- The solver frame contains the computed parameter blocks and normalized matrix, the
saved original-unit exponent, and the original public output capacities. -/
theorem solverMemory_reads {K : Type} [Inhabited K] {F : WordFormat K} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (K × K)) (δ p peak : K) (tr : ParameterTrace F n δ p)
    (v : MatrixPreparation F (2 * (n * n)) (vec ((EntryCodec.pair K).packFinMatrix A)) peak) :
    let s := solverMemory A δ p peak tr v
    s.store.length = 10 ∧ s.pos = 0 ∧ s.store.len 3 = 2 * (n * n) ∧ s.store.len 4 = n ∧
      s.store.readBlock 8 0 (2 * (n * n)) = some ((List.range (2 * (n * n))).map v.normalized) ∧
      s.store.readBlock 6 0 3 = some [tr.word (6, 0), tr.word (6, 1), tr.word (6, 2)] ∧
      s.store.get 7 0 = some (tr.word (7, 0)) ∧ s.store.get 7 1 = some (tr.word (7, 1)) ∧
      s.store.get 9 0 = some v.exponent := by
  let m := setupMemory A δ p peak
  obtain ⟨len, pcap, lcap, bcap, kcap, wcap, _⟩ := setup_facts A δ p peak
  have qcap : m.store.len 3 = 2 * (n * n) := by
    exact List.length_replicate
  have par : ((m.updBlock (6, 0) [tr.word (6, 0), tr.word (6, 1), tr.word (6, 2)]).store).readBlock
      6 0 3 = some [tr.word (6, 0), tr.word (6, 1), tr.word (6, 2)] :=
    Store.readBlock_updBlock_same rfl (by simp [m, pcap])
  have lget (j : Fin 2) :
      (tr.memory m).store.get 7 j = some ([tr.word (7, 0), tr.word (7, 1)][j.val]) := by
    let vals := [tr.word (7, 0), tr.word (7, 1)]
    let parVals := [tr.word (6, 0), tr.word (6, 1), tr.word (6, 2)]
    have h := Store.get_updBlock (s := (m.updBlock (6, 0) parVals).store) (b := 7)
      (off := 0) (xs := vals) (by simp [vals, m, lcap]) (show j.val < vals.length from j.isLt)
    rw [List.getElem?_eq_getElem (show j.val < vals.length from j.isLt)] at h
    simpa [ParameterTrace.memory, vals, parVals] using h
  have qcap' : (setupMemory A δ p peak).store.len 3 = _ := qcap
  dsimp only
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [solverMemory, MatrixPreparation.memory, ParameterTrace.memory, len]
  · simp [solverMemory, MatrixPreparation.memory, ParameterTrace.memory, qcap']
  · simp [solverMemory, MatrixPreparation.memory, ParameterTrace.memory, wcap]
  · apply Store.readBlock_updBlock_same (by simp)
    simp [ParameterTrace.memory, bcap]
  · simpa [solverMemory, MatrixPreparation.memory, ParameterTrace.memory, m,
      Store.readBlock_updBlock_of_buf_ne, Store.readBlock_upd_of_buf_ne] using par
  · simpa [solverMemory, MatrixPreparation.memory, m, Store.get_updBlock_of_buf_ne,
      Store.get_upd_of_buf_ne] using lget 0
  · simpa [solverMemory, MatrixPreparation.memory, m, Store.get_updBlock_of_buf_ne,
      Store.get_upd_of_buf_ne] using lget 1
  · simp [solverMemory, MatrixPreparation.memory, ParameterTrace.memory,
      Store.get_updBlock_of_buf_ne,
      Store.get_upd_of_idx_ne, Store.get_upd_self, kcap]

/-- A complete nonzero counted call returns the basis of its normalized solve and each
eigenvalue scaled back to the original input units. The program constructs the solver
memory from the stored input, the scalar schedule and the checked normalization operations. -/
theorem nonzeroResult {K O : Type} [Inhabited K] (F : WordFormat K)
    (I : Interp O ScalarIndex.Queries K) (embed : SampledBinary.Operation → O)
    (lower : Table AutomaticOp O ScalarIndex.Queries) (R : ResourceModel O ScalarIndex.Queries)
    (ht : (rangeSafeDriver embed lower).wellTyped R (fun _ => .cell) = true)
    (hword : I.link (fun o => .inr (embed o)) = SampledBinary.interp F)
    (hinj : Function.Injective F.decode) {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K))
    (δ p peak : K) (tr : ParameterTrace F n δ p)
    (v : MatrixPreparation F (2 * (n * n)) (vec ((EntryCodec.pair K).packFinMatrix A)) peak)
    (nonzero : F.decode peak ≠ 0)
    (maximum : F.decode peak = ‖fun i : Fin (2 * (n * n)) =>
      F.decode (vec ((EntryCodec.pair K).packFinMatrix A) i.val)‖)
    (τ : Tape K) {L steps a b endPos : ℕ}
    (depth : F.decode (tr.word (7, 0)) = L) (fuel : F.decode (tr.word (7, 1)) = steps)
    (capL : L ≤ n + a + 20) (capC : steps ≤ 8 * a + 16 * n + 4 * b + 200)
    (schedule : Writes .total I τ ((automaticSchedule (Op := AutomaticOp)).link lower)
      (parameterFrame n) (Fp.cells parameterOutputs) (fun t => t.pos = 0 ∧ ∀ z ∈ parameterOutputs,
        t.store.cellFn z = some (tr.word z)) (setupMemory A δ p peak))
    (norm : ∀ t : Mem K, t.store.length = 10 → 4 ≤ t.store.len 9 →
      t.store.readBlock 8 0 (2 * (n * n)) = some ((List.range (2 * (n * n))).map v.first) →
      eval I τ ((Schur.frobNormStage (O := AutomaticOp)).link lower)
        (Env.frame [n] [(8, 0), (9, 2)]) t = some (t.upd (9, 2) v.norm))
    {q : Matrix (Fin n) (Fin n) (K × K)} {vals w : Fin n → K}
    (inner : Writes .total I τ ((bisectionProgram (Op := AutomaticOp)).body.link lower)
      (Env.frame [n, L, steps] [(8, 0), (6, 0), (3, 0), (4, 0)])
      (Fp.blocks [(3, 0), (4, 0)] [2 * (n * n), n])
      (fun μ => StoresResult n 0 0 (3, 0) (4, 0) (q, vals) μ.store ∧ μ.pos = endPos)
      (solverMemory A δ p peak tr v))
    (output : ∀ i, signedScaleWord F (vals i) v.exponent = some (w i)) :
    ∃ st, exec (rangeSafeDriver embed lower) I R (fun _ => .cell) τ ![n, a, b] (memory A δ p) =
        some st ∧ st.mem.store.readBlock 3 0 (2 * (n * n)) =
          some ((EntryCodec.pair K).packFinMatrix q) ∧
        st.mem.store.readBlock 4 0 n = some (List.ofFn w) ∧ st.mem.pos = endPos := by
  let baseMem := memory A δ p
  let scanMem := (⟨baseMem.store.push 1, baseMem.pos⟩ : Mem K).upd (5, 0) peak
  let initial := setupMemory A δ p peak
  let ready := tr.memory initial
  have lc : scanMem.store.length = 6 := rfl
  obtain ⟨scan, hscan, frame, pos, found, hfound, hmaximum⟩ := scan_input F I embed hword A δ p τ
  obtain rfl := hinj (hmaximum.trans maximum.symm)
  have eqScan : scan = scanMem := congrArg₂ Mem.mk (frame.eq_updBlock
    (Store.readBlock_one_of_get hfound)) pos
  subst scan
  have cmp : IsCmp F.decode (SampledBinary.interp F) := by
    intro c d args m xs h
    change (m.readBlocks args c.lens).map _ = _
    rw [h]; rfl
  rw [← hword] at cmp
  have cmpI : IsCmp F.decode I := cmp
  have nz : I.test (Has.inj CmpTst.isZero) [] [(5, 0)] scanMem = some false := by
    simpa [nonzero] using cmpI.test_isZero (m := scanMem) (x := (5, 0)) (d := []) hfound
  have idx : IsToNat F.decode (SampledBinary.interp F) := by
    intro args m xs h
    change (m.readBlocks args _).bind _ = _
    rw [h]; rfl
  rw [← hword] at idx
  obtain ⟨li, _, _, bi, ki, _, _, _, peakAt, matrixAt⟩ := setup_facts A δ p found
  have sch := scheduled_eq tr schedule
  have hpk : ready.store.get 5 0 = some found := by
    simpa [ready, initial, ParameterTrace.memory, Store.get_upd_of_buf_ne] using peakAt
  have hmat : ready.store.HoldsVec 0 0 (2 * (n * n))
      (vec ((EntryCodec.pair K).packFinMatrix A)) := by
    apply Store.holdsVec_of_readBlock
    simpa [ready, initial, ParameterTrace.memory, Store.readBlock_upd_of_buf_ne] using matrixAt
  have pre := prepare_eval F I embed lower hword τ n a b li sch
    (by simpa [ready, initial, ParameterTrace.memory] using li) v hpk hmat
    (by simp [ParameterTrace.memory, bi])
    (by simp [ParameterTrace.memory, ki]) norm
  obtain ⟨size, _, _, wlen, _, _, Lword, cword, expWord⟩ := solverMemory_reads A δ p found tr v
  obtain ⟨out, tail, fr, basis, eig, done⟩ := nonzeroTail_writes F I embed lower hword idx
    (by omega) expWord wlen.ge Lword depth capL cword fuel capC output inner
  have result := exec_nonzeroStages I embed lower R ht τ n a b rfl hscan lc nz
  change (exec _ _ _ _ _ _ _).map St.mem = ((eval I τ (nonzeroStages embed lower).1
    (nonzeroFrame n a b) (setupMemory A δ p found)).bind
    (eval I τ (nonzeroStages embed lower).2 (nonzeroFrame n a b))).map _ at result
  change eval _ _ _ _ _ = some (solverMemory A δ p found tr v) at pre
  rw [pre, Option.bind_some, tail, Option.map_some] at result
  obtain ⟨st, ret, state⟩ := Option.map_eq_some_iff.mp result
  have below := Store.below_iterate_pop (L := 5) 5 (fr.length_eq.trans size)
  refine ⟨st, ret, ?_, ?_, ?_⟩
  · rw [state]; exact (below.readBlock (by norm_num : 3 < 5) _ _).trans basis
  · rw [state]; exact (below.readBlock (by norm_num : 4 < 5) _ _).trans eig
  · rw [state]; exact done

/-- The counted supplied-kernel implementation returns the normalized solve's actual basis
and the successfully rescaled finite eigenvalues. Its control capacities are format constants. -/
theorem kernelNonzeroResult {K : Type} [Inhabited K] (F : WordFormat K)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (work space : MatrixOp → List ℕ → ℕ)
    (hinj : Function.Injective F.decode) {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K))
    (δ p peak : K) (tr : ParameterTrace F n δ p)
    (v : MatrixPreparation F (2 * (n * n)) (vec ((EntryCodec.pair K).packFinMatrix A)) peak)
    (nonzero : F.decode peak ≠ 0)
    (maximum : F.decode peak = ‖fun i : Fin (2 * (n * n)) =>
      F.decode (vec ((EntryCodec.pair K).packFinMatrix A) i.val)‖)
    (τ : Tape K) {L steps endPos : ℕ}
    (depth : F.decode (tr.word (7, 0)) = L) (fuel : F.decode (tr.word (7, 1)) = steps)
    (capL : L ≤ n + SampledBinary.requestExponent F + 20)
    (capC : steps ≤ 8 * SampledBinary.requestExponent F + 16 * n +
      4 * SampledBinary.requestExponent F + 200)
    (norm : ∀ t : Mem K, t.store.length = 10 → 4 ≤ t.store.len 9 →
      t.store.readBlock 8 0 (2 * (n * n)) = some ((List.range (2 * (n * n))).map v.first) →
      eval (kernelInterp F mm qr) τ ((Schur.frobNormStage (O := AutomaticOp)).link kernelTable)
        (Env.frame [n] [(8, 0), (9, 2)]) t = some (t.upd (9, 2) v.norm))
    {q : Matrix (Fin n) (Fin n) (K × K)} {vals w : Fin n → K}
    (inner : Writes .total (kernelInterp F mm qr) τ
      ((bisectionProgram (Op := AutomaticOp)).body.link kernelTable)
      (Env.frame [n, L, steps] [(8, 0), (6, 0), (3, 0), (4, 0)])
      (Fp.blocks [(3, 0), (4, 0)] [2 * (n * n), n])
      (fun μ => StoresResult n 0 0 (3, 0) (4, 0) (q, vals) μ.store ∧ μ.pos = endPos)
      (solverMemory A δ p peak tr v))
    (output : ∀ i, signedScaleWord F (vals i) v.exponent = some (w i)) :
    ∃ st, kernelRun F mm qr work space A δ p τ = some st ∧
        st.mem.store.readBlock 3 0 (2 * (n * n)) =
          some ((EntryCodec.pair K).packFinMatrix q) ∧
        st.mem.store.readBlock 4 0 n = some (List.ofFn w) ∧ st.mem.pos = endPos := by
  exact nonzeroResult F (kernelInterp F mm qr) Sum.inl kernelTable (kernelResources work space)
    (automaticKernels_wellTyped work space) rfl hinj A δ p peak tr v nonzero maximum τ depth fuel
    capL capC (kernelSchedule_input F mm qr A δ p peak tr τ) norm inner output

/-- The closed implementation returns the computed basis and eigenvalues in original units
when its normalized scalar solve satisfies its contract at this input and tape. -/
theorem scalarNonzeroResult {K : Type} [Inhabited K] (F : WordFormat K)
    (hinj : Function.Injective F.decode) {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K))
    (δ p peak : K) (tr : ParameterTrace F n δ p)
    (v : MatrixPreparation F (2 * (n * n)) (vec ((EntryCodec.pair K).packFinMatrix A)) peak)
    (nonzero : F.decode peak ≠ 0)
    (maximum : F.decode peak = ‖fun i : Fin (2 * (n * n)) =>
      F.decode (vec ((EntryCodec.pair K).packFinMatrix A) i.val)‖)
    (τ : Tape K) {L steps endPos : ℕ}
    (depth : F.decode (tr.word (7, 0)) = L) (fuel : F.decode (tr.word (7, 1)) = steps)
    (capL : L ≤ n + SampledBinary.requestExponent F + 20)
    (capC : steps ≤ 8 * SampledBinary.requestExponent F + 16 * n +
      4 * SampledBinary.requestExponent F + 200)
    (norm : ∀ t : Mem K, t.store.length = 10 → 4 ≤ t.store.len 9 →
      t.store.readBlock 8 0 (2 * (n * n)) = some ((List.range (2 * (n * n))).map v.first) →
      eval (SampledBinary.interp F) τ ((Schur.frobNormStage (O := AutomaticOp)).link
        (automaticScalarTable.comp scheduleTable))
        (Env.frame [n] [(8, 0), (9, 2)]) t = some (t.upd (9, 2) v.norm))
    {q : Matrix (Fin n) (Fin n) (K × K)} {vals w : Fin n → K}
    (inner : Writes .total (SampledBinary.interp F) τ
      ((bisectionProgram (Op := AutomaticOp)).body.link (automaticScalarTable.comp scheduleTable))
      (Env.frame [n, L, steps] [(8, 0), (6, 0), (3, 0), (4, 0)])
      (Fp.blocks [(3, 0), (4, 0)] [2 * (n * n), n])
      (fun μ => StoresResult n 0 0 (3, 0) (4, 0) (q, vals) μ.store ∧ μ.pos = endPos)
      (solverMemory A δ p peak tr v))
    (output : ∀ i, signedScaleWord F (vals i) v.exponent = some (w i)) :
    ∃ st, run F A δ p τ = some st ∧
        st.mem.store.readBlock 3 0 (2 * (n * n)) =
          some ((EntryCodec.pair K).packFinMatrix q) ∧
        st.mem.store.readBlock 4 0 n = some (List.ofFn w) ∧ st.mem.pos = endPos := by
  exact nonzeroResult F (SampledBinary.interp F) id (automaticScalarTable.comp scheduleTable)
    SampledBinary.resources automatic_wellTyped rfl hinj A δ p peak tr v nonzero maximum τ
    depth fuel capL capC (scalarSchedule_input F A δ p peak tr τ) norm inner output

end NLAlib.SpectralBisection.BinaryPrograms
