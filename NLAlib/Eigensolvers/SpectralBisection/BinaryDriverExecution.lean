/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryComponentExecution

/-!
# Solver return and rescaling in the binary bisection driver

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.solveRescale_writes`
  composes the normalized solve and the actual in-place
  binary output pass. It identifies the returned basis, every stored eigenvalue and the tape
  position for either choice of dense kernels.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

/-- Matrix packing at the public entry preserves the supplied component words exactly. -/
theorem memory_matrix {K : Type} {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) (δ p : K) :
    (memory A δ p).store.readBlock 0 0 (2 * (n * n)) =
      some ((EntryCodec.pair K).packFinMatrix A) := by
  apply Store.readBlock_eq_some_iff.mpr
  refine ⟨by simp [EntryCodec.length_packFinMatrix, EntryCodec.pair, Nat.mul_comm], ?_⟩
  intro j hj
  simp only [memory, Store.get, List.getElem?_cons_zero, Option.bind_some, Nat.zero_add,
    List.getElem?_map]
  cases ((EntryCodec.pair K).packFinMatrix A)[j]? <;> rfl

/-- The initial scan of either public driver returns the maximum of the original words.
No scheduling, norm computation or random draw precedes this test. -/
theorem scan_input {K O : Type} [Inhabited K] (F : WordFormat K)
    (I : Interp O ScalarIndex.Queries K) (embed : SampledBinary.Operation → O)
    (hword : I.link (fun o => .inr (embed o)) = SampledBinary.interp F)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) (δ p : K) (τ : Tape K) :
    let initial := memory A δ p
    let N := 2 * (n * n)
    let words := (EntryCodec.pair K).packFinMatrix A
    Writes .total I τ (maxMagnitude.link (fun o => .inr (embed o)))
      (Env.frame [N] [(0, 0), (5, 0)]) (Store.inBlock 5 0 1)
      (fun μ => μ.pos = initial.pos ∧ ∃ peak, μ.store.get 5 0 = some peak ∧
        F.decode peak = ‖fun i : Fin N => F.decode (vec words i.val)‖)
      ⟨initial.store.push 1, initial.pos⟩ := by
  apply Writes.link
  rw [hword]
  apply maxMagnitude_writes (x := (0, 0)) (z := (5, 0))
  · simp [Mem.Live, Store.push, memory]
  · exact (Store.len_push_top (memory A δ p).store 1).symm ▸ Nat.zero_lt_one
  · norm_num
  · rw [Store.readBlock_push_of_lt (by simp [memory] : 0 < (memory A δ p).store.length)]
    exact memory_matrix A δ p

/-- The two halves of the nonzero arm, extracted from the executable tree. The first
half ends after the normalized matrix has been written. The second begins by reading the
depth and iteration count and contains the inner solve and the output pass. -/
def nonzeroStages {O : Type} (embed : SampledBinary.Operation → O)
    (lower : Table AutomaticOp O ScalarIndex.Queries) :
    Stmt O ScalarIndex.Queries × Stmt O ScalarIndex.Queries :=
  match (rangeSafeDriver embed lower).body with
  | .alloc _ (.seq _ (.ite _ _ _ _ (.alloc _ (.alloc _ (.alloc _ (.alloc _
      (.seq a (.seq b (.seq c (.seq d (.seq e (.seq f (.seq g (.seq h (.seq i tail))))))))))))))) =>
    (a.seq (b.seq (c.seq (d.seq (e.seq (f.seq (g.seq (h.seq i))))))), tail)
  | _ => (.abort, .abort)

/-- The loaded scratch frame of the nonzero arm, before its two runtime index binders. -/
def nonzeroFrame (n a b : ℕ) : Env :=
  ⟨[n, a, b, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩

/-- Enter the solver and its output pass in their actual caller frames. The only numerical
range condition for the output pass is successful scaling of each returned eigenvalue.
The solver's write footprint protects the scaling exponent. -/
theorem solveRescale_writes {K O : Type} [Inhabited K] (F : WordFormat K)
    (I : Interp O ScalarIndex.Queries K)
    (keep : Table SampledBinary.Operation O ScalarIndex.Queries)
    (hword : I.link keep = SampledBinary.interp F)
    {τ : Tape K} {m : Mem K} {ρ : Env} {ds rs : List IExp} {args rargs : List Operand}
    {inner : Stmt O ScalarIndex.Queries} {n L steps endPos : ℕ}
    {q : Matrix (Fin n) (Fin n) (K × K)} {v w : Fin n → K} {e : K}
    (hds : IExp.evalList ρ.idx ds = some [n, L, steps])
    (ha : Operand.evalList ρ args = some [(8, 0), (6, 0), (3, 0), (4, 0)])
    (hrs : IExp.evalList ρ.idx rs = some [n])
    (hra : Operand.evalList ρ rargs = some [(4, 0), (9, 0), (4, 0)])
    (hl : 9 < m.store.length) (he : m.store.get 9 0 = some e) (room : n ≤ m.store.len 4)
    (hs : ∀ i, signedScaleWord F (v i) e = some (w i))
    (hinner : Writes .total I τ inner (Env.frame [n, L, steps] [(8, 0), (6, 0), (3, 0), (4, 0)])
      (Fp.blocks [(3, 0), (4, 0)] [2 * (n * n), n])
      (fun μ => StoresResult n 0 0 (3, 0) (4, 0) (q, v) μ.store ∧ μ.pos = endPos) m) :
    Writes .total I τ ((Stmt.frame ds args inner).seq (.frame rs rargs (scaleComponents.link keep)))
      ρ (Fp.blocks [(3, 0), (4, 0)] [2 * (n * n), n]) (fun μ =>
        μ.store.readBlock 3 0 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix q) ∧
        μ.store.readBlock 4 0 n = some (List.ofFn w) ∧ μ.pos = endPos) m := by
  refine (hinner.in_frame hds ha (by simp [Mem.Live]; omega)).seq_le le_rfl fun μ hf hμ => ?_
  obtain ⟨hqv, hpos⟩ := hμ
  have hq := hqv.matrix_read
  have hv := hqv.values_read
  simp only [Nat.mul_zero, Nat.add_zero] at hq hv
  have hk : μ.store.get 9 0 = some e := by
    rw [hf.get_eq (by simp [Fp.blocks, Store.inBlock])]
    exact he
  let extend (u : Fin n → K) (i : ℕ) : K := if h : i < n then u ⟨i, h⟩ else default
  have hv' : μ.store.HoldsVec 4 0 n (extend v) := by
    intro i hi
    simpa [extend, hi] using Store.get_of_readBlock hv hi default
  have hw := scaleComponents_writes F (τ := τ) (x := (4, 0)) (k := (9, 0)) (y := (4, 0))
    (w := extend w) hv' hk (by simpa [hf.len_eq]) (Or.inr rfl) (by norm_num)
    (fun i hi => by simpa [extend, hi] using hs ⟨i, hi⟩)
  rw [← hword] at hw
  have hs' := (hw.link I keep).in_frame hrs hra (by simp [Mem.Live, hf.length_eq]; omega)
  refine hs'.mono (by fp_sub) fun ν hf' ⟨hvec, hpos'⟩ => ?_
  refine ⟨(hf'.readBlock_eq (by simp [Store.inBlock])).trans hq, ?_, hpos'.trans hpos⟩
  rw [Store.holdsVec_iff_readBlock.mp hvec]
  congr 1
  apply List.ext_getElem <;> simp only [List.length_map, List.length_range, List.length_ofFn,
    List.getElem_map, List.getElem_range, List.getElem_ofFn, Subsingleton.forall₂_iff]
  exact fun _ hi => dif_pos hi

/-- The bounds are enforced by the actual two index reads. The selected scalar or supplied
inner routine and the output pass both execute at the values those reads return. -/
theorem nonzeroTail_writes {K O : Type} [Inhabited K] (F : WordFormat K)
    (I : Interp O ScalarIndex.Queries K) (embed : SampledBinary.Operation → O)
    (lower : Table AutomaticOp O ScalarIndex.Queries)
    (hword : I.link (fun o => .inr (embed o)) = SampledBinary.interp F)
    (idx : IsToNat F.decode I) {n a b L steps endPos : ℕ} {τ : Tape K} {m : Mem K}
    {q : Matrix (Fin n) (Fin n) (K × K)} {v w : Fin n → K} {e l c : K}
    (hl : 9 < m.store.length) (he : m.store.get 9 0 = some e) (room : n ≤ m.store.len 4)
    (hL : m.store.get 7 0 = some l) (hd : F.decode l = L) (lb : L ≤ n + a + 20)
    (hC : m.store.get 7 1 = some c) (hc : F.decode c = steps)
    (cb : steps ≤ 8 * a + 16 * n + 4 * b + 200)
    (hs : ∀ i, signedScaleWord F (v i) e = some (w i))
    (hinner : Writes .total I τ ((bisectionProgram (Op := AutomaticOp)).body.link lower)
      (Env.frame [n, L, steps] [(8, 0), (6, 0), (3, 0), (4, 0)])
      (Fp.blocks [(3, 0), (4, 0)] [2 * (n * n), n])
      (fun μ => StoresResult n 0 0 (3, 0) (4, 0) (q, v) μ.store ∧ μ.pos = endPos) m) :
    Writes .total I τ (nonzeroStages embed lower).2 (nonzeroFrame n a b)
      (Fp.blocks [(3, 0), (4, 0)] [2 * (n * n), n]) (fun μ =>
        μ.store.readBlock 3 0 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix q) ∧
        μ.store.readBlock 4 0 n = some (List.ofFn w) ∧ μ.pos = endPos) m := by
  apply writes_bindIdx_of_decode_nat idx rfl rfl hL hd lb
  apply writes_bindIdx_of_decode_nat idx rfl rfl hC hc cb
  exact solveRescale_writes F I _ hword rfl rfl rfl rfl hl he room hs hinner

private theorem eval_seqNine {K O Q : Type} (I : Interp O Q K) (τ : Tape K) (ρ : Env)
    (m : Mem K) (a b c d e f g h i tail : Stmt O Q) :
    eval I τ (a.seq (b.seq (c.seq (d.seq (e.seq (f.seq (g.seq (h.seq (i.seq tail))))))))) ρ m =
    (eval I τ (a.seq (b.seq (c.seq (d.seq (e.seq (f.seq (g.seq (h.seq i)))))))) ρ m).bind
      (eval I τ tail ρ) := by
  simp only [eval, Option.bind_assoc]

/-- On the nonzero branch, the scalar and supplied-kernel drivers both run the deterministic
setup on four scratch buffers, followed by precisely the bounded solve/output suffix.
Popping the five buffers restores the public memory interface. The identity holds on failure
as well as success, so each phase's finite-range conditions can be checked separately. -/
theorem eval_nonzeroStages {K O : Type} (I : Interp O ScalarIndex.Queries K)
    (embed : SampledBinary.Operation → O) (lower : Table AutomaticOp O ScalarIndex.Queries)
    (τ : Tape K) (n a b : ℕ) {m scan : Mem K} (len : m.store.length = 5)
    (hscan : eval I τ (maxMagnitude.link (fun o => .inr (embed o)))
      (Env.frame [2 * (n * n)] [(0, 0), (5, 0)]) ⟨m.store.push 1, m.pos⟩ = some scan)
    (scanLen : scan.store.length = 6) (nz : I.test (Has.inj CmpTst.isZero) [] [(5, 0)] scan =
      some false) :
    let ρ := nonzeroFrame n a b
    let ms : Mem K := ⟨scan.store.pushAll [3, 2, 2 * (n * n), 4], scan.pos⟩
    let (prep, tail) := nonzeroStages embed lower
    eval I τ (rangeSafeDriver embed lower).body
      (Program.environment (b := 5) ![n, a, b]) m =
      ((eval I τ prep ρ ms).bind (eval I τ tail ρ)).map
        fun t => (⟨Store.pop^[5] t.store, t.pos⟩ : Mem K) := by
  have live : (⟨m.store.push 1, m.pos⟩ : Mem K).Live [(0, 0), (5, 0)] := by
    simp [Mem.Live, Store.push, len]
  change ((eval I τ _ _ ⟨m.store.push 1, m.pos⟩).map _) = _
  rw [show m.store.length = 5 from len]
  rw [show eval I τ _ _ ⟨m.store.push 1, m.pos⟩ =
    (eval I τ _ _ ⟨m.store.push 1, m.pos⟩).bind _ from rfl]
  change ((if (⟨m.store.push 1, m.pos⟩ : Mem K).Live [(0, 0), (5, 0)] then
      eval I τ (maxMagnitude.link (fun o => .inr (embed o)))
        (Env.frame [2 * (n * n)] [(0, 0), (5, 0)]) ⟨m.store.push 1, m.pos⟩
      else none).bind _).map _ = _
  rw [if_pos live, hscan]
  change ((I.test (Has.inj CmpTst.isZero) [] [(5, 0)] scan).bind _).map _ = _
  rw [nz]
  change ((eval I τ (Stmt.allocs
    [.const 3, .const 2, .const 2 * (.var 0 * .var 0), .const 4] _) _ scan).map _) = _
  rw [eval_allocs (ns := [3, 2, 2 * (n * n), 4]) rfl, scanLen, Option.map_map]
  rw [eval_seqNine]
  rfl

/-- The canonical counted execution has the same two-phase nonzero return, including
failure. This applies to both registered drivers with their respective well-typing proofs. -/
theorem exec_nonzeroStages {K O : Type} (I : Interp O ScalarIndex.Queries K)
    (embed : SampledBinary.Operation → O) (lower : Table AutomaticOp O ScalarIndex.Queries)
    (R : ResourceModel O ScalarIndex.Queries)
    (ht : (rangeSafeDriver embed lower).wellTyped R (fun _ => .cell) = true)
    (τ : Tape K) (n a b : ℕ) {m scan : Mem K} (len : m.store.length = 5)
    (hscan : eval I τ (maxMagnitude.link (fun o => .inr (embed o)))
      (Env.frame [2 * (n * n)] [(0, 0), (5, 0)]) ⟨m.store.push 1, m.pos⟩ = some scan)
    (scanLen : scan.store.length = 6)
    (nz : I.test (Has.inj CmpTst.isZero) [] [(5, 0)] scan = some false) :
    let ρ := nonzeroFrame n a b
    let ms : Mem K := ⟨scan.store.pushAll [3, 2, 2 * (n * n), 4], scan.pos⟩
    let (prep, tail) := nonzeroStages embed lower
    (exec (rangeSafeDriver embed lower) I R (fun _ => .cell) τ ![n, a, b] m).map St.mem =
      ((eval I τ prep ρ ms).bind (eval I τ tail ρ)).map
        fun t => (⟨Store.pop^[5] t.store, t.pos⟩ : Mem K) := by
  rw [exec_mem, Ops.run, if_pos ⟨ht, len⟩]
  exact eval_nonzeroStages I embed lower τ n a b len hscan scanLen nz

end NLAlib.SpectralBisection.BinaryPrograms
