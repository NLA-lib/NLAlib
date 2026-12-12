/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomatic
public import NLAlib.Eigensolvers.SpectralBisection.AutomaticBranches
public import NLAlib.Eigensolvers.FrobeniusNormWord

/-!
# Counted execution of the relative automatic driver

The zero branch returns an identity matrix and zero eigenvalues before parameter
selection. Its execution therefore works for arbitrary bounds on the parameter searches.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.run_zero` evaluates the scalar zero branch.
* `NLAlib.SpectralBisection.RelativeAutomatic.exec_of_nonzero` composes the nonzero branch
  with the parameter and inner-solver contracts.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic

open Ops

/-- The automatic driver reads the resident input matrix from its first buffer. -/
theorem memory_holdsMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (δ p : ℝ) :
    HoldsMatrix (0, 0) A (memory A δ p).store := by
  apply Store.readBlock_eq_some_iff.mpr
  refine ⟨length_matrixWords A, fun j _ => ?_⟩
  simp only [memory, Store.get, List.getElem?_cons_zero, Option.bind_some, Nat.zero_add,
    List.getElem?_map]
  cases (matrixWords A)[j]? <;> rfl

/-- The actual scalar value selected for the zero test is a two-sided Frobenius
norm estimate. The bound is uniform over tapes and supplied dense kernels. -/
theorem normWord_bounds {u : ℝ} (F : Arithmetic u) {n : ℕ}
    {I : Interp DenseOp ScalarIndex.Queries ℝ} (hS : IsScalar F.machine I)
    (A : Matrix (Fin n) (Fin n) ℂ) (small : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2) :
    frobNorm A / 2 ≤ FrobeniusScaling.normWord F.machine A ∧
      FrobeniusScaling.normWord F.machine A ≤ 2 * frobNorm A := by
  let m := memory A 0 0
  have hA := memory_holdsMatrix A 0 0
  have live : m.Live [(0,0),(1,0)] := by simp [Mem.Live,m,memory]
  have room : 0 < m.store.len 1 := by change 0 < 1; decide
  let tape : Tape ℝ := fun _ _ => 0
  obtain ⟨s, hs, _, _, hz⟩ := FrobeniusScaling.frobNormStage_writes_word (τ := tape)
    hS live hA room
  obtain ⟨t, ht, _, z, read, lo, hi⟩ := Schur.frobNormStage_frobNormEstimateContract_half
    hS F.accurate small (tape := tape) A le_rfl hA live room (by decide)
  rw [hs] at ht
  cases Option.some.inj ht
  rw [hz] at read
  cases Option.some.inj read
  exact ⟨by linarith, hi⟩

/-- On the zero input the complete program returns the identity and zero eigenvalues
for every tape and search capacity, without consuming a sample. -/
theorem zero_exec {u : ℝ} (F : Arithmetic u) {n a b : ℕ} (δ p : ℝ) (τ : Tape ℝ)
    (I : Interp DenseOp ScalarIndex.Queries ℝ) (R : ResourceModel DenseOp ScalarIndex.Queries)
    (ht : dense.wellTyped R (fun _ => .cell) = true) (hS : IsScalar F.machine I)
    (hC : IsCmp id I) (h1 : F.machine.lit 1 = 1)
    (small : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2) :
    ∃ st, exec dense I R (fun _ => .cell) τ ![n, a, b] (memory (0 : Matrix (Fin n) (Fin n) ℂ) δ p)
        = some st ∧ automaticResult n st.mem = some (1, 0) ∧ st.mem.pos = 0 := by
  let A : Matrix (Fin n) (Fin n) ℂ := 0
  let m := memory A δ p
  let ms : Mem ℝ := ⟨m.store.push 1, m.pos⟩
  have hms : ms.store.length = 6 := rfl
  have live : ms.Live [(0, 0), (5, 0)] := by simp [Mem.Live, hms]
  have hA : HoldsMatrix (0, 0) A ms.store :=
    (memory_holdsMatrix A δ p).of_below (Store.below_push _ _) (by change 0 < 5; decide)
  have hz : 0 < ms.store.len 5 := by change 0 < 1; decide
  obtain ⟨sc, ran, fr, hp, read⟩ :=
    FrobeniusScaling.frobNormStage_writes_word (τ := τ) hS live hA hz
  obtain ⟨lo, hi⟩ := normWord_bounds F hS A small
  have hzero : FrobeniusScaling.normWord F.machine A = 0 := by
    simp only [A, frobNorm_zero, mul_zero, zero_div] at lo hi ⊢
    exact le_antisymm hi lo
  rw [hzero] at read
  have cond : I.test (Has.inj CmpTst.isZero) [] [(5, 0)] sc = some true := by
    simpa using hC.test_isZero (d := []) (x := (5, 0)) read
  have scLen : sc.store.length = 6 := fr.length_eq.trans hms
  have h0 : F.machine.lit 0 = 0 := by simpa using F.accurate.lit 0
  have qr : 2 * (n * n) ≤ sc.store.len 3 := by
    rw [fr.len_eq]; exact List.length_replicate.ge
  have er : n ≤ sc.store.len 4 := by rw [fr.len_eq]; exact List.length_replicate.ge
  let frame : Env := ⟨[n, a, b, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5]⟩
  obtain ⟨endMem, zeroBranch, shape, qwords, ewords, pos⟩ := automaticZero_writes
    (m := sc) (q := (3, 0)) (e := (4, 0)) (ρ := frame) (ds := [.var 0])
    (qa := [⟨3, .var 6⟩]) (ea := [⟨4, .var 7⟩]) (τ := τ) hS h0 h1 rfl rfl rfl
    (by simp [Mem.Live, scLen]) (by simp [Mem.Live, scLen])
    (by simpa using qr) (by simpa using er) (by decide)
  have returns : (exec dense I R (fun _ => .cell) τ ![n, a, b] m).map St.mem =
      some (⟨endMem.store.pop, endMem.pos⟩ : Mem ℝ) := by
    rw [exec_mem, Ops.run, if_pos ⟨ht, rfl⟩]
    change ((if ms.Live [(0, 0), (5, 0)] then eval I τ Schur.frobNormStage
      (Env.frame [n] [(0, 0), (5, 0)]) ms else none).bind _).map _ = _
    rw [if_pos live, ran]
    change ((I.test (Has.inj CmpTst.isZero) [] [(5, 0)] sc).bind _).map _ = _
    rw [cond]
    change (eval I τ _ frame sc).map _ = _
    exact congrArg (Option.map (fun t : Mem ℝ => (⟨t.store.pop, t.pos⟩ : Mem ℝ))) zeroBranch
  obtain ⟨st, ret, state⟩ := Option.map_eq_some_iff.mp returns
  have below := Store.below_pop (L := 5) (shape.length_eq.trans scLen)
  refine ⟨st, ret, ?_, by rw [state]; exact pos.trans hp⟩
  rw [state]
  change endMem.store.readBlock 3 0 _ = some (matrixWords _) at qwords
  simp [automaticResult, below.readBlock (by decide : 3 < 5),
    below.readBlock (by decide : 4 < 5), qwords, ewords]
  rfl

/-- With supplied kernels the zero branch always completes and returns the exact
identity diagonalization under the norm precision condition and an exact unit literal. -/
theorem runDense_zero {u : ℝ} (F : Arithmetic u) {n a b : ℕ}
    (δ p : ℝ) (τ : Tape ℝ) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (w v : MatrixOp → List ℕ → ℕ) (h1 : F.machine.lit 1 = 1)
    (small : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2) :
    ∃ st, runDense F a b mm qr w v (0 : Matrix (Fin n) (Fin n) ℂ) δ p τ = some st ∧
      automaticResult n st.mem = some (1, 0) ∧ st.mem.pos = 0 := by
  have laws := denseInterp_contracts F.machine id (EntryCodec.pair ℝ) mm qr
  exact zero_exec F δ p τ _ _ (dense_wellTyped w v) laws.1 laws.2.2.2.2.2.1 h1 small

/-- Expansion of the matrix kernels preserves every output word and the tape position.
The two executions retain their own primitive counts and workspace charges. -/
theorem scalar_map_mem {u : ℝ} (F : Arithmetic u) (a b : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (δ p : ℝ) (τ : Tape ℝ)
    (w v : MatrixOp → List ℕ → ℕ) :
    (run F a b A δ p τ).map St.mem =
      (exec dense ((interp F).link SpectralSubdivision.scalarTable) (Dense.resources w v)
        (fun _ => .cell) τ ![n, a, b] (memory A δ p)).map St.mem := by
  unfold run
  rw [exec_mem, exec_mem]
  exact Program.run_link dense SpectralSubdivision.scalarTable (interp F) (Dense.resources w v)
    resources _ _ _ _ (dense_wellTyped w v) scalar_wellTyped

private def scalarFns (M : Machine ℝ) : SpectralSubdivision.ScalarOperation → BlockFn ℝ
  | .inl (.inl o) => M.fn o
  | .inl (.inr (.draw stream)) => BlockFn.draw stream
  | .inr o => M.indexOperation o

/-- After matrix expansion, every other operation and each query retains its original
interpretation. The dense interpretation can be used directly in the execution bridge. -/
theorem scalar_link_laws {u : ℝ} (F : Arithmetic u) :
    let I := (interp F).link SpectralSubdivision.scalarTable
    IsScalar F.machine I ∧ DimensionLiterals F.machine I ∧ IsCmp id I ∧
      IndexQueries id I ∧ IsSample I := by
  dsimp only
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro o
    exact Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (scalarFns F.machine) .total
      (.inl (.inl o)) AnyOperands
  · exact Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (scalarFns F.machine) .total
      (.inr .lit) AnyOperands
  · exact Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (scalarFns F.machine) .total
      (.inr .toScalar) AnyOperands
  · exact (ScalarIndex.interp_contracts F.machine id).2.2.1
  · exact (ScalarIndex.interp_contracts F.machine id).2.2.2
  · exact (ScalarIndex.interp_contracts F.machine id).2.2.2
  · intro stream
    exact Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (scalarFns F.machine) .total
      (.inl (.inr (.draw stream))) AnyOperands

/-- The zero return also holds for the scalar-linked implementation. -/
theorem run_zero {u : ℝ} (F : Arithmetic u) {n a b : ℕ}
    (δ p : ℝ) (τ : Tape ℝ) (h1 : F.machine.lit 1 = 1)
    (small : (2 * (n : ℝ) ^ 2 + 2) * u ≤ 1 / 2) :
    ∃ st, run F a b (0 : Matrix (Fin n) (Fin n) ℂ) δ p τ = some st ∧
      automaticResult n st.mem = some (1, 0) ∧ st.mem.pos = 0 := by
  let w := fun (_ : MatrixOp) (_ : List ℕ) => 0
  obtain ⟨hs, _, hc, _, _⟩ := scalar_link_laws F
  obtain ⟨out, ret, res, pos⟩ := zero_exec (a := a) (b := b) F δ p τ _ _
    (dense_wellTyped w w) hs hc h1 small
  have eqn := scalar_map_mem F a b (0 : Matrix (Fin n) (Fin n) ℂ) δ p τ w w
  rw [ret, Option.map_some] at eqn
  obtain ⟨st, run, mem⟩ := Option.map_eq_some_iff.mp eqn
  exact ⟨st, run, mem ▸ res, mem ▸ pos⟩

/-- Sequence after allocating all nonzero-branch scratch buffers, retaining the
driver's original operands and indexed stack frame. -/
def nonzeroBody : Stmt DenseOp ScalarIndex.Queries :=
  match dense.body with
  | .alloc _ (.seq _ (.ite _ _ _ _ (.alloc _ (.alloc _ (.alloc _ (.alloc _ body)))))) => body
  | _ => .skip

private theorem result_of_below {n L : ℕ} {s t : Store ℝ} {pos : ℕ}
    (hl : 4 < L) (hb : Store.Below L s t) :
    automaticResult n ⟨t, pos⟩ = automaticResult n ⟨s, pos⟩ := by
  unfold automaticResult
  simp only [hb.readBlock (by omega : 3 < L), hb.readBlock hl]

/-- Compose scale selection, normalization, parameter setup and the inner solve in their
actual stack frame. Independent local contracts for the three named stages suffice. -/
theorem nonzeroBody_writes {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) {n a b : ℕ} {A B Q : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℝ}
    {δ p z : ℝ} {par lim : List ℝ} {τ : Tape ℝ} {m : Mem ℝ}
    (hlen : m.store.length = 10) (hA : HoldsMatrix (0, 0) A m.store)
    (hd : m.store.get 1 0 = some δ) (hp : m.store.get 2 0 = some p)
    (hz : m.store.get 5 0 = some z) (qroom : 2 * (n * n) ≤ m.store.len 3)
    (eroom : n ≤ m.store.len 4) (sroom : 1 ≤ m.store.len 6)
    (broom : 2 * n * n ≤ m.store.len 7)
    (proom : 3 ≤ m.store.len 8) (lroom : 2 ≤ m.store.len 9) (pos : m.pos = 0)
    (norm : ∀ t : Mem ℝ, HoldsMatrix (0, 0) A t.store →
      t.store.get 6 0 = some (M.add (M.add z z) (M.add z z)) → 2 * n * n ≤ t.store.len 7 →
      Writes .total I τ normalize (Env.frame [2 * n * n] [(0, 0), (6, 0), (7, 0)])
        (Store.inBlock 7 0 (2 * n * n))
        (fun v => HoldsMatrix (7, 0) B v.store ∧ v.pos = t.pos) t)
    (parameters : ∀ t : Mem ℝ, t.store.length = 10 → t.store.get 1 0 = some δ →
      t.store.get 2 0 = some p → 3 ≤ t.store.len 8 → 2 ≤ t.store.len 9 →
      Writes .total I τ schedule
        (Env.frame [n, 32 * (n + a + b + 16)] [(1, 0), (2, 0), (8, 0), (9, 0), (9, 1)])
        (Store.inBlock 8 0 3 ⊔ Store.inBlock 9 0 2)
        (fun v => v.store.readBlock 8 0 3 = some par ∧
          v.store.readBlock 9 0 2 = some lim ∧ v.pos = t.pos) t)
    (tail : ∀ t : Mem ℝ, t.store.length = 10 → t.pos = 0 →
      HoldsMatrix (7, 0) B t.store → t.store.get 6 0 = some (M.add (M.add z z) (M.add z z)) →
      t.store.readBlock 8 0 3 = some par → t.store.readBlock 9 0 2 = some lim →
      2 * (n * n) ≤ t.store.len 3 → n ≤ t.store.len 4 →
      Writes .total I τ solveAndRescale
        (Env.frame [n,a,b] [(7,0),(8,0),(9,0),(6,0),(3,0),(4,0)])
        (Fp.blocks [(3,0),(4,0)] [2 * (n * n),n])
        (fun v => automaticResult n v = some (Q,d)) t) :
    Writes .total I τ nonzeroBody
      ⟨[n,a,b,0,0,0,0,0], [0,1,2,3,4,5,6,7,8,9]⟩ (Fp.above 3)
      (fun v => automaticResult n v = some (Q,d)) m := by
  let ρ : Env := ⟨[n,a,b,0,0,0,0,0], [0,1,2,3,4,5,6,7,8,9]⟩
  have le6 : Store.inBlock 6 0 1 ≤ Fp.above 3 := fun i j h => by
    rcases h with ⟨rfl,_,_⟩; norm_num [Fp.above]
  unfold nonzeroBody
  refine (writes_call_bin (ρ := ρ) (τ := τ) (md := .total) (hS .add)
    (x := (5,0)) (y := (5,0)) (z := (6,0)) rfl rfl trivial hz hz rfl
    (fun _ => ⟨by simp [Mem.Live,hlen], sroom⟩)).seq_le le6 fun t ht ⟨pt, rt⟩ => ?_
  refine (writes_call_bin (ρ := ρ) (τ := τ) (md := .total) (hS .add)
    (x := (6,0)) (y := (6,0)) (z := (6,0)) rfl rfl trivial rt rt rfl
    (fun _ => ⟨by simp [Mem.Live,ht.length_eq,hlen], by rw [ht.len_eq]; exact sroom⟩)).seq_le
      le6 fun v hv ⟨pv, scale⟩ => ?_
  have ha := (hA.of_eqOff ht (Fp.disj_inBlock_of_ne (by decide))).of_eqOff hv
    (Fp.disj_inBlock_of_ne (by decide))
  have vn := norm v ha scale (by rwa [hv.len_eq, ht.len_eq])
  refine (vn.in_frame rfl rfl (by simp [Mem.Live,hv.length_eq,ht.length_eq,hlen])).seq_le
    (fun i j h => by rcases h with ⟨rfl,_,_⟩; norm_num [Fp.above]) fun w hw ⟨Bwords, pw⟩ => ?_
  have wl : w.store.length = 10 := hw.length_eq.trans (hv.length_eq.trans (ht.length_eq.trans hlen))
  have pr := parameters w wl
    (by rw [hw.get_eq (by simp [Store.inBlock]), hv.get_eq (by simp [Store.inBlock]),
            ht.get_eq (by simp [Store.inBlock])]; exact hd)
    (by rw [hw.get_eq (by simp [Store.inBlock]), hv.get_eq (by simp [Store.inBlock]),
            ht.get_eq (by simp [Store.inBlock])]; exact hp)
    (by rwa [hw.len_eq,hv.len_eq,ht.len_eq]) (by rwa [hw.len_eq,hv.len_eq,ht.len_eq])
  refine (pr.in_frame rfl rfl (by simp [Mem.Live,wl])).seq_le
    (fun i j h => by rcases h with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> norm_num [Fp.above])
    fun t' ht' ⟨params, limits, pt'⟩ => ?_
  have wt := tail t' (ht'.length_eq.trans wl) (pt'.trans (pw.trans (pv.trans (pt.trans pos))))
    (Bwords.of_eqOff ht' (by
      rw [Fp.disj_sup_left]; constructor <;> apply Fp.disj_inBlock_of_ne <;> decide))
    (by rw [ht'.get_eq (by simp [Store.inBlock]), hw.get_eq (by simp [Store.inBlock])]; exact scale)
    params limits (by rwa [ht'.len_eq, hw.len_eq,hv.len_eq,ht.len_eq])
    (by rwa [ht'.len_eq, hw.len_eq,hv.len_eq,ht.len_eq])
  exact (wt.in_frame rfl rfl (by simp [Mem.Live,ht'.length_eq,wl])).mono (by fp_sub)
    fun _ _ h => h

/-- Execute the initial norm, choose the nonzero arm, allocate all scratch, and read
the output after cleanup. The continuation uses the actual norm word written by the runner. -/
theorem exec_of_nonzero {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) (hC : IsCmp id I) {R : ResourceModel DenseOp ScalarIndex.Queries}
    (ht : dense.wellTyped R (fun _ => .cell) = true) {a b n : ℕ} {δ p : ℝ}
    (A Q : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) (τ : Tape ℝ)
    (nonzero : FrobeniusScaling.normWord M A ≠ 0)
    (body : ∀ t : Mem ℝ, t.store.length = 10 → HoldsMatrix (0,0) A t.store →
      t.store.get 1 0 = some δ → t.store.get 2 0 = some p →
      t.store.get 5 0 = some (FrobeniusScaling.normWord M A) →
      2 * (n * n) ≤ t.store.len 3 → n ≤ t.store.len 4 → 1 ≤ t.store.len 6 →
      2 * n * n ≤ t.store.len 7 → 3 ≤ t.store.len 8 → 2 ≤ t.store.len 9 → t.pos = 0 →
      Writes .total I τ nonzeroBody ⟨[n,a,b,0,0,0,0,0], [0,1,2,3,4,5,6,7,8,9]⟩
        (Fp.above 3) (fun v => automaticResult n v = some (Q,d)) t) :
    ∃ st, exec dense I R (fun _ => .cell) τ ![n,a,b] (memory A δ p) = some st ∧
      automaticResult n st.mem = some (Q,d) := by
  let m := memory A δ p
  let ρ := Program.environment (b := 5) (![n,a,b] : Fin 3 → ℕ)
  have hl : m.store.length = 5 := rfl
  have hw : Writes .total I τ dense.body ρ (Fp.above 3)
      (fun t => automaticResult n t = some (Q,d)) m := by
    allocs_preserving [1]
    case sizes => rfl
    case keep =>
      intro s s' pos hb h
      exact (result_of_below (by omega) hb).trans h
    intro s hs hlen hb
    have hs6 : s.length = 6 := by simpa [hl] using hs
    have hz := hlen 0 (by decide)
    change s.len (m.store.length + 0) = 1 at hz
    rw [hl] at hz
    have hA := (memory_holdsMatrix A δ p).of_below hb (by change 0 < 5; decide)
    have norm := FrobeniusScaling.frobNormStage_writes_word (τ := τ) (m := ⟨s,m.pos⟩)
      hS (a := (0,0)) (z := (5,0)) (by simp [Mem.Live,hs6]) hA (by simp [hz])
    refine (norm.in_frame rfl rfl (by simp [Mem.Live,hs6])).seq_le ?_ fun v fr ⟨pos, read⟩ => ?_
    · exact le_sup_of_le_left (fun i j h => by rcases h with ⟨rfl,_,_⟩; norm_num [Fp.above])
    have test : I.test (Has.inj CmpTst.isZero) [] [(5,0)] v = some false := by
      simpa [nonzero] using hC.test_isZero (d := []) (x := (5,0)) read
    apply writes_ite rfl rfl test
    simp only [Bool.false_eq_true, ↓reduceIte]
    have len6 : v.store.length = 6 := fr.length_eq.trans hs6
    allocs_preserving [1, 2 * n * n, 3, 2]
    case sizes => rfl
    case keep =>
      intro t t' pos hb h
      exact (result_of_below (by omega) hb).trans h
    intro store hsize cap kept
    have smallLen (k : ℕ) (hk : k < 4) :
        store.len (6 + k) = [1, 2 * n * n, 3, 2][k]'(by simpa using hk) := by
      simpa [len6] using cap k (by simpa using hk)
    have room (k : ℕ) (hk : k < 5) : store.len k = m.store.len k := by
      rw [(kept k (by omega)).1, fr.len_eq, (hb k (by omega)).1]
    have old (k : ℕ) (hk : k < 5) : store.get k 0 = m.store.get k 0 := by
      rw [(kept k (by omega)).2, fr.get_eq (fun h => by have := h.1; omega), (hb k (by omega)).2]
    have ok := body ⟨store,v.pos⟩ (by simpa [len6] using hsize)
      ((hA.of_eqOff fr (Fp.disj_inBlock_of_ne (by decide))).of_below kept (by simp [len6]))
      (old 1 (by decide)) (old 2 (by decide)) (kept.get_of (by omega : 5 < v.store.length) read)
      (by change 2 * (n * n) ≤ store.len 3; rw [room 3 (by decide)]; exact List.length_replicate.ge)
      (by change n ≤ store.len 4; rw [room 4 (by decide)]; exact List.length_replicate.ge)
      (smallLen 0 (by decide)).ge (smallLen 1 (by decide)).ge
      (smallLen 2 (by decide)).ge (smallLen 3 (by decide)).ge pos
    rw [hl, len6]
    exact ok.mono (le_sup_of_le_left le_sup_left) (fun _ _ h => h)
  obtain ⟨out, ran, _, got⟩ := wp_total_iff.mp hw
  have ret := exec_mem dense I R (fun _ => .cell) τ (![n,a,b] : Fin 3 → ℕ) m
  change eval I τ dense.body (Program.environment (![n,a,b] : Fin 3 → ℕ)) m = some out at ran
  rw [Ops.run, if_pos ⟨ht, hl⟩, ran] at ret
  obtain ⟨st, hst, state⟩ := Option.map_eq_some_iff.mp ret
  exact ⟨st, hst, state ▸ got⟩

end NLAlib.SpectralBisection.RelativeAutomatic
