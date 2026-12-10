/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryPublicExecution

/-!
# Zero-input return of the counted binary bisection programs

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.zeroResult`
  gives the identity basis and zero eigenvalues without
  consuming a random draw or reading the requested precision parameters.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

private noncomputable def zeroReferenceFns {K : Type} (F : WordFormat K) : AutomaticOp → BlockFn K
  | .inl (.scalar s) => F.machine.fn s
  | _ => .const F.zero

private theorem literal_agrees {K O : Type} (F : WordFormat K)
    (I : Interp O ScalarIndex.Queries K) (embed : SampledBinary.Operation → O)
    (lower : Table AutomaticOp O ScalarIndex.Queries)
    (hword : I.link (fun o => .inr (embed o)) = SampledBinary.interp F)
    (q : ℚ) (code : lower (Has.inj (ScalarOp.lit q)) = .inr (embed (base (.lit q))))
    (finite : F.round q = some (F.nearest q)) :
    (I.link lower).callS (Has.inj (ScalarOp.lit q)) =
      (Interp.ofFns (Tst := ScalarIndex.Queries) (zeroReferenceFns F)).callS
        (Has.inj (ScalarOp.lit q)) := by
  funext d ins outs τ m
  rw [Interp.link_callS_inr I code]
  rw [← Interp.link_callS_inr I (T := fun o => .inr (embed o)) (o := base (.lit q)) rfl, hword]
  change (Interp.ofFns (Tst := ScalarIndex.Queries) (SampledBinary.functions F)).callS
    (base (.lit q)) _ _ _ _ _ = _
  rw [Interp.ofFns_callS, Interp.ofFns_callS]
  have fn : SampledBinary.functions F (base (.lit q)) =
      zeroReferenceFns F (Has.inj (ScalarOp.lit q)) := by
    change (WordFn.literal (F.round q)).toBlockFn = BlockFn.const (F.nearest q)
    rw [finite]; rfl
  rw [fn]

private theorem zeroPayload {K O : Type} (F : WordFormat K) (I : Interp O ScalarIndex.Queries K)
    (lower : Table AutomaticOp O ScalarIndex.Queries) {τ : Tape K} {n : ℕ} {m : Mem K}
    (zero : (I.link lower).callS (Has.inj (ScalarOp.lit 0)) =
      (Interp.ofFns (Tst := ScalarIndex.Queries) (zeroReferenceFns F)).callS
        (Has.inj (ScalarOp.lit 0)))
    (one : (I.link lower).callS (Has.inj (ScalarOp.lit 1)) =
      (Interp.ofFns (Tst := ScalarIndex.Queries) (zeroReferenceFns F)).callS
        (Has.inj (ScalarOp.lit 1)))
    (hq : 2 * (n * n) ≤ m.store.len 3) (he : n ≤ m.store.len 4) :
    ∃ mid out,
      eval I τ ((PairMatrix.identity (Op := AutomaticOp)).link lower)
        (Env.frame [n] [(3, 0)]) m = some mid ∧
      eval I τ ((fillMap (Has.inj (ScalarOp.lit 0) : AutomaticOp)).link lower)
        (Env.frame [n] [(4, 0)]) mid = some out ∧
      out.store.length = m.store.length ∧ out.pos = m.pos ∧
      out.store.HoldsVec 3 0 (2 * (n * n))
        (fun k => if ∃ j < n, k = 2 * (j * n + j) then F.nearest 1 else F.nearest 0) ∧
      out.store.readBlock 4 0 n = some (List.replicate n (F.nearest 0)) := by
  let J := Interp.ofFns (Tst := ScalarIndex.Queries) (zeroReferenceFns F)
  have hs : IsScalar F.machine J := fun o => Interp.ofFns_isFn (Tst := ScalarIndex.Queries)
    (zeroReferenceFns F) .total (Has.inj o) AnyOperands
  obtain ⟨mid, basis, fr, qwords, qpos⟩ := PairMatrix.identity_writes (τ := τ) hs
    (n := n) (off := 0) (by simpa using hq)
  obtain ⟨out, eig, frame, ewords, epos⟩ := fillMap_writes_readBlock (τ := τ) (m := mid)
    (n := n) (y := (4, 0)) (hs (.lit 0)) (by simpa [fr.len_eq] using he)
  refine ⟨mid, out, ?_, ?_, frame.length_eq.trans fr.length_eq, epos.trans qpos, ?_,
    by simpa [WordFormat.machine] using ewords⟩
  · rw [run_link]
    change eval J τ PairMatrix.identity _ _ = some mid at basis
    simpa only [PairMatrix.identity, eval, zero, one, J] using basis
  · rw [run_link]
    simpa only [fillMap, eval, zero, J] using eig
  · intro i hi
    rw [frame.get_eq (by simp [Store.inBlock])]
    simpa [WordFormat.machine] using qwords i hi

/-- At zero component maximum the counted driver returns the identity and zero eigenvalues
without advancing the tape. The zero branch needs the literals zero and one; it does not
evaluate the norm, the parameter schedule or either matrix kernel. -/
theorem zeroResult {K O : Type} [Inhabited K] (F : WordFormat K)
    (I : Interp O ScalarIndex.Queries K) (embed : SampledBinary.Operation → O)
    (lower : Table AutomaticOp O ScalarIndex.Queries) (R : ResourceModel O ScalarIndex.Queries)
    (ht : (rangeSafeDriver embed lower).wellTyped R (fun _ => .cell) = true)
    (hword : I.link (fun o => .inr (embed o)) = SampledBinary.interp F)
    (code0 : lower (Has.inj (ScalarOp.lit 0)) = .inr (embed (base (.lit 0))))
    (code1 : lower (Has.inj (ScalarOp.lit 1)) = .inr (embed (base (.lit 1))))
    (one : F.round 1 = some (F.nearest 1)) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (K × K)) (δ p : K)
    (zero : ‖fun i : Fin (2 * (n * n)) => F.decode (vec ((EntryCodec.pair K).packFinMatrix A)
      i.val)‖ = 0) (τ : Tape K) (a b : ℕ) :
    ∃ st, exec (rangeSafeDriver embed lower) I R (fun _ => .cell) τ ![n, a, b] (memory A δ p) =
        some st ∧ st.mem.store.HoldsVec 3 0 (2 * (n * n))
          (fun k => if ∃ j < n, k = 2 * (j * n + j) then F.nearest 1 else F.nearest 0) ∧
        st.mem.store.readBlock 4 0 n = some (List.replicate n (F.nearest 0)) ∧ st.mem.pos = 0 := by
  let m := memory A δ p
  let ms : Mem K := ⟨m.store.push 1, m.pos⟩
  obtain ⟨sc, hsc, fr, hpos, peak, readPeak, hp⟩ := scan_input F I embed hword A δ p τ
  have scLen : sc.store.length = 6 := fr.length_eq
  have qc : 2 * (n * n) ≤ sc.store.len 3 := by rw [fr.len_eq]; exact List.length_replicate.ge
  have ec : n ≤ sc.store.len 4 := by rw [fr.len_eq]; exact List.length_replicate.ge
  have l0 : F.round 0 = some (F.nearest 0) := by
    apply dif_pos
    exact ⟨F.zero, by simp⟩
  obtain ⟨mid, out, basis, eig, lenOut, posOut, qwords, ewords⟩ :=
    zeroPayload F I lower (τ := τ) (literal_agrees F I embed lower hword 0 code0
      (by simpa only [Rat.cast_zero] using l0))
      (literal_agrees F I embed lower hword 1 code1 (by simpa only [Rat.cast_one] using one)) qc ec
  have cmp : IsCmp F.decode (SampledBinary.interp F) := by
    intro c d ops mem xs h
    change (mem.readBlocks ops c.lens).map _ = _
    rw [h]; rfl
  rw [← hword] at cmp
  have cmpI : IsCmp F.decode I := cmp
  have cond : I.test (Has.inj CmpTst.isZero) [] [(5, 0)] sc = some true := by
    simpa [hp.trans zero] using cmpI.test_isZero (d := []) (m := sc) (x := (5, 0)) readPeak
  have live : ms.Live [(0, 0), (5, 0)] := by simp [Mem.Live, ms, m, memory, Store.push]
  have lm : mid.store.length = 6 :=
    (Store.length_eq_of_shape (shape_store_of_run basis)).trans scLen
  have returns : (exec (rangeSafeDriver embed lower) I R (fun _ => .cell) τ ![n, a, b] m).map
      St.mem = some (⟨out.store.pop, out.pos⟩ : Mem K) := by
    rw [exec_mem, Ops.run, if_pos ⟨ht, rfl⟩]
    change ((eval I τ _ _ ms).map _) = _
    change ((if ms.Live [(0, 0), (5, 0)] then
      eval I τ (maxMagnitude.link (fun o => .inr (embed o)))
        (Env.frame [2 * (n * n)] [(0, 0), (5, 0)]) ms else none).bind _).map _ = _
    rw [if_pos live]
    change eval _ _ _ _ ms = some sc at hsc
    rw [hsc]
    change ((I.test (Has.inj CmpTst.isZero) [] [(5, 0)] sc).bind _).map _ = _
    rw [cond]
    have lq : sc.Live [(3, 0)] := by simp [Mem.Live, scLen]
    have le : mid.Live [(4, 0)] := by simp [Mem.Live, lm]
    change ((if sc.Live [(3, 0)] then eval I τ _ (Env.frame [n] [(3, 0)]) sc
      else none).bind _).map _ = _
    rw [if_pos lq, basis]
    change (if mid.Live [(4, 0)] then eval I τ _ (Env.frame [n] [(4, 0)]) mid else none).map _ = _
    rw [if_pos le, eig]; rfl
  obtain ⟨st, ret, state⟩ := Option.map_eq_some_iff.mp returns
  have below := Store.below_pop (L := 5) (lenOut.trans scLen)
  refine ⟨st, ret, ?_, ?_, ?_⟩
  · intro i hi
    rw [state]; exact ((below 3 (by norm_num)).2 _).trans (qwords i hi)
  · rw [state]; exact (below.readBlock (by norm_num : 4 < 5) _ _).trans ewords
  · rw [state]; exact posOut.trans hpos

end NLAlib.SpectralBisection.BinaryPrograms
