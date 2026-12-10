/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.FrobeniusScaling
public import NLAlib.Ops.Blas.DotExecution

/-!
# The rounded Frobenius norm word on arbitrary buffers

The scalar norm squares the stored component words, sums the products in order and takes
the machine square root. Consequently its value depends only on the matrix words and the
scalar machine, including when the caller uses a different tape or scratch layout.

## Main results

* `NLAlib.FrobeniusScaling.frobNormStage_writes_word` identifies the value of the output word.
* `NLAlib.FrobeniusScaling.frobNormStage_writes_scale` identifies the resulting binary scale
  with the standalone scaling pass on the same matrix words.
-/

@[expose] public section

namespace NLAlib.FrobeniusScaling

open Ops

variable {Op Tst : Type} [Has ScalarOp Op]

/-- Rounded Frobenius norm of the stored matrix, in the scalar tree's summation order. -/
def normWord {n : ℕ} (M : Machine ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  M.sqrt (sumSeqF M (fun i => M.mul (vec (matrixWords A) i) (vec (matrixWords A) i)) (2 * (n * n)))

private theorem nrm2_body_eq :
    (RoundedScalarBlas.nrm2 (Op := Op) (Tst := Tst)).body =
    .frame [.var 0] [⟨0, .var 1⟩, ⟨1, .var 2⟩]
    (.alloc (.var 0)
      (.seq (prodLoop (.var 0) ⟨0, .var 1 + .var 3⟩ ⟨0, .var 1 + .var 3⟩ ⟨2, .var 3⟩)
        (.seq (.frame [.var 0] [⟨2, .const 0⟩, ⟨1, .var 2⟩] sumSeqRoutine.body)
          (.call (Has.inj ScalarOp.sqrt) [] [⟨1, .var 2⟩] [⟨1, .var 2⟩])))) := by rfl

private theorem nrm2_wp_word {M : Machine ℝ} {I : Interp Op Tst ℝ} (hI : IsScalar M I)
    {τ : Tape ℝ} {n : ℕ} {x z : ℕ × ℕ} {m : Mem ℝ} {xs : List ℝ}
    (hl : m.Live [x, z]) (hx : m.store.readBlock x.1 x.2 n = some xs)
    (hz : z.2 < m.store.len z.1) :
    Wp .total I τ RoundedScalarBlas.nrm2.body (Env.frame [n] [x, z]) (fun out =>
      out = m.upd z (M.sqrt (sumSeqF M (fun i => M.mul (vec xs i) (vec xs i)) n))) m := by
  obtain ⟨hlx, hlz⟩ : x.1 < m.store.length ∧ z.1 < m.store.length := by simpa using hl
  rw [nrm2_body_eq]
  have hg : ∀ k < n, (m.store.push n).get x.1 (x.2 + k) = some (vec xs k) :=
    fun k hk => by store_simp [Store.get_of_readBlock hx hk default]
  refine wp_frame (d := [n]) (a := [x, z]) rfl rfl hl (wp_alloc rfl (wp_seq
    (prodLoop_wp hI (a := vec xs) (b := vec xs) rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) hlx.ne hlx.ne (by simp) hg hg fun s' hfr hr => ?_)))
  have hlen : s'.length = m.store.length + 1 := by rw [hfr.length_eq, Store.length_push]
  have hlenz : s'.len z.1 = m.store.len z.1 := by rw [hfr.len_eq, Store.len_push_of_lt hlz]
  have hzL : z.1 ≠ m.store.length := hlz.ne
  have hLz : m.store.length ≠ z.1 := hlz.ne'
  call (sumSeqRoutine_meets_exact (Op := Op) (Tst := Tst) hI) [n] ((m.store.length, 0), z)
    as ν hfr₂ hp₂ (vs) hv
  obtain ⟨v, hvs, rfl⟩ := Store.readBlock_one_eq_some.mp hvs
  have hν : ν.store = s'.upd z.1 z.2 v := by
    have := Store.EqOff.eq_updBlock (by simpa [Fp.blocks] using hfr₂) hvs
    simpa [Store.updBlock_singleton] using this
  have hw : v = sumSeqF M (fun i => M.mul (vec xs i) (vec xs i)) n := by
    have h : v = sumSeqF M (vec ((List.range n).map fun k => M.mul (vec xs k) (vec xs k))) n := hv
    exact h.trans (sumSeqF_congr M (fun i hi => vec_map_range _ hi))
  obtain ⟨store, pos⟩ := ν
  simp only at hν hp₂
  subst hν hp₂
  refine wp_call_un (hI .sqrt) (x := z) (z := z) rfl rfl rfl
    trivial (a := v) ?_ rfl ?_ ?_
  · exact Store.get_upd_self (by omega) _
  · simpa [hlenz] using hz
  · simp only [Mem.upd, Store.upd_upd]
    rw [Store.pop_upd_of_lt (by omega), hfr.pop_eq, hw]

/-- The norm stage writes the exact rounded norm word of its input on any tape, updates
only the supplied output cell and consumes no samples. -/
theorem frobNormStage_writes_word {M : Machine ℝ} {I : Interp Op Tst ℝ} (hI : IsScalar M I)
    {τ : Tape ℝ} {n : ℕ} {a z : ℕ × ℕ} {m : Mem ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hl : m.Live [a, z]) (hA : HoldsMatrix a A m.store) (hz : z.2 < m.store.len z.1) :
    Writes .total I τ Schur.frobNormStage (Env.frame [n] [a, z]) (Store.inBlock z.1 z.2 1)
      (fun out => out.pos = m.pos ∧ out.store.get z.1 z.2 = some (normWord M A)) m := by
  have hw : Writes .total I τ RoundedScalarBlas.nrm2.body (Env.frame [2 * (n * n)] [a, z])
      (Store.inBlock z.1 z.2 1)
      (fun out => out.pos = m.pos ∧ out.store.get z.1 z.2 = some (normWord M A)) m := by
    refine (nrm2_wp_word (τ := τ) hI hl hA hz).mono ?_
    rintro out rfl
    exact ⟨(Store.EqOff.refl _ _).upd (by simp [Store.inBlock]) _, rfl, Store.get_upd_self hz _⟩
  exact (hw.in_frame rfl rfl hl).in_frame rfl rfl hl

/-- The standalone norm program returns the binary scale of its sequential norm word. -/
theorem scale_eq_normWord {M : Machine ℝ} {J : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ}
    (hJ : IsScalar M J) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    scale J A = some (normScale (normWord M A)) := by
  have hA : HoldsMatrix (0, 0) A (normMemory A).store := by
    apply Store.readBlock_eq_some_iff.mpr
    refine ⟨length_matrixWords A, fun j _ => ?_⟩
    simp only [normMemory, Store.get, List.getElem?_cons_zero, Option.bind_some,
      Nat.zero_add, List.getElem?_map]
    cases (matrixWords A)[j]? <;> rfl
  have h := frobNormStage_writes_word (τ := fun _ _ => 0) hJ
    (show (normMemory A).Live [(0, 0), (1, 0)] by simp [normMemory, Mem.Live]) hA Nat.zero_lt_one
  obtain ⟨out, run, _, _, read⟩ := wp_total_iff.mp h
  unfold scale
  rw [run]
  change (out.store.get 1 0).bind _ = _
  rw [read]
  rfl

/-- A caller with arbitrary buffers and tape obtains the scale of the standalone norm pass
on the same stored matrix under the same scalar machine. -/
theorem frobNormStage_writes_scale {M : Machine ℝ} {I : Interp Op Tst ℝ}
    {J : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ} (hI : IsScalar M I) (hJ : IsScalar M J)
    {τ : Tape ℝ} {n : ℕ} {a z : ℕ × ℕ} {m : Mem ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hl : m.Live [a, z]) (hA : HoldsMatrix a A m.store) (hz : z.2 < m.store.len z.1) :
    Writes .total I τ Schur.frobNormStage (Env.frame [n] [a, z]) (Store.inBlock z.1 z.2 1)
      (fun out => out.pos = m.pos ∧ ∃ v, out.store.get z.1 z.2 = some v ∧
        scale J A = some (normScale v)) m :=
  (frobNormStage_writes_word hI hl hA hz).mono le_rfl fun _ _ ⟨hp, hv⟩ =>
    ⟨hp, _, hv, scale_eq_normWord hJ A⟩

end NLAlib.FrobeniusScaling
