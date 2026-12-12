/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticRequest

/-!
# Execution of the request-only evaluator in the automatic driver

The initial dimension conversion, numerical rows and final parameter blocks refer to the actual
Ops store. The scoped workspace is released on return.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.Request.schedule_writes`
  specifies the five fields produced by the schedule.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic.Request
open Ops

private theorem addr_injective : Function.Injective Reg.addr := by
  intro r s h
  cases r <;> cases s <;> first
    | rfl
    | exact congrArg Reg.tmp (Fin.ext (congrArg Prod.snd h))
    | simp [Reg.addr] at h

private theorem Reads.written {w : Words} {m t : Mem ℝ} {dest : Reg} {v : ℝ}
    (h : Reads w m) (fr : m.store.EqOff (Store.inBlock dest.addr.1 dest.addr.2 1) t.store)
    (write : t.store.get dest.addr.1 dest.addr.2 = some v) :
    Reads (Function.update w dest (some v)) t := by
  intro r y hr
  by_cases same : r = dest
  · subst r
    have he : v = y := by simpa using hr
    exact he ▸ write
  · rw [Function.update_of_ne same] at hr
    refine (fr.get_eq ?_).trans (h r y hr)
    rintro ⟨hb, ho, hi⟩
    exact same (addr_injective (Prod.ext hb (by omega)))

private theorem code_writes {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) (hC : IsCmp id I) (hI : IsIndexLit M I)
    {n fuel : ℕ} {τ : Tape ℝ} (xs : List Row) {m : Mem ℝ} {w out : Words}
    (read : Reads w m) (h : evalRows M fuel xs w = some out) {fp : Fp}
    (rooms : ∀ r ∈ xs, r.dest.addr.2 < m.store.len r.dest.addr.1)
    (le : ∀ r ∈ xs, Store.inBlock r.dest.addr.1 r.dest.addr.2 1 ≤ fp) :
    Writes .total I τ (code xs) ((frame n fuel).pushBuf 10) fp
      (fun t => Reads out t ∧ t.pos = m.pos) m := by
  induction xs generalizing w m with
  | nil =>
    obtain rfl := Option.some.inj h
    apply Writes.mono _ bot_le (fun _ _ p => p)
    exact Writes.skip ⟨read, rfl⟩
  | cons x rest ih =>
    obtain ⟨v, value, next⟩ := Option.bind_eq_some_iff.mp h
    have wr := row_writes (τ := τ) (n := n) hS hC hI read x value (rooms x (by simp))
    cases rest with
    | nil =>
      obtain rfl := Option.some.inj next
      exact wr.mono (le x (by simp)) fun t fr ⟨p, hx⟩ => ⟨read.written fr hx, p⟩
    | cons y ys =>
      refine wr.seq_le (le x (by simp)) fun t fr ⟨p, hx⟩ => ?_
      have target := ih (m := t) (read.written fr hx) next
        (fun r hr => by rw [fr.len_eq]; exact rooms r (List.mem_cons_of_mem _ hr))
        (fun r hr => le r (List.mem_cons_of_mem _ hr))
      exact target.mono le_rfl fun _ _ ⟨rd, pt⟩ => ⟨rd, pt.trans p⟩

/-- The three inner parameters and the two loop budgets. -/
abbrev outputRegion := Store.inBlock 8 0 3 ⊔ Store.inBlock 9 0 2

private def writable : Reg → Bool
  | .delta | .prob => false
  | _ => true

private theorem destinations : ∀ r ∈ rows, writable r.dest = true :=
  List.all_eq_true.mp (by decide : rows.all (fun r => writable r.dest) = true)

/-- The schedule produces its five numerical fields and releases all 65 temporary cells.
The only request-specific condition is success of the independent numerical evaluator. -/
theorem schedule_writes {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) (hC : IsCmp id I) (hI : DimensionLiterals M I)
    {n a b : ℕ} {δ p rad ε β depth steps : ℝ} {w : Words}
    (computed : compute M n a b δ p = some w)
    (hr : w .radius = some rad) (he : w .eps = some ε) (hb : w .beta = some β)
    (hd : w .depth = some depth) (hc : w .steps = some steps)
    {m : Mem ℝ} {τ : Tape ℝ} (len : m.store.length = 10)
    (hδ : m.store.get 1 0 = some δ) (hp : m.store.get 2 0 = some p)
    (hpar : 3 ≤ m.store.len 8) (hlim : 2 ≤ m.store.len 9) :
    Writes .total I τ schedule (frame n (32 * (n + a + b + 16))) outputRegion
      (fun v => v.store.readBlock 8 0 3 = some [rad, ε, β] ∧
        v.store.readBlock 9 0 2 = some [depth, steps] ∧ v.pos = m.pos) m := by
  rw [schedule_eq_code]
  apply writes_allocs_preserving_post (lens := [.const 65]) (ns := [65]) rfl
  · intro s s' pos kept post
    exact ⟨kept.readBlock_of (by omega : 8 < m.store.length) post.1,
      kept.readBlock_of (by omega : 9 < m.store.length) post.2.1, post.2.2⟩
  · intro s hs hlen below
    have h65 : s.len 10 = 65 := by simpa [len] using hlen 0 (by decide)
    have h8 := (below 8 (by omega)).1
    have h9 := (below 9 (by omega)).1
    rw [len]
    refine (writes_dimensionCast (m := ⟨s,m.pos⟩) (z := (10,0)) hI.scalar
      (n := n) rfl rfl (by simp [h65])).seq_le ?_ fun t fr ⟨pt, ht⟩ => ?_
    · rintro i j ⟨rfl,_,_⟩
      exact Or.inr (Nat.le_refl 10)
    have initialRead : Reads (initial M n δ p) t := by
      intro r y hr
      cases r with
      | delta =>
        obtain rfl := Option.some.inj hr
        exact (fr.get_eq (by simp [Reg.addr,Store.inBlock])).trans
          (below.get_of (by change 1 < m.store.length; omega) hδ)
      | prob =>
        obtain rfl := Option.some.inj hr
        exact (fr.get_eq (by simp [Reg.addr,Store.inBlock])).trans
          (below.get_of (by change 2 < m.store.length; omega) hp)
      | tmp i =>
        by_cases h : i.val = 0
        · have val : M.lit (n : ℚ) = y := by simpa [initial, h] using hr
          simpa [Reg.addr,h,val] using ht
        · simp [initial,h] at hr
      | _ => cases hr
    have rooms (r : Row) (hr : r ∈ rows) : r.dest.addr.2 < t.store.len r.dest.addr.1 := by
      rw [fr.len_eq]
      have written := destinations r hr
      cases h : r.dest <;> simp [h,writable] at written <;> simp [Reg.addr, h8,h9,h65] <;> omega
    have region (r : Row) (hr : r ∈ rows) :
        Store.inBlock r.dest.addr.1 r.dest.addr.2 1 ≤ outputRegion ⊔ Fp.above 10 := by
      have allowed := destinations r hr
      cases h : r.dest <;> simp [h,writable] at allowed
      all_goals
        intro i j hit
        simp [Reg.addr,Store.inBlock] at hit
        simp [Store.inBlock,outputRegion,Fp.above]
        omega
    have exec := code_writes (n := n) (τ := τ) hS hC hI.index rows initialRead computed rooms region
    refine exec.mono le_rfl ?_
    intro v _ ⟨read, pos⟩
    have h0 := read .radius rad hr
    have h1 := read .eps ε he
    have h2 := read .beta β hb
    have h3 := read .depth depth hd
    have h4 := read .steps steps hc
    simp only [Reg.addr] at h0 h1 h2 h3 h4
    exact ⟨by simp [Store.readBlock,h0,h1,h2], by simp [Store.readBlock,h3,h4], pos.trans pt⟩

end NLAlib.SpectralBisection.RelativeAutomatic.Request
