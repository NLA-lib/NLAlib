/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Rounds
public import NLAlib.Ops.Logic.IndependentLoop

/-!
# Initial partition and grid of the stored subdivision

The two uniform words following the perturbation set the initial cell center.
The program fills the radii, the single root range, and the completion word before
starting the level loop.

## Main results

* `NLAlib.SpectralSubdivision.subdivideWith_writes_of_levels` reduces the native
  subdivision call to its perturbation and its active levels.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- The two-axis loop writes the scaled centers and initial radius words. -/
theorem init_axes {K : Type} {M : Machine K} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    (hS : IsScalar M I) {m : Mem K} {τ : Tape K} {ρ : Env} {param center rad : Operand}
    (hargs : ∀ i, Operand.evalList (ρ.pushIdx i) [center, param] = some [(6, i), (1, 1)])
    (hc : ∀ i, Operand.evalList (ρ.pushIdx i) [center] = some [(6, i)])
    (hr : ∀ i, rad.eval (ρ.pushIdx i) = some (7, i)) (word : ℕ → K) (scale : K)
    (hw : ∀ i < 2, m.store.get 6 i = some (word i)) (hs : m.store.get 1 1 = some scale)
    (hroom : 2 ≤ m.store.len 7) :
    Writes .total I τ (.loop (.const 2) (.seq
      (.call (Has.inj ScalarOp.mul) [] [center, param] [center])
      (.call (Has.inj (ScalarOp.lit 4)) [] [] [rad]))) ρ (Store.inBuf 6 ⊔ Store.inBuf 7)
      (fun y => y.pos = m.pos ∧ ∀ i < 2, y.store.get 6 i = some (M.mul (word i) scale) ∧
        y.store.get 7 i = some (M.lit 4)) m := by
  let region := fun i => Store.inBlock 6 i 1 ⊔ Store.inBlock 7 i 1
  let result := fun i (st : Store K) => st.get 6 i = some (M.mul (word i) scale) ∧
    st.get 7 i = some (M.lit 4)
  refine writes_loop_disjoint_prefix region result rfl (fun i _ => ?_) ?_ ?_ ?_
  · exact sup_le_sup (fun _ _ h => h.1) (fun _ _ h => h.1)
  · rintro i _ j _ hij b t (ha|ha) (hb|hb) <;>
      obtain ⟨ha,ha₁,ha₂⟩ := ha <;> obtain ⟨hb,hb₁,hb₂⟩ := hb <;> omega
  · exact fun i _ => (Store.readsOnly_get 6 i _).and (Store.readsOnly_get 7 i _)
  intro i hi x fr
  have val := (fr.get_eq (b := 6) (i := i) (by
    rintro ⟨j,hj,h|h⟩
    · have := h.2.2; omega
    · exact (by decide : (6:ℕ) ≠ 7) h.1)).trans (hw i hi)
  have sc := (fr.get_eq (b := 1) (i := 1) (by
    rintro ⟨j,_,h|h⟩
    · exact (by decide : (1:ℕ) ≠ 6) h.1
    · exact (by decide : (1:ℕ) ≠ 7) h.1)).trans hs
  refine (writes_call_bin (hS .mul) (hargs i) (hc i) trivial val sc rfl
    (fun _ => ⟨by simp [Mem.Live,Store.lt_length_of_get val,Store.lt_length_of_get sc],
      Store.lt_len_of_get val⟩)).seq_le le_sup_left ?_
  intro y fy ⟨py,prod⟩
  refine (writes_call_const (hS (.lit 4)) (hr i) trivial (by room)).mono le_sup_right ?_
  intro out fo ⟨po,lit⟩
  exact ⟨po.trans py,(fo.get_eq (by exact fun h => (by decide : (6:ℕ) ≠ 7) h.1)).trans prod,lit⟩

/-- Starting size, occupancy and completion words passed to the continuation. -/
theorem init_partition {K : Type} {M : Machine K}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I) (hL : IsIndexLit M I)
    {τ : Tape K} {m : Mem K} {ρ : Env} {n : ℕ} (hn : 0 < n) {dim : IExp} {slot root done : Operand}
    (hd : dim.eval ρ.idx = some n) (hslot : ∀ i, slot.eval (ρ.pushIdx i) = some (5, i))
    (hr : root.eval ρ = some (5, 0)) (hf : done.eval ρ = some (8, 0))
    (cap : n ≤ m.store.len 5) (cf : 0 < m.store.len 8) :
    let first := Stmt.loop dim (.call (Has.inj IndexOp.lit) [.const 0] [] [slot])
    let second := Stmt.call (Has.inj IndexOp.lit) [dim] [] [root]
    let last := Stmt.call (Has.inj (ScalarOp.lit 0)) [] [] [done]
    ∀ (tail : Stmt DenseOp (CmpTst ⊕ IdxTst)) (F : Fp) (post : Mem K → Prop),
      Store.inBuf 5 ≤ F → Store.inBuf 8 ≤ F →
      (∀ x, m.store.EqOff (Store.inBuf 5 ⊔ Store.inBuf 8) x.store → x.pos = m.pos →
        (∀ i < n, x.store.get 5 i = some (if i = 0 then M.lit (n:ℚ) else M.lit 0)) →
        x.store.get 8 0 = some (M.lit 0) → Writes .total I τ tail ρ F post x) →
      Writes .total I τ (.seq first (.seq second (.seq last tail))) ρ F post m := by
  intro first second last tail F post h5 h8 next
  have fill := writes_fill (I := I) (τ := τ) (m := m) (md := .total) (b := 5) (o := 0) hd
    (fun _ => M.lit 0) (fun _ => m.pos) rfl
    (body := .call (Has.inj IndexOp.lit) [.const 0] [] [slot])
    (fun i hi x fr _ px => (writes_indexLit hL rfl (hslot i) (by room)).mono (by simp)
      (fun y _ h => ⟨by simpa using h.2, h.1.trans px⟩))
  refine fill.seq_le (fun b i h => h5 b i h.1) ?_
  intro y fy ⟨zeros,py⟩
  refine (writes_indexLit hL hd hr (by room)).seq_le (fun b i h => h5 b i h.1) ?_
  intro z fz ⟨pz,sz⟩
  refine (writes_call_const (hS (.lit 0)) hf trivial (by room)).seq_le (fun b i h => h8 b i h.1) ?_
  intro out fo ⟨po,flag⟩
  refine next out (((fy.mono (fun _ _ h => Or.inl h.1)).trans
    (fz.mono (fun _ _ h => Or.inl h.1))).trans (fo.mono (fun _ _ h => Or.inr h.1)))
    (po.trans (pz.trans py)) (fun i hi => ?_) flag
  rw [fo.get_eq (by rintro ⟨h,_⟩; contradiction)]
  by_cases eq : i = 0
  · simpa only [eq,if_true] using sz
  · rw [if_neg eq,fz.get_eq (by rintro ⟨_,_,h⟩; omega)]
    simpa only [Nat.zero_add] using zeros i hi

/-- On the same tape, the actual native initialization passes the perturbed matrix,
the two scaled random coordinates, radius four and the single full-size partition
to the first level. A proof of the active level step and terminal size then suffices
for the program postcondition, including early completion. -/
theorem subdivideWith_writes_of_levels {K : Type} [Inhabited K] {M : Machine K} (dec : K → ℝ)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {m : Mem K}
    (hS : IsScalar M I) (hC : IsCmp dec I) (hL : IsIndexLit M I) (hSample : IsSample I)
    {n L c pos : ℕ} (hn : 0 < n) (hlen : m.store.length = 5)
    (scale : K) (hscale : m.store.get 1 1 = some scale)
    (root : Store K → Prop) (hread : Store.ReadsOnly (fun b _ => b < 5) root)
    (level : Stmt DenseOp (CmpTst ⊕ IdxTst)) (active : ℕ → Mem K → Prop) (post : Mem K → Prop)
    (hpost : ∀ {s t : Store K} {p}, Store.Below 5 s t → post ⟨s, p⟩ → post ⟨t, p⟩)
    (hroot : ∀ x : Mem K, x.pos = m.pos → Store.Below 5 m.store x.store → x.store.length = 9 →
      Writes .total I τ (SmallEig.ginibrePerturb Stream.gauss)
        (Env.frame [n,2] [(3,0),(1,0),(3,0)]) (Store.inBlock 3 0 (2*(n*n)))
        (fun y => y.pos = pos ∧ root y.store) x)
    (hinit : ∀ x : Mem K, x.pos = pos + 2 → root x.store → x.store.length = 9 →
      x.store.len 5 = n → x.store.len 6 = 2*n → x.store.len 7 = 2 → x.store.len 8 = 1 →
      (∀ j < n, x.store.get 5 j = some (if j = 0 then M.lit (n:ℚ) else M.lit 0)) →
      (∀ j < 2, x.store.get 6 j = some (M.mul (τ (pos+j) Stream.unif) scale) ∧
        x.store.get 7 j = some (M.lit 4)) → x.store.get 8 0 = some (M.lit 0) → active 0 x)
    (hflags : ∀ j < L, ∀ x, active j x →
      (∃ f, x.store.get 4 0 = some f ∧ dec f = 0) ∧ ∃ f, x.store.get 8 0 = some f ∧ dec f = 0)
    (hterm : ∀ x, ¬active L x) :
    let F := fun b (_ : ℕ) => 2 ≤ b ∧ b ≤ 8
    let finished := fun x : Mem K => post x ∧ (∃ f, x.store.get 8 0 = some f ∧ dec f ≠ 0) ∧
      ∃ f, x.store.get 4 0 = some f ∧ dec f = 0
    (∀ j < L, ∀ x, active j x → 8 < x.store.length →
      Writes .total I τ level (Env.frame [n, j-2*(j/2),c]
        [(3,0),(2,0),(5,0),(6,0),(7,0),(4,0),(8,0)]) F (fun y => active (j+1) y ∨ finished y) x) →
    Writes .total I τ (subdivideWith level) (Env.frame [n,L,c] [(1,0),(3,0),(2,0),(4,0)])
      (fun b _ => 2 ≤ b ∧ b ≤ 4) post m := by
  intro F finished step
  refine writes_allocs_preserving_post (lens := [.var 0,.const 2 * .var 0,.const 2,.const 1])
    (ns := [n,2*n,2,1]) rfl (by rw [hlen]; exact hpost) ?_
  intro st hlen' caps orig
  rw [hlen] at hlen' caps orig ⊢
  change st.length = 9 at hlen'
  have c5 := caps 0 (by simp)
  have c6 := caps 1 (by simp)
  have c7 := caps 2 (by simp)
  have c8 := caps 3 (by simp)
  change st.len 5 = n at c5
  change st.len 6 = 2*n at c6
  change st.len 7 = 2 at c7
  change st.len 8 = 1 at c8
  have hs := ((orig 1 (by decide)).2 1).trans hscale
  have rt := hroot ⟨st,m.pos⟩ rfl orig hlen'
  let G : Fp := (fun b _ => 2 ≤ b ∧ b ≤ 4) ⊔ Fp.above 5
  have hFG : F ≤ G := by
    intro b i h
    by_cases hb : 5 ≤ b
    · exact Or.inr hb
    · exact Or.inl ⟨h.1,by omega⟩
  refine (rt.in_frame rfl rfl (by room)).seq_le (by
    exact fun b i h => Or.inl (by have := h.1; omega)) ?_
  intro y fy ⟨py,hy⟩
  let g : ℕ × ℕ := (6,0)
  have hlG : y.Live [g] := by room [g]
  have hcG : y.Room [g] [2] := by
    simp only [Mem.Room,g,Nat.zero_add,and_true]
    rw [fy.len_eq]; change 2 ≤ st.len 6; omega
  call (sampleRoutine_meets hSample Stream.unif) [2] (g) as v fv pv (samples) stored
  obtain rfl := stored
  have samp (i : ℕ) (hi : i < 2) : v.store.get 6 i = some (τ (pos+i) Stream.unif) := by
    have hv := Store.get_of_readBlock hsamples hi default
    simpa [g,Tape.window_shift,Tape.window,List.getD_eq_getElem?_getD,hi,py] using hv
  have scale' : v.store.get 1 1 = some scale := by kept [g]
  refine (init_axes hS (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => τ (pos+i) Stream.unif) scale samp scale' (by room)).seq_le (by
      rintro b i (h|h) <;> exact Or.inr (by change 5 ≤ b; change b = _ at h; omega)) ?_
  intro w fw ⟨pw,axes⟩
  refine init_partition hS hL hn rfl (fun _ => rfl) rfl rfl (by room) (by room)
    _ _ _ (fun b i h => Or.inr (by change 5 ≤ b; change b = 5 at h; omega))
    (fun b i h => Or.inr (by change 5 ≤ b; change b = 8 at h; omega)) ?_
  intro x fx px sizes done
  have hx9 : x.store.length = 9 := by room
  have hroot' : root x.store := by
    apply fx.keep hread (by rintro b i (h|h) h' <;> change b = _ at h <;> omega)
    apply fw.keep hread (by rintro b i (h|h) h' <;> change b = _ at h <;> omega)
    apply fv.keep hread _ hy
    rintro b i h hb
    rcases h with h | h
    · have := h.1
      change b = 6 at this
      omega
    · exact h
  have a₀ := hinit x (by omega) hroot' hx9 (by room) (by room) (by room) (by room) sizes
    (fun i hi => ⟨(fx.get_eq (by rintro (h|h) <;> exact (by decide : (6:ℕ) ≠ _) h)).trans
      (axes i hi).1,(fx.get_eq (by rintro (h|h) <;> exact (by decide : (7:ℕ) ≠ _) h)).trans
      (axes i hi).2⟩) done
  let active' := fun j (y : Mem K) => active j y ∧ 8 < y.store.length
  refine (subdivision_rounds_writes hC (L := L) rfl (fun _ => rfl) (fun _ => rfl) rfl
    F _ _ active' post ⟨a₀,by omega⟩ (fun j hj y h => (hflags j hj y h.1).1)
    (fun j hj y h => (hflags j hj y h.1).2) (fun y h => hterm y h.1) ?_).mono hFG
    (fun _ _ h => h)
  intro j hj y ⟨ay,ly⟩
  refine ((step j hj y ay ly).in_frame rfl rfl (by room)).mono le_rfl ?_
  intro z fz hz
  exact hz.imp_left (fun h => ⟨h, by room⟩)

end NLAlib.SpectralSubdivision
