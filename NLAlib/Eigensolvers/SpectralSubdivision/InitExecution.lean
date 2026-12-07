/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Initialization
public import NLAlib.Eigensolvers.SpectralSubdivision.NativeRounds

/-!
# Execution of the exact initialization prefix

The only random operations in this prefix are the injected Gaussian perturbation and the
subsequent two uniform draws. Its footprint preserves the initial identity and status.

## Main results

* `NLAlib.SpectralSubdivision.subdivisionInit_writes` identifies all data supplied to
  the first guarded level, starting at a fixed allocated memory.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision
open Ops

/-- Shape and data at the first native level, conditional only on a total perturbation
step and its root postcondition. The two offset words come from the next tape positions. -/
theorem subdivisionInit_writes {K : Type} [Inhabited K] {M : Machine K}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K}
    (hS : IsScalar M I) (hL : IsIndexLit M I) (sample : IsSample I)
    (m : Mem K) {n L c pos : ℕ} (hn : 0 < n) (hl : 8 < m.store.length)
    (c5 : n ≤ m.store.len 5) (c6 : 2 * n ≤ m.store.len 6) (c7 : 2 ≤ m.store.len 7)
    (c8 : 0 < m.store.len 8) {scale : K} (hs : m.store.get 1 1 = some scale)
    (root : Store K → Prop) (reads : Store.ReadsOnly (Store.inBuf 3) root)
    (rt : Writes .total I τ (SmallEig.ginibrePerturb Stream.gauss)
      (Env.frame [n, 2] [(3, 0), (1, 0), (3, 0)]) (Store.inBlock 3 0 (2 * (n * n)))
      (fun y => y.pos = pos ∧ root y.store) m) :
    Writes .total I τ subdivisionInit (subdivisionEnv n L c)
      (fun b _ => b = 3 ∨ 5 ≤ b ∧ b ≤ 8)
      (fun x => x.pos = pos + 2 ∧ root x.store ∧
        (∀ i < n, x.store.get 5 i = some (if i = 0 then M.lit (n:ℚ) else M.lit 0)) ∧
        (∀ i < 2, x.store.get 6 i = some (M.mul (τ (pos+i) Stream.unif) scale) ∧
          x.store.get 7 i = some (M.lit 4)) ∧ x.store.get 8 0 = some (M.lit 0)) m := by
  refine (rt.in_frame rfl rfl (by room)).seq_le (fun _ _ h => Or.inl h.1) ?_
  intro y fy ⟨py,hy⟩
  let g : ℕ × ℕ := (6,0)
  have hlG : y.Live [g] := by room [g]
  have hcG : y.Room [g] [2] := by
    simp only [Mem.Room,g,Nat.zero_add,and_true]
    rw [fy.len_eq]
    omega
  call (sampleRoutine_meets sample Stream.unif) [2] (g) as v fv pv (samples) stored
  obtain rfl := stored
  have samp (i : ℕ) (hi : i < 2) : v.store.get 6 i = some (τ (pos+i) Stream.unif) := by
    have hv := Store.get_of_readBlock hsamples hi default
    simpa [g,Tape.window_shift,Tape.window,List.getD_eq_getElem?_getD,hi,py] using hv
  have scale' : v.store.get 1 1 = some scale := by kept [g]
  refine (init_axes hS (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => τ (pos+i) Stream.unif) scale samp scale' (by room)).seq_le (by
      rintro b i (h|h) <;> exact Or.inr (by change b = _ at h; omega)) ?_
  intro w fw ⟨pw,axes⟩
  refine init_partition hS hL hn rfl (fun _ => rfl) rfl rfl (by room) (by room)
    _ _ _ (fun b _ h => Or.inr (by change b = 5 at h; omega))
    (fun b _ h => Or.inr (by change b = 8 at h; omega)) ?_
  intro x fx px sizes done
  refine (Writes.skip (m := x) (P := fun x => _) ?_).mono bot_le (fun _ _ h => h)
  refine ⟨by omega,?_,sizes,fun i hi => ?_,done⟩
  · apply fx.keep reads (by rintro b i (h|h) h' <;> change b = _ at h h' <;> omega)
    apply fw.keep reads (by rintro b i (h|h) h' <;> change b = _ at h h' <;> omega)
    apply fv.keep reads _ hy
    intro b i hb h
    change b = 3 at h
    rcases hb with used|empty
    · have e : b = 6 := used.1
      omega
    · exact empty
  · exact ⟨(fx.get_eq (by rintro (h|h) <;> exact (by decide : (6:ℕ) ≠ _) h)).trans
      (axes i hi).1,(fx.get_eq (by rintro (h|h) <;> exact (by decide : (7:ℕ) ≠ _) h)).trans
      (axes i hi).2⟩

end NLAlib.SpectralSubdivision
