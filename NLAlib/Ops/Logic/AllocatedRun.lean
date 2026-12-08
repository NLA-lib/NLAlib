/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.RunMeasurable

/-!
# Total execution with the actual allocated store

When a random subroutine produces a witness that depends on the tape, its estimate
can be applied at the unique initialized scratch state of the call.

## Main results

* `NLAlib.Ops.writes_allocs_on_pushAll` transfers total correctness at that
  concrete state through allocation and deallocation of the chain.
-/

@[expose] public section

namespace NLAlib.Ops

/-- A total proof at the concrete pushed store is sufficient for the caller.
The postcondition may observe all surviving words and the final tape position. -/
theorem writes_allocs_on_pushAll {K Op Tst : Type} {I : Interp Op Tst K} {τ : Tape K}
    {ρ : Env} {lens : List IExp} {body : Stmt Op Tst} {ns : List ℕ} {m : Mem K}
    {F : Fp} {P : Mem K → Prop} (hn : IExp.evalList ρ.idx lens = some ns)
    (hkeep : ∀ {s s' : Store K} {p}, Store.Below m.store.length s s' →
      P ⟨s, p⟩ → P ⟨s', p⟩)
    (hbody : Writes .total I τ body
      ⟨ρ.idx, ρ.buf ++ (List.range ns.length).map (m.store.length + ·)⟩
      (F ⊔ Fp.above m.store.length) P ⟨m.store.pushAll ns, m.pos⟩) :
    Writes .total I τ (Stmt.allocs lens body) ρ F P m := by
  obtain ⟨out,he,fr,hp⟩ := wp_total_iff.mp hbody
  refine wp_total_iff.mpr ⟨⟨Store.pop^[ns.length] out.store, out.pos⟩, ?_, fr.iterate_pop, ?_⟩
  · rw [eval_allocs hn, he]
    rfl
  · apply hkeep (Store.below_iterate_pop _ ?_) hp
    rw [fr.length_eq,Store.length_pushAll]

end NLAlib.Ops
