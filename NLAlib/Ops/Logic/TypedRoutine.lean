/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Routine
public import NLAlib.Ops.TypedMemory
public import NLAlib.Ops.ValueMap

/-!
# Numerical specifications of routines on typed memory

A routine proof can use a single mathematical word type while the finite program stores
different native types. Agreement of the primitive calls and queries transports the proof
to the actual output blocks, preserving the tape position.

## Main results

* `NLAlib.Ops.Routine.Meets.post_of_typedRun` gives the numerical postcondition on the
  native output blocks of the closed routine.
-/

@[expose] public section

namespace NLAlib.Ops

/-- Recover the original routine postcondition on the words actually written by a typed
execution. Local hypotheses specify its mathematical interpretation and the input blocks. -/
theorem Routine.Meets.post_of_decodedEval {Op Tst K : Type} {V : StorageFormat → Type}
    {r b : ℕ} {R : ResourceModel Op Tst} {F : TypedMemory.Model V R}
    {f : TypedMemory.Word V → K} {J : Interp Op Tst K} {A : Routine Op Tst} {S : Routine.Spec K}
    (meets : A.Meets J S)
    (shape : A.nd = r ∧ A.ports.length = b) (fit : A.bindsFit b = true)
    (flat : A.flat = true) (contiguous : A.contiguous = true)
    {fmts : Fin b → StorageFormat} {L : KernelLimits} {τ : Tape (TypedMemory.Word V)}
    {d : Fin r → ℕ} {m : Mem (TypedMemory.Word V)} {out xs}
    (run : TypedMemory.run (A.close r b) F fmts L τ d m = .ok out)
    (he : eval J (τ.mapWords f) (A.close r b).body (Program.environment (b := b) d)
      (m.mapWords f) = some (out.mem.mapWords f))
    (inputs : m.readBlocks (A.readArgs (slots b)) (A.readLens (List.ofFn d)) = some xs)
    (pre : S.pre (List.ofFn d) ((τ.mapWords f).shift m.pos) (xs.map (List.map f)))
    (room : m.Room (A.writeArgs (slots b)) (A.writeLens (List.ofFn d))) :
    A.Advances (List.ofFn d) m.pos out.mem.pos ∧ ∃ ys,
      out.mem.readBlocks (A.outArgs (slots b)) (A.outLens (List.ofFn d)) = some ys ∧
      S.post (List.ofFn d) ((τ.mapWords f).shift m.pos) (xs.map (List.map f))
        (ys.map (List.map f)) := by
  have hfit := (TypedMemory.checked_of_run run).1
  have hlen : m.store.length = b := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hfit).1
  have live : (m.mapWords f).Live (slots b) := by simp [Mem.Live, Mem.mapWords, slots, hlen]
  have hw := meets.close shape fit flat contiguous d (τ.mapWords f) (m.mapWords f)
    (xs.map (List.map f)) live (by simp [Mem.readBlocks_mapWords, inputs]) pre
    (Mem.room_mapWords f m _ _ room)
  obtain ⟨m', h', _, advance, ys, hy, post⟩ := hw
  obtain rfl := Option.some.inj (h'.symm.trans he)
  rw [Mem.readBlocks_mapWords] at hy
  obtain ⟨blocks, hb, rfl⟩ := Option.map_eq_some_iff.mp hy
  exact ⟨advance, blocks, hb, post⟩

/-- Recover the original routine postcondition on the words actually written by a typed
execution. Local hypotheses specify its mathematical interpretation and the input blocks. -/
theorem Routine.Meets.post_of_typedRun {Op Tst K : Type} {V : StorageFormat → Type}
    {r b : ℕ} {R : ResourceModel Op Tst} {F : TypedMemory.Model V R}
    {f : TypedMemory.Word V → K} {J : Interp Op Tst K} {A : Routine Op Tst} {S : Routine.Spec K}
    (meets : A.Meets J S) (maps : F.machine.abstractInterp.MapsWords f J)
    (shape : A.nd = r ∧ A.ports.length = b) (fit : A.bindsFit b = true)
    (flat : A.flat = true) (contiguous : A.contiguous = true)
    {fmts : Fin b → StorageFormat} {L : KernelLimits} {τ : Tape (TypedMemory.Word V)}
    {d : Fin r → ℕ} {m : Mem (TypedMemory.Word V)} {out xs}
    (run : TypedMemory.run (A.close r b) F fmts L τ d m = .ok out)
    (inputs : m.readBlocks (A.readArgs (slots b)) (A.readLens (List.ofFn d)) = some xs)
    (pre : S.pre (List.ofFn d) ((τ.mapWords f).shift m.pos) (xs.map (List.map f)))
    (room : m.Room (A.writeArgs (slots b)) (A.writeLens (List.ofFn d))) :
    A.Advances (List.ofFn d) m.pos out.mem.pos ∧ ∃ ys,
      out.mem.readBlocks (A.outArgs (slots b)) (A.outLens (List.ofFn d)) = some ys ∧
      S.post (List.ofFn d) ((τ.mapWords f).shift m.pos) (xs.map (List.map f))
        (ys.map (List.map f)) := by
  exact meets.post_of_decodedEval shape fit flat contiguous run
    (maps.eval τ _ _ (TypedMemory.eval_of_run run)) inputs pre room

end NLAlib.Ops
