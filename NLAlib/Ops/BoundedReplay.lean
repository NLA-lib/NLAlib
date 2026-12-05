/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.ExecutionAccess

/-!
# Bounded replay of an admitted source derivation

Boolean branches and data-dependent index queries follow the original execution. For each
successful index query the source bounds the returned index, and admission certifies that
bound at this environment. Numerical and tape restrictions on primitive calls are separate.

## Main results

* `NLAlib.Ops.KernelMachine.execution_of_admission` replays an admitted reference derivation
  with the same result and accounting.
-/

@[expose] public section

namespace NLAlib.Ops

open Reference

variable {Op Tst K : Type}

/-- For a backend with no samples whose carrier consists of legal words, guarding the block
interpreter preserves all its partial arithmetic operations. Index queries remain checked. -/
theorem KernelMachine.call_eq_of_noSamples (F : KernelMachine Op Tst K) (lim : ℕ)
    (hs : ∀ o d, (F.operation o).win d = 0) (hv : ∀ v, F.wordFits v = true) :
    (F.interp lim).call = F.abstractInterp.call := by
  funext o d xs ys τ m
  simp [interp, abstractInterp, hs, hv, BlockFn.apply]

/-- The tape cursor after a successful primitive is exactly the end of its sampled window. -/
theorem BlockFn.pos_of_apply {f : BlockFn K} {d xs ys} {τ : Tape K} {m m' : Mem K}
    (h : f.apply d xs ys τ m = some m') : m'.pos = m.pos + f.win d := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := BlockFn.apply_eq_some_iff.mp h
  simp

/-- Replay a primitive when its actual stream and final cursor fit, on a carrier of legal
words. A zero-window operation incurs no tape-address condition. -/
theorem KernelMachine.call_of_window (F : KernelMachine Op Tst K) {lim : ℕ}
    (hv : ∀ v, F.wordFits v = true) {o d xs ys} {τ : Tape K} {m m' : Mem K}
    (h : F.abstractInterp.call o d xs ys τ m = some m')
    (hw : (F.operation o).win d = 0 ∨ (F.operation o).stream < lim ∧ m'.pos < lim) :
    (F.interp lim).call o d xs ys τ m = some m' := by
  have hp := BlockFn.pos_of_apply (f := F.operation o) h
  have hg : (F.operation o).win d = 0 ∨ m.pos + (F.operation o).win d < lim ∧
      (F.operation o).stream < lim := by grind
  simpa [interp, abstractInterp, hg, hv, BlockFn.apply] using h

private theorem cursor_prefixes (F : KernelMachine Op Tst K) (R : ResourceModel Op Tst)
    (τ : Tape K) :
    (∀ {s ρ a b}, Derives F.abstractInterp R τ s ρ a b → a.mem.pos ≤ b.mem.pos) ∧
    (∀ {s ρ n a b}, Repeats F.abstractInterp R τ s ρ n a b → a.mem.pos ≤ b.mem.pos) ∧
    ∀ {q ds xs t ρ n i a j b}, While F.abstractInterp R τ q ds xs t ρ n i a j b →
      a.mem.pos ≤ b.mem.pos := by
  let D := fun s ρ a b (_ : Derives F.abstractInterp R τ s ρ a b) => a.mem.pos ≤ b.mem.pos
  let P := fun s ρ n a b (_ : Repeats F.abstractInterp R τ s ρ n a b) => a.mem.pos ≤ b.mem.pos
  let W := fun q ds xs t ρ n i a j b (_ : While F.abstractInterp R τ q ds xs t ρ n i a j b) =>
    a.mem.pos ≤ b.mem.pos
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intros
    rename_i run
    first
    | apply Derives.rec (motive_1 := D) (motive_2 := P) (motive_3 := W) (t := run)
    | apply Repeats.rec (motive_1 := D) (motive_2 := P) (motive_3 := W) (t := run)
    | apply While.rec (motive_1 := D) (motive_2 := P) (motive_3 := W) (t := run)
  all_goals
    intros
    simp only [D, P, W, charge, called, allocated, released] at *
    first
    | omega
    | rename_i _ hr _
      have hp := BlockFn.pos_of_apply (f := F.operation _) hr
      omega

/-- A source execution on an admitted layout runs unchanged with finite indices whenever
the primitive call guards preserve calls. The index guard is discharged locally, including
inside nested loops, selected branches and frames. -/
theorem KernelMachine.execution_of_admission (F : KernelMachine Op Tst K) {lim : ℕ}
    {R : ResourceModel Op Tst} {τ : Tape K} {r b : ℕ} {p : Program Op Tst r b}
    {formats : Fin b → StorageFormat} {d : Fin r → ℕ} {m : Mem K} {out : Reference.State Op Tst K}
    (hr : Reference.Execution p F.abstractInterp R formats τ d m out)
    (hs : p.body.AccessSafe (.ofFns F.operation F.testLens) lim F.subtraction
      (Program.environment (b := b) d) m.store.shape)
    (hc : ∀ o ds xs ys m m', F.abstractInterp.call o ds xs ys τ m = some m' → m'.pos ≤ out.mem.pos →
      (F.interp lim).call o ds xs ys τ m = some m') :
    Reference.Execution p (F.interp lim) R formats τ d m out := by
  obtain ⟨ht, hl, raw, run, he⟩ := hr
  obtain rfl := he
  refine ⟨ht, hl, raw, ?_, rfl⟩
  let safe := Stmt.AccessSafe (.ofFns F.operation F.testLens) lim F.subtraction
  have hidx {q xs m v} (hv : F.abstractInterp.index q xs m = some v) (hlt : v < lim) :
      (F.interp lim).index q xs m = some v := by
    simp only [abstractInterp, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨bs, hb, hi⟩ := hv
    simp [interp, hb, hi, hlt]
  change Derives _ _ _ _ _ _ _
  suffices h : safe p.body (Program.environment (b := b) d) m.store.shape →
      raw.mem.pos ≤ raw.mem.pos → Derives (F.interp lim) R τ _ _ _ raw by exact h hs le_rfl
  apply Derives.rec
    (motive_1 := fun s ρ a b _ => safe s ρ a.mem.store.shape →
      b.mem.pos ≤ raw.mem.pos → Derives (F.interp lim) R τ s ρ a b)
    (motive_2 := fun s ρ n a b _ => (∀ i < n, safe s (ρ.pushIdx i) a.mem.store.shape) →
      b.mem.pos ≤ raw.mem.pos → Repeats (F.interp lim) R τ s ρ n a b)
    (motive_3 := fun q ds xs s ρ n i a j b _ =>
      (∀ k, i ≤ k → k < i + n → safe s (ρ.pushIdx k) a.mem.store.shape) →
      b.mem.pos ≤ raw.mem.pos → While (F.interp lim) R τ q ds xs s ρ n i a j b) (t := run)
  case skip => intros; apply Derives.skip
  case seq =>
    intro s t ρ a b c h₁ h₂ ih₁ ih₂ h hpos
    exact .seq (ih₁ h.1 (((cursor_prefixes F R τ).1 h₂).trans hpos)) (ih₂ (h₁.shape_eq ▸ h.2) hpos)
  case call =>
    intros
    exact .call (by assumption) (by assumption) (by assumption) (by assumption)
      (hc _ _ _ _ _ _ (by assumption) (by assumption)) (by assumption)
  case ite =>
    intro q ds xs s t ρ d args v a b hd hx hq _ ih h hpos
    apply Derives.ite (I := F.interp lim) hd hx hq (ih ?_ hpos)
    cases v <;> first | exact h.2.1 | exact h.2.2
  case loop =>
    intro n s ρ k a b hn _ ih h hpos
    obtain ⟨u, hu, _, rounds⟩ := h
    cases hn.symm.trans hu
    exact .loop hn (ih rounds hpos)
  case whileFuel =>
    intro fuel q ds xs s k ρ n j a b c hn hw hnext iw ik h hpos
    obtain ⟨u, hu, _, rounds, exits⟩ := h
    cases hn.symm.trans hu
    have sh := hw.shape_and_bounds
    exact .whileFuel hn
      (iw (fun i _ hi => (rounds i (by omega)).2) (((cursor_prefixes F R τ).1 hnext).trans hpos))
      (ik (sh.1 ▸ exits j (by omega)) hpos)
  case bindIdx =>
    intro q ins bound s ρ xs v n a b hx hn hq hv _ ih h hpos
    obtain ⟨k, _, hk, hf, _, _, body⟩ := h
    cases hn.symm.trans hk
    unfold IExp.FitsUnsigned at hf
    obtain ⟨z, hz, hlt⟩ := hf.1
    cases hn.symm.trans hz
    exact .bindIdx hx hn (hidx hq (hv.trans_lt hlt)) hv (ih (body v hv) hpos)
  case allocAs =>
    intro fmt len s ρ n a b hn _ ih h hpos
    obtain ⟨k, hk, _, _, body⟩ := h
    cases hn.symm.trans hk
    apply Derives.allocAs hn (ih ?_ hpos)
    simp only [safe, allocated, charge, Store.shape_push]
    simpa only [Store.shape, List.length_map] using body
  case frame =>
    intro ds args s ρ d xs a b hd hx hl _ ih h hpos
    obtain ⟨d', xs', ⟨hd', _⟩, ⟨hx', _⟩, body⟩ := h
    cases hd.symm.trans hd'
    cases hx.symm.trans hx'
    exact .frame hd hx hl (ih body hpos)
  case note => intros; exact .note (by solve_by_elim)
  case zero => intros; apply Repeats.zero
  case succ =>
    intro s ρ n a b c hp hb ip ib h hpos
    exact .succ (ip (fun i hi => h i (by omega)) (((cursor_prefixes F R τ).1 hb).trans hpos))
      (ib (hp.shape_eq ▸ h n (by omega)) hpos)
  case cap => intros; apply While.cap
  case stop => intros; exact .stop (by assumption) (by assumption) (by assumption)
  case step =>
    intro q ds xs s ρ n i j d args a b c hd hx hq hb ht ib it h hpos
    exact .step hd hx hq (ib (h i le_rfl (by omega)) (((cursor_prefixes F R τ).2.2 ht).trans hpos))
      (it (fun k hk hk' => hb.shape_eq ▸ h k (by omega) (by omega)) hpos)

end NLAlib.Ops
