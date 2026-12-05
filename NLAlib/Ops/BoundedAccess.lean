/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.BoundedProgram

/-!
# Whole-program address safety

The safety predicate uses the ordinary index and operand semantics. It covers every potential
branch, every legal query result and every loop iteration, with the store shape extended
exactly for the scope of an allocation. The witnesses describe resolved source addresses
and every individual word in each primitive interval, including reads made by tests.

## Main results

* `NLAlib.Ops.Stmt.accessSafe_of_checkAccess` establishes safety before any effects.
* `NLAlib.Ops.Program.accessSafe_of_checkBounds` gives the guarantee for an admitted program.
-/

@[expose] public section

namespace NLAlib.Ops

namespace Bounded

/-- Ordinary dimension evaluation together with safety of every intermediate expression. -/
def DimensionsFit (limit : ℕ) (sub : IndexSubtraction) (ρ : Env) (ds : List IExp)
    (d : List ℕ) : Prop :=
  IExp.evalList ρ.idx ds = some d ∧ ∀ e ∈ ds, e.FitsUnsigned limit ρ.idx sub

/-- The reference addresses, with live representable handles and safe offset expressions. -/
def OperandsFit (limit : ℕ) (sub : IndexSubtraction) (ρ : Env) (sh : List ℕ)
    (xs : List Operand) (a : List (ℕ × ℕ)) : Prop :=
  Operand.evalList ρ xs = some a ∧ ∀ x ∈ xs, x.off.FitsUnsigned limit ρ.idx sub ∧
    ∃ b, ρ.buf[x.buf]? = some b ∧ b < sh.length ∧ b < limit

/-- All dimension, offset and word accesses made by a Boolean query at this environment. -/
def QueryFits {Op Tst : Type} (E : OperandExtents Op Tst) (limit : ℕ) (sub : IndexSubtraction)
    (q : Tst) (ds : List IExp) (xs : List Operand) (ρ : Env) (sh : List ℕ) : Prop :=
  ∃ d a, DimensionsFit limit sub ρ ds d ∧ OperandsFit limit sub ρ sh xs a ∧
    BlocksFit limit sh a (E.test q d)

private theorem bind_ok {α β : Type} {x : Except KernelFault α} {f : α → Except KernelFault β}
    {b : β} : (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem value_ok {sub : IndexSubtraction} {lim : ℕ} {ρ : Env} {e : IExp} {v : ℕ}
    (h : value sub lim ρ e = .ok v) : e.FitsUnsigned lim ρ.idx sub ∧ e.eval ρ.idx = some v := by
  cases he : e.evalUnsigned lim ρ.idx sub with
  | none => simp [value, he] at h
  | some n =>
    have hn : n = v := by simpa [value, he] using h
    exact (IExp.evalUnsigned_eq_some_iff lim ρ.idx e v sub).mp (hn ▸ he)

private theorem dimensions_ok {lim : ℕ} {sub : IndexSubtraction} {ρ : Env} {ds : List IExp}
    {d : List ℕ} (h : ds.mapM (value sub lim ρ) = .ok d) : DimensionsFit lim sub ρ ds d := by
  induction ds generalizing d with
  | nil => cases h; simp [DimensionsFit]
  | cons e es ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, hr⟩ := bind_ok.mp h
    obtain ⟨vs, hvs, heq⟩ := bind_ok.mp hr
    cases heq
    obtain ⟨hf, he⟩ := value_ok hv
    obtain ⟨hr, hs⟩ := ih hvs
    refine ⟨by simp [he, hr], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hf
    · exact hs x hx

private theorem operands_ok {lim : ℕ} {sub : IndexSubtraction} {ρ : Env} {sh : List ℕ}
    {xs : List Operand} {a : List (ℕ × ℕ)} (h : args sub lim sh ρ xs = .ok a) :
    OperandsFit lim sub ρ sh xs a := by
  induction xs generalizing a with
  | nil => cases h; simp [OperandsFit]
  | cons x xs ih =>
    unfold args at h
    rw [List.mapM_cons] at h
    obtain ⟨p, hp, hr⟩ := bind_ok.mp h
    obtain ⟨ps, hps, heq⟩ := bind_ok.mp hr
    cases heq
    obtain ⟨hlist, hs⟩ := ih hps
    split at hp <;> try contradiction
    rename_i b hb
    simp only [bind, Except.bind, pure, Except.pure, throw] at hp
    split at hp <;> try contradiction
    split at hp <;> try contradiction
    split at hp <;> try contradiction
    rename_i v hv
    cases hp
    obtain ⟨hf, he⟩ := value_ok hv
    refine ⟨by simp [Operand.eval_eq, hb, he, hlist], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hf, b, hb, by omega, by omega⟩
    · exact hs y hy

private theorem rounds_ok {step : ℕ → ℕ → Except KernelFault ℕ} {n i gas out : ℕ}
    (h : rounds step n i gas = .ok out) :
    ∀ j, i ≤ j → j < i + n → ∃ g r, step j g = .ok r := by
  induction n generalizing i gas with
  | zero => intros; omega
  | succ n ih =>
    obtain ⟨r, hr, hs⟩ := bind_ok.mp h
    intro j h₁ h₂
    by_cases hj : i = j
    · exact hj ▸ ⟨gas, r, hr⟩
    · exact ih hs j (by omega) (by omega)

private theorem alternatives_ok {next : ℕ → Except KernelFault ℕ} {n i gas out : ℕ}
    (h : alternatives next n i gas = .ok out) :
    ∀ j, i ≤ j → j < i + n → ∃ r, next j = .ok r := by
  induction n generalizing i gas with
  | zero => intros; omega
  | succ n ih =>
    obtain ⟨r, hr, hs⟩ := bind_ok.mp h
    intro j h₁ h₂
    by_cases hj : i = j
    · exact hj ▸ ⟨r, hr⟩
    · exact ih hs j (by omega) (by omega)

end Bounded

open Bounded

/-- Every possible visit to this statement uses representable indices and in-bounds word
addresses. The quantified indices are precisely the source loop and query bounds; a fuelled
loop queries strictly before its cap and can enter its continuation at the cap. -/
def Stmt.AccessSafe {Op Tst : Type} (E : OperandExtents Op Tst) (lim : ℕ) (sub : IndexSubtraction) :
    Stmt Op Tst → Env → List ℕ → Prop
  | .skip, _, _ | .abort, _, _ => True
  | .note _ t, ρ, sh => t.AccessSafe E lim sub ρ sh
  | .seq s t, ρ, sh => s.AccessSafe E lim sub ρ sh ∧ t.AccessSafe E lim sub ρ sh
  | .call o ds xs ys, ρ, sh => ∃ d a b, DimensionsFit lim sub ρ ds d ∧
      OperandsFit lim sub ρ sh xs a ∧ OperandsFit lim sub ρ sh ys b ∧
      BlocksFit lim sh a (E.operation o d).1 ∧ BlocksFit lim sh b (E.operation o d).2
  | .ite q ds xs t e, ρ, sh => QueryFits E lim sub q ds xs ρ sh ∧
      t.AccessSafe E lim sub ρ sh ∧ e.AccessSafe E lim sub ρ sh
  | .loop bound t, ρ, sh => ∃ n, bound.eval ρ.idx = some n ∧ bound.FitsUnsigned lim ρ.idx sub ∧
      ∀ i < n, t.AccessSafe E lim sub (ρ.pushIdx i) sh
  | .frame ds xs t, ρ, sh => ∃ d a, DimensionsFit lim sub ρ ds d ∧ OperandsFit lim sub ρ sh xs a ∧
      t.AccessSafe E lim sub (Env.frame d a) sh
  | .allocAs _ len t, ρ, sh => ∃ n, len.eval ρ.idx = some n ∧ len.FitsUnsigned lim ρ.idx sub ∧
      sh.length < lim ∧ t.AccessSafe E lim sub (ρ.pushBuf sh.length) (sh ++ [n])
  | .bindIdx _ xs bound t, ρ, sh => ∃ n a, bound.eval ρ.idx = some n ∧
      bound.FitsUnsigned lim ρ.idx sub ∧ OperandsFit lim sub ρ sh xs a ∧
      BlocksFit lim sh a (List.replicate xs.length 1) ∧
      ∀ i ≤ n, t.AccessSafe E lim sub (ρ.pushIdx i) sh
  | .whileFuel bound q ds xs t next, ρ, sh => ∃ n, bound.eval ρ.idx = some n ∧
      bound.FitsUnsigned lim ρ.idx sub ∧
      (∀ i < n, QueryFits E lim sub q ds xs (ρ.pushIdx i) sh ∧
        t.AccessSafe E lim sub (ρ.pushIdx i) sh) ∧
      ∀ i ≤ n, next.AccessSafe E lim sub (ρ.pushIdx i) sh

/-- Admission proves safety at all source environments, including the cells interior to each
primitive's input and output blocks. The conclusion is independent of the host checker. -/
theorem Stmt.accessSafe_of_checkAccess {Op Tst : Type} {R : ResourceModel Op Tst}
    {E : OperandExtents Op Tst} {L : KernelLimits} {sub : IndexSubtraction} {s : Stmt Op Tst}
    {ρ : Env} {sh : List ℕ} {live gas out : ℕ}
    (h : s.checkAccess R E L sub ρ sh live gas = .ok out) :
    s.AccessSafe E L.indexValues sub ρ sh := by
  induction s generalizing ρ sh live gas out with
  | skip | abort => trivial
  | note _ _ ih => exact ih h
  | seq s t ih it =>
    simp only [checkAccess, Bounded.bind_ok] at h
    obtain ⟨_, _, _, hs, ht⟩ := h
    exact ⟨ih hs, it ht⟩
  | call o ds xs ys =>
    simp only [checkAccess, Bounded.bind_ok] at h
    obtain ⟨d, hd, h⟩ := h
    cases ht : E.operation o d with
    | mk ins outs =>
      simp only [ht] at h
      obtain ⟨a, ha, _, hsa, b, hb, _, hsb, _⟩ := h
      exact ⟨d, a, b, dimensions_ok hd, operands_ok ha, operands_ok hb,
        by simpa only [ht] using valid_of_checkBlocks _ _ _ _ hsa,
        by simpa only [ht] using valid_of_checkBlocks _ _ _ _ hsb⟩
  | ite q ds xs t e ih it =>
    simp only [checkAccess, Bounded.bind_ok] at h
    obtain ⟨d, hd, a, ha, _, hsa, h⟩ := h
    split at h <;> simp only [Bounded.bind_ok] at h
    · obtain ⟨_, _, _, ht, _, he, _⟩ := h
      exact ⟨⟨d, a, dimensions_ok hd, operands_ok ha, valid_of_checkBlocks _ _ _ _ hsa⟩,
        ih ht, it he⟩
    · obtain ⟨_, hz, _⟩ := h; contradiction
  | loop bound t ih =>
    simp only [checkAccess, Bounded.bind_ok] at h
    obtain ⟨n, hn, _, _, hr⟩ := h
    obtain ⟨hf, hv⟩ := value_ok hn
    refine ⟨n, hv, hf, fun i hi => ?_⟩
    obtain ⟨_, _, hstep⟩ := rounds_ok hr i (Nat.zero_le _) (by omega)
    obtain ⟨_, _, hs⟩ := Bounded.bind_ok.mp hstep
    exact ih hs
  | frame ds xs t ih =>
    simp only [checkAccess, Bounded.bind_ok] at h
    obtain ⟨d, hd, a, ha, _, _, ht⟩ := h
    exact ⟨d, a, dimensions_ok hd, operands_ok ha, ih ht⟩
  | allocAs fmt len t ih =>
    simp only [checkAccess, Bounded.bind_ok] at h
    obtain ⟨n, hn, h⟩ := h
    split at h
    · split at h <;> simp only [Bounded.bind_ok] at h
      · obtain ⟨_, _, hs⟩ := h
        exact ⟨n, (value_ok hn).2, (value_ok hn).1, by assumption, ih hs⟩
      · obtain ⟨_, hz, _⟩ := h; contradiction
    · obtain ⟨_, hz, _⟩ := Bounded.bind_ok.mp h; contradiction
  | bindIdx q xs bound t ih =>
    simp only [checkAccess, Bounded.bind_ok] at h
    obtain ⟨n, hn, a, ha, _, hsa, h⟩ := h
    split at h <;> simp only [Bounded.bind_ok] at h
    · obtain ⟨_, _, halt⟩ := h
      refine ⟨n, a, (value_ok hn).2, (value_ok hn).1, operands_ok ha,
        valid_of_checkBlocks _ _ _ _ hsa, fun i hi => ?_⟩
      obtain ⟨_, hs⟩ := alternatives_ok halt i (Nat.zero_le _) (by omega)
      exact ih hs
    · obtain ⟨_, hz, _⟩ := h; contradiction
  | whileFuel bound q ds xs t next ih it =>
    simp only [checkAccess, Bounded.bind_ok] at h
    obtain ⟨n, hn, _, _, _, hr, _, _, halt⟩ := h
    refine ⟨n, (value_ok hn).2, (value_ok hn).1, fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨_, _, hg⟩ := rounds_ok hr i (Nat.zero_le _) (by omega)
      simp only [Bounded.bind_ok] at hg
      obtain ⟨d, hd, a, ha, _, hsa, hg⟩ := hg
      split at hg <;> simp only [Bounded.bind_ok] at hg
      · obtain ⟨_, _, hs⟩ := hg
        exact ⟨⟨d, a, dimensions_ok hd, operands_ok ha, valid_of_checkBlocks _ _ _ _ hsa⟩, ih hs⟩
      · obtain ⟨_, hz, _⟩ := hg; contradiction
    · obtain ⟨_, hs⟩ := alternatives_ok halt j (Nat.zero_le _) (by omega)
      exact it hs

/-- The preflight safety theorem is already available on inputs that pass admission, even
if a subsequent partial numerical primitive fails. -/
theorem Program.accessSafe_of_checkBounds {Op Tst K : Type} {r b : ℕ} {p : Program Op Tst r b}
    {F : KernelMachine Op Tst K} {R : ResourceModel Op Tst} {formats : Fin b → StorageFormat}
    {L : KernelLimits} {d : Fin r → ℕ} {m : Mem K}
    (h : p.checkBounds F R formats L d m = .ok ()) :
    p.body.AccessSafe (.ofFns F.operation F.testLens) L.indexValues F.subtraction
      (Program.environment (b := b) d) m.store.shape := by
  unfold checkBounds checkDimensions at h
  simp only [bind, Except.bind, throw, discard] at h
  repeat split at h <;> try contradiction
  cases hc : p.body.checkAccess R (.ofFns F.operation F.testLens) L F.subtraction
      (Program.environment (b := b) d) m.store.shape (p.residentBytes formats m) L.instructions with
  | error e => rw [hc] at h; contradiction
  | ok n => exact Stmt.accessSafe_of_checkAccess hc

end NLAlib.Ops
