/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.Rotation

/-!
# Fixed allocation and loop execution

The address map gives two caller buffers followed by consecutive scratch slots.
Loop invariants retain only entries that are read again.

## Main results

* `NLAlib.Krylov.OracleSolvers.Registers.initial` establishes the input invariant.
* `NLAlib.Krylov.OracleSolvers.Registers.Runs.loop` iterates a verified transition.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers.Registers

open Ops Ops.RealKernels SpectralKernels

variable {I : Interp DenseSpectralOracleOp CmpTst ℝ} {L : Layout} {d : List ℕ}
  {ρ : Env} {c : Stmt DenseSpectralOracleOp CmpTst} {f g : File}

/-- Check all arguments of a nested frame by their slot indices. -/
theorem Runs.wrap {ds : List IExp} {args : List Operand} (ns slots : List ℕ)
    (h : Runs I L d (Env.frame ns (slots.map L.ptr)) c f g)
    (hd : IExp.evalList ρ.idx ds = some ns)
    (ha : Operand.evalList ρ args = some (slots.map L.ptr))
    (hl : slots.all (· < d.length) = true) :
    Runs I L d ρ (.frame ds args c) f g := by
  refine h.frame hd ha ?_
  intro s H p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  exact H.live (List.getElem?_eq_getElem (of_decide_eq_true (List.all_eq_true.mp hl i hi)))

/-- Fixed-count loop with a mathematical state at every iteration. -/
theorem Runs.loop {e : IExp} (P : ℕ → File) (k : ℕ) (he : e.eval ρ.idx = some k)
    (h0 : ∀ p ∈ P 0, lookup f p.1 = some p.2)
    (hs : ∀ i, Runs I L d (ρ.pushIdx i) c (P i) (P (i + 1))) :
    Runs I L d ρ (.loop e c) f (P k) := by
  intro τ s H
  refine writes_loop he (fun _ => L.region) (fun _ _ => le_rfl)
    (fun i t => t.pos = s.pos ∧ Ready L d (P i) t) ⟨rfl, H.retain h0⟩ ?_
  intro i _ t _ ht
  exact (hs i ht.2).mono le_rfl fun _ _ hu => ⟨hu.1.trans ht.1, hu.2⟩

/-- The two external addresses and the scratch region. -/
def layout (B X : ℕ × ℕ) (a n : ℕ) : Layout where
  ptr
    | 0 => B
    | 1 => X
    | i + 2 => (a + i, 0)
  region := Store.inBlock X.1 X.2 n ⊔ Fp.above a

/-- Establish the register invariant immediately after the allocations. -/
theorem initial {B X : ℕ × ℕ} {m n : ℕ} {s : Mem ℝ} {t : Store ℝ}
    (b : Value) (hb : B.1 < s.store.length) (hx : X.1 < s.store.length)
    (hne : B.1 ≠ X.1) (hr : s.store.readBlock B.1 B.2 m = some b.words)
    (hc : X.2 + n ≤ s.store.len X.1)
    (hs : t.length = s.store.length + d.length)
    (hl : ∀ i (hi : i < d.length), t.len (s.store.length + i) = d[i])
    (he : Store.Below s.store.length s.store t) :
    Ready (layout B X s.store.length n) (m :: n :: d) [(0, b)] ⟨t, s.pos⟩ := by
  constructor
  · intro i j hij
    match i, j with
    | 0, 0 | 1, 1 => exact (hij rfl).elim
    | 0, 1 => exact hne
    | 1, 0 => exact hne.symm
    | 0, j+2 | 1, j+2 | j+2, 0 | j+2, 1 => simp [layout]; omega
    | i+2, j+2 => simp [layout]; omega
  · intro i k hi
    match i with
    | 0 | 1 => simp [layout, hs]; omega
    | j+2 =>
      have hj := List.getElem?_eq_some_iff.mp hi
      simp [layout, hs]
      simpa using hj.1
  · intro i k hi hn
    match i with
    | 0 => exact (hn rfl).elim
    | 1 =>
      simp at hi
      subst k
      simpa [layout, (he X.1 hx).1] using hc
    | j+2 =>
      change d[j]? = some k at hi
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      simp [layout, hl j hj]
  · intro i k hi hn
    match i with
    | 0 => exact (hn rfl).elim
    | 1 =>
      obtain rfl := Option.some.inj (show some n = some k from hi)
      exact le_sup_left
    | j+2 =>
      exact le_sup_of_le_right (by intro i o hi; exact (Nat.le_add_right _ j).trans hi.1.ge)
  · intro i v hi k hk
    by_cases e : i = 0
    · subst i
      obtain rfl := Option.some.inj (show some b = some v from hi)
      obtain rfl := Option.some.inj (show some m = some k from hk)
      exact he.readBlock_of hb hr
    · simp [lookup, e] at hi

/-- Remove a statically known prefix of allocations to name the remaining code. -/
def afterAlloc : ℕ → Stmt DenseSpectralOracleOp CmpTst → Stmt DenseSpectralOracleOp CmpTst
  | k + 1, .allocAs _ _ c => afterAlloc k c
  | _, c => c

end NLAlib.Krylov.OracleSolvers.Registers
