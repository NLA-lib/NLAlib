/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Problem
public import NLAlib.Eigensolvers.SpectralSubdivision.Projector
public import NLAlib.Ops.Certification

/-!
# Native Schur entry and the initial subdivision state

For a nonscalar input the program copies the admitted matrix, sets the initial basis
to the identity, writes the zero status, and passes the scale words to subdivision.

## Main results

* `NLAlib.SpectralSubdivision.run_of_subdivide_writes` transfers a total subdivision
  postcondition to the canonical format-checked program on the declared input.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

private theorem input_buffers {K : Type} [Inhabited K] (d : Fin 3 → ℕ)
    (x : (problem (K := K)).Input d) :
    x.val.2 = ![((EntryCodec.pair K).packFinMatrix x.val.1.1).map some,
      [some (x.val.1.2 0), some (x.val.1.2 1)], List.replicate (2*(d 0*d 0)) none,
      List.replicate (2*(d 0*d 0)) none,[none]] := by
  rw [(inputs (K := K)).buffers_eq x]
  funext i
  fin_cases i <;> rfl

local notation "Tree" => Stmt DenseOp (CmpTst ⊕ IdxTst)

/-- Split a right-associated Ops sequence after its first several statements. -/
def splitSequence : ℕ → Tree → Tree × Tree
  | 0, s => (.skip,s)
  | k+1, .seq s t => let p := splitSequence k t; (.seq s p.1,p.2)
  | _+1, s => (s,.skip)

/-- Splitting a sequence preserves its evaluation, including early failure. -/
theorem eval_splitSequence {K : Type} (I : Interp DenseOp (CmpTst ⊕ IdxTst) K)
    (τ : Tape K) (k : ℕ) (s : Tree) (ρ : Env) (m : Mem K) :
    eval I τ s ρ m = (eval I τ (splitSequence k s).1 ρ m).bind
      (eval I τ (splitSequence k s).2 ρ) := by
  induction k generalizing s m with
  | zero => rfl
  | succ k ih =>
    have ident (x : Option (Mem K)) : x = x.bind some := by cases x <;> rfl
    cases s <;> first
      | exact ident _
      | (simp only [splitSequence,eval,Option.bind_assoc]
         congr 1
         funext y
         exact ih _ y)

/-- The copy, identity and zero-status prefix of the actual Schur program. -/
def schurEntry : Tree := (splitSequence 3 schurProgram.body).1

/-- The exact memory reached by the deterministic entry prefix is available before the
first random operation, including the scalar fast path. -/
theorem schurEntry_writes {K : Type} [Inhabited K] {M : Machine K}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hs : IsScalar M I) (τ : Tape K) {n L c : ℕ}
    (x : (problem (K := K)).Input ![n, L, c]) :
    let C := EntryCodec.pair K
    let A := x.val.1.1
    let Id := Matrix.of fun i j : Fin n => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
    let F := fun b (_ : ℕ) => 2 ≤ b ∧ b ≤ 4
    Writes .total I τ schurEntry (Program.environment (b := 5) ![n, L, c]) F
      (fun m => m.pos = 0 ∧ m.store.length = 5 ∧
        m.store.readBlock 1 0 2 = some [x.val.1.2 0,x.val.1.2 1] ∧
        m.store.readBlock 3 0 (2*(n*n)) = some (C.packFinMatrix A) ∧
        m.store.readBlock 2 0 (2*(n*n)) = some (C.packFinMatrix Id) ∧ 0 < m.store.len 4 ∧
        m.store.get 4 0 = some (M.lit 0)) (problem.initial ![n, L, c] x) := by
  intro C A Id F
  let d := ![n, L, c]
  let m := problem.initial d x
  have bufs := input_buffers d x
  have hA := Problem.initial_readBlock d x (0 : Fin 5) (xs := C.packFinMatrix A) (by rw [bufs]; rfl)
  have hpar := Problem.initial_readBlock d x (1 : Fin 5) (xs := [x.val.1.2 0,x.val.1.2 1])
    (by rw [bufs]; rfl)
  have hlen : m.store.length = 5 := by simp [m,Problem.initial]
  have hc2 := Problem.initial_len d x (2 : Fin 5)
  have hc3 := Problem.initial_len d x (3 : Fin 5)
  have hc4 := Problem.initial_len d x (4 : Fin 5)
  rw [bufs] at hc2 hc3 hc4
  change m.store.len 2 = (List.replicate (2*(n*n)) (none : Option K)).length at hc2
  change m.store.len 3 = (List.replicate (2*(n*n)) (none : Option K)).length at hc3
  change m.store.len 4 = 1 at hc4
  simp only [List.length_replicate] at hc2 hc3
  have hrA : m.store.readBlock 0 0 (2*(n*n)) = some (C.packFinMatrix A) := by
    have hw : (C.packFinMatrix A).length = 2*(n*n) :=
      (C.length_packFinMatrix A).trans (Nat.mul_comm _ _)
    rw [hw] at hA
    exact hA
  change Writes .total I τ schurEntry (Env.frame [n,L,c] [(0,0),(1,0),(2,0),(3,0),(4,0)]) F _ m
  refine (writes_frame rfl rfl (by room) (PairMatrix.copy_writes hs (by room) (by disjoint)
    hrA (by room))).seq_le (by
      exact fun _ _ h => by have := h.1; change 2 ≤ _ ∧ _ ≤ 4; dsimp only at this; omega) ?_
  intro m₁ f₁ ⟨p₁, mat⟩
  refine (writes_frame rfl rfl (by room) (PairMatrix.identity_writes hs (by room))).seq_le
    (by exact fun _ _ h => by have := h.1; change 2 ≤ _ ∧ _ ≤ 4; dsimp only at this; omega) ?_
  intro m₂ f₂ ⟨hid,p₂⟩
  have id₂ : m₂.store.readBlock 2 0 (2*(n*n)) = some (C.packFinMatrix Id) := by
    simpa only [Id,C,EntryCodec.pair,Nat.mul_comm,Nat.add_zero,Fin.val_inj] using
      (PairMatrix.holdsEntries_of_holdsVec hid).readBlock_packFinMatrix rfl
  refine (writes_call_const (hs (.lit 0)) rfl trivial (by room)).seq_le
    (by exact fun _ _ h => by have := h.1; change 2 ≤ _ ∧ _ ≤ 4; dsimp only at this; omega) ?_
  intro m₃ f₃ ⟨p₃,flag⟩
  exact (Writes.skip ⟨p₃.trans (p₂.trans p₁),by room,by kept,by kept,by kept,by room,flag⟩).mono
    bot_le (fun _ _ h => h)

/-- After the deterministic entry prefix, evaluation dispatches to subdivision on
every nonscalar input. At order one the returned state is precisely the prepared state. -/
theorem run_after_schurEntry {K : Type} [Inhabited K] {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    (work workspace : MatrixOp → List ℕ → ℕ) (τ : Tape K) {n L c : ℕ}
    (x : (problem (K := K)).Input ![n, L, c]) (m : Mem K) (len : m.store.length = 5)
    (run : eval I τ schurEntry (Program.environment (b := 5) ![n, L, c])
      (problem.initial ![n, L, c] x) = some m) :
    schurProgram.run I (Dense.resources work workspace) (problem (K := K)).formats τ
      ![n, L, c] (problem.initial ![n, L, c] x) =
      if 1 < n then eval I τ subdivide (Env.frame [n,L,c] [(1,0),(3,0),(2,0),(4,0)]) m
      else some m := by
  unfold Program.run Ops.run
  rw [if_pos ⟨wellTyped_schurProgram work workspace,by simp [Problem.initial]⟩,
    eval_splitSequence I τ 3]
  rw [show eval I τ (splitSequence 3 schurProgram.body).1 _ _ = _ from run,Option.bind_some]
  by_cases h : 1 < n
  · rw [if_pos h]
    change iter _ (1 - (1 - (n - 1))) m = _
    rw [show 1 - (1 - (n - 1)) = 1 by omega]
    change (if m.Live [(1,0),(3,0),(2,0),(4,0)] then _ else none) = _
    rw [if_pos (by simp [Mem.Live,len])]
    rfl
  · rw [if_neg h]
    change iter _ (1 - (1 - (n - 1))) m = _
    rw [show 1 - (1 - (n - 1)) = 0 by omega]
    rfl

/-- For every matrix of order at least two, the canonical program enters subdivision
with its original input copied, its identity basis initialized, both scale words
preserved, zero status, and tape position zero. A total postcondition for that
subdivision call therefore applies to the full run. -/
theorem run_of_subdivide_writes {K : Type} [Inhabited K] {M : Machine K}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hs : IsScalar M I)
    (work workspace : MatrixOp → List ℕ → ℕ) (τ : Tape K) {n L c : ℕ} (hn : 1 < n)
    (x : (problem (K := K)).Input ![n, L, c]) (post : Mem K → Prop) :
    let C := EntryCodec.pair K
    let A := x.val.1.1
    let Id := Matrix.of fun i j : Fin n => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
    let F := fun b (_ : ℕ) => 2 ≤ b ∧ b ≤ 4
    (∀ m : Mem K, m.pos = 0 → m.store.length = 5 →
      m.store.readBlock 1 0 2 = some [x.val.1.2 0, x.val.1.2 1] →
      m.store.readBlock 3 0 (2*(n*n)) = some (C.packFinMatrix A) →
      m.store.readBlock 2 0 (2*(n*n)) = some (C.packFinMatrix Id) →
      0 < m.store.len 4 → m.store.get 4 0 = some (M.lit 0) →
      Writes .total I τ subdivide (Env.frame [n,L,c] [(1,0),(3,0),(2,0),(4,0)]) F post m) →
    ∃ out, schurProgram.run I (Dense.resources work workspace) (problem (K := K)).formats τ
      ![n, L, c] (problem.initial ![n, L, c] x) = some out ∧ post out := by
  intro C A Id F body
  obtain ⟨m,run,_,pos,len,par,mat,eye,cap,flag⟩ := wp_total_iff.mp (schurEntry_writes hs τ x)
  obtain ⟨out,done,_,hp⟩ := wp_total_iff.mp (body m pos len par mat eye cap flag)
  exact ⟨out,(run_after_schurEntry work workspace τ x m len run).trans
    ((if_pos hn).trans done),hp⟩

end NLAlib.SpectralSubdivision
