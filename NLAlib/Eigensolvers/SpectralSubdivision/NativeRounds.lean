/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Entry
public import NLAlib.Eigensolvers.SpectralSubdivision.AdvanceTail
public import NLAlib.Eigensolvers.SpectralSubdivision.RoundTail
public import NLAlib.Ops.Logic.Allocation

/-!
# The guarded loop of the native solver

The loop body below is extracted from the executable tree. A state before a round is either
still active or has already returned accurate factors with both status words set for exit.

## Main results

* `NLAlib.SpectralSubdivision.eval_subdivision_stages` identifies initialization, bounded
  rounds and the completion branch of the native computation.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision
open Ops MeasureTheory ProbabilityTheory

local notation "Tree" => Stmt DenseOp (CmpTst ⊕ IdxTst)

/-- Initialization and the remaining control tree inside the four traversal allocations. -/
def subdivisionStages := splitSequence 6 (subdivideWith subdivideLevel).splitAllocations.2

/-- Perturbation, the two grid draws and initialization of the native traversal buffers. -/
def subdivisionInit : Tree := subdivisionStages.1

/-- The guarded level call inside the execution tree. -/
def subdivisionRound : Tree := match subdivisionStages.2 with
  | .seq (.loop _ body) _ => body
  | _ => .abort

/-- The cap check and possible fallback from the execution tree. -/
def subdivisionFinish : Tree := match subdivisionStages.2 with
  | .seq _ tail => tail
  | _ => .abort

/-- Environment after the native solver allocates its four persistent traversal buffers. -/
def subdivisionEnv (n L c : ℕ) : Env := ⟨[n,L,c,0,0,0,0],[1,3,2,4,5,6,7,8]⟩

/-- Running the native solver inside its allocations is exactly initialization followed by
the counted guarded rounds and its final completion check. -/
theorem eval_subdivision_stages {K : Type} (I : Interp DenseOp (CmpTst ⊕ IdxTst) K)
    (τ : Tape K) (n L c : ℕ) (m : Mem K) :
    let ρ := subdivisionEnv n L c
    eval I τ (subdivideWith subdivideLevel).splitAllocations.2 ρ m =
      (eval I τ (.seq subdivisionInit (.loop (.const L) subdivisionRound)) ρ m).bind
        (eval I τ subdivisionFinish ρ) := by
  intro ρ
  rw [eval_splitSequence I τ 6]
  change (eval I τ subdivisionInit ρ m).bind (eval I τ
    (.seq (.loop (.var 1) subdivisionRound) subdivisionFinish) ρ) = _
  simp only [eval,Option.bind_assoc]
  rfl

/-- A successful early return stays valid through the remaining skipped levels. -/
def FinishedSchur {K : Type} (M : Machine K) (dec : K → ℝ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) (m : Mem K) : Prop :=
  StoresApproxSchur dec A δ m ∧ m.store.get 4 0 = some (M.lit 0) ∧
    m.store.get 8 0 = some (M.lit 1)

/-- At a live round both zero tests enter the actual frame of the level. -/
theorem native_round_of_active {K : Type} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {dec : K → ℝ} (cmp : IsCmp dec I) {m : Mem K} {τ : Tape K} {n L c j : ℕ}
    {f : K} (zero : dec f = 0) (flag : m.store.get 4 0 = some f)
    (unfinished : m.store.get 8 0 = some f)
    (len : 8 < m.store.length) {P : Mem K → Prop} {F : Fp}
    (level : Writes .total I τ subdivideLevel
      (Env.frame [n, j - 2 * (j / 2), c] [(3, 0), (2, 0), (5, 0), (6, 0), (7, 0), (4, 0), (8, 0)])
        F P m) :
    Writes .total I τ subdivisionRound ((subdivisionEnv n L c).pushIdx j) F P m := by
  refine writes_ite rfl (show Operand.evalList _ _ = some [(4,0)] by rfl)
      (cmp.test_isZero flag) ?_
  simp only [zero,decide_true,if_true]
  refine writes_ite rfl (show Operand.evalList _ _ = some [(8,0)] by rfl)
    (cmp.test_isZero unfinished) ?_
  simp only [zero,decide_true,if_true]
  exact level.in_frame rfl rfl (by room)

/-- A completed round and the final fallback test both leave the actual memory unchanged. -/
theorem native_completed_guards {K : Type} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {dec : K → ℝ} (cmp : IsCmp dec I) {m : Mem K} (τ : Tape K) (n L c j : ℕ)
    {f g : K} (zero : dec f = 0) (one : dec g ≠ 0) (flag : m.store.get 4 0 = some f)
    (done : m.store.get 8 0 = some g) :
    eval I τ subdivisionRound ((subdivisionEnv n L c).pushIdx j) m = some m ∧
      eval I τ subdivisionFinish (subdivisionEnv n L c) m = some m := by
  have round : Writes .total I τ subdivisionRound ((subdivisionEnv n L c).pushIdx j) ⊥
      (fun y => y = m) m := by
    refine writes_ite rfl (show Operand.evalList _ _ = some [(4,0)] by rfl)
      (cmp.test_isZero flag) ?_
    simp only [zero,decide_true,if_true]
    refine writes_ite rfl (show Operand.evalList _ _ = some [(8,0)] by rfl)
      (cmp.test_isZero done) ?_
    simp only [one, decide_false]
    exact Writes.skip rfl
  have finish : Writes .total I τ subdivisionFinish (subdivisionEnv n L c) ⊥
      (fun y => y = m) m := by
    refine writes_ite rfl (show Operand.evalList _ _ = some [(8,0)] by rfl)
      (cmp.test_isZero done) ?_
    simp only [one, decide_false]
    exact Writes.skip rfl
  obtain ⟨_,a,_,rfl⟩ := wp_total_iff.mp round
  obtain ⟨_,b,_,rfl⟩ := wp_total_iff.mp finish
  exact ⟨a,b⟩

end NLAlib.SpectralSubdivision
