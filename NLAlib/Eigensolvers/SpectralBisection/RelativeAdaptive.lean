/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticAdaptiveSearch
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticRequestPrecision
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticSearchFrame
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticExecution

/-!
# Shah's automatic diagonalization with stored requests

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.adaptiveScalar` and
  `NLAlib.SpectralBisection.RelativeAutomatic.adaptiveDense` are fixed programs whose only
  dimension is the matrix order.
* `NLAlib.SpectralBisection.RelativeAutomatic.requestDriver_result` includes both searches and
  their call frame in the execution and resource accounting.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops SpectralSubdivision

/-- Search both stored requests and use twice each search count as the bounded solver index. -/
def requestDriver {Op Tst : Type} [Has ScalarOp Op] [Has CmpTst Tst]
    (solver : Program Op Tst 3 5) : AdaptiveProgram Op Tst 1 5 :=
  ⟨requestSearch 1 5 (requestSearch 2 5 (.block (.frame requestDims requestOperands solver.body)))⟩

/-- Embed scalar calls in the scalar, sample and index signature of the linked solver. -/
local instance adaptiveScalarOps : Has ScalarOp ScalarOperation :=
  Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance

/-- The scalar driver includes both request searches and the expanded Givens solver. -/
def adaptiveScalar : AdaptiveProgram ScalarOperation ScalarIndex.Queries 1 5 :=
  requestDriver scalar

/-- The supplied-kernel driver computes both capacities in scalar arithmetic. -/
def adaptiveDense : AdaptiveProgram DenseOp ScalarIndex.Queries 1 5 :=
  requestDriver dense

/-- Primitive, query and bookkeeping charges accumulated before entering the solver. -/
noncomputable def requestDriverCount {Op Tst : Type} [Has ScalarOp Op] [Has CmpTst Tst]
    (i j : ℕ) : Count (Op ⊕ Bookkeeping) Tst :=
  requestSearchCount i + requestSearchCount j + requestFrameCost

/-- The actual search counts determine the whole-program cost increment. The two
two-cell workspaces are released before the solver runs. The frame contributes its own
address and index charges, and both the tape position and the five buffers agree. -/
theorem requestDriver_result {Op Tst : Type} [Has ScalarOp Op] [Has CmpTst Tst]
    (solver : Program Op Tst 3 5) (I : Interp Op Tst ℝ) (R : ResourceModel Op Tst)
    (typed : (requestDriver solver).wellTyped R (fun _ => .cell) = true)
    (fixed : solver.wellTyped R (fun _ => .cell) = true)
    {M : Machine ℝ} (s : IsScalar M I) (c : IsCmp id I) (one : M.lit 1 = 1)
    (ws : ∀ o : ScalarOp, R.workspace (Has.inj o) [] = 0)
    (wq : ∀ q ds, R.queryWorkspace q ds = 0) {n i j : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {ε δ : ℝ}
    (hi : RequestCrossing M ε i) (hj : RequestCrossing M δ j) (τ : Tape ℝ) :
    (requestDriver solver).Executes I R (fun _ => .cell) τ ![n] (memory A ε δ)
      ((Ops.exec solver I R (fun _ => .cell) τ ![n, 2*i, 2*j] (memory A ε δ)).map
        (St.addHistory (requestDriverCount i j) 2)) := by
  let m := memory A ε δ
  let ρ := Program.environment (b := 5) ![n]
  let ci : Count (Op ⊕ Bookkeeping) Tst := requestSearchCount i
  let cj : Count (Op ⊕ Bookkeeping) Tst := requestSearchCount j
  let result := (Ops.exec solver I R (fun _ => .cell) τ ![n, 2*i, 2*j] m).map
    (St.addHistory (requestDriverCount i j) 2)
  have zero (b : Reference.State Op Tst ℝ) : b.reserveQueries R = b := by
    simp [St.reserveQueries, R.queryReserve_of_zero wq]
  have fr := requestFrame_result solver I R τ n i j m (ci + cj) 2 fixed rfl wq
  have body : (requestDriver solver).body.Executes I R τ ρ (St.init m) result := by
    apply requestSearch_executes s c one R ws τ (St.init m) (request := 1) (buf := 1)
      (ρ := ρ) rfl (x := ε) (by rfl) (Nat.zero_le _) i hi.before hi.reached
    apply requestSearch_executes s c one R ws τ _ (request := 2) (buf := 2)
      (ρ := ρ.pushIdx i) rfl (x := δ) (by rfl) (Nat.zero_le _) j hj.before hj.reached
    refine ⟨0, congrArg some ?_⟩
    simpa [St.addHistory, St.init, requestDriverCount, ci, cj, result, ρ] using fr
  obtain ⟨fuel, done⟩ := body
  refine ⟨fuel, ?_⟩
  change (requestDriver solver).execFor I R (fun _ => .cell) τ ![n] m fuel = some result
  unfold AdaptiveProgram.execFor
  split
  · rw [show Program.environment (b := 5) ![n] = ρ from rfl, done]
    simp only [Option.map_some, zero, Option.map_id']
  · rename_i invalid
    exact (invalid ⟨typed, rfl⟩).elim

/-- The scalar program executes the two searches and gives the bounded solver outcome,
including a possible solver fault, with the counts of every preceding instruction. -/
theorem adaptiveScalar_result {u : ℝ} (F : Arithmetic u) {n i j : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {ε δ : ℝ}
    (hi : RequestCrossing F.machine ε i) (hj : RequestCrossing F.machine δ j)
    (one : F.machine.lit 1 = 1) (τ : Tape ℝ) :
    adaptiveScalar.Executes (interp F) resources (fun _ => .cell) τ ![n] (memory A ε δ)
      ((run F (2*i) (2*j) A ε δ τ).map (St.addHistory (requestDriverCount i j) 2)) := by
  have laws := scalar_link_laws F
  have hscalar : IsScalar F.machine (interp F) := fun o => laws.1 o
  have hcmp : IsCmp id (interp F) := laws.2.2.1
  exact requestDriver_result (M := F.machine) scalar (interp F) resources (by rfl) scalar_wellTyped
    hscalar hcmp one (fun _ => rfl) (fun _ _ => rfl) A hi hj τ

/-- The supplied-kernel program executes the two searches before entering the bounded solver,
retaining the caller's matrix-kernel resource model. -/
theorem adaptiveDense_result {u : ℝ} (F : Arithmetic u) {n i j : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {ε δ : ℝ}
    (hi : RequestCrossing F.machine ε i) (hj : RequestCrossing F.machine δ j)
    (one : F.machine.lit 1 = 1) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (w v : MatrixOp → List ℕ → ℕ) (τ : Tape ℝ) :
    adaptiveDense.Executes (denseInterp F.machine id (EntryCodec.pair ℝ) mm qr)
      (Dense.resources w v) (fun _ => .cell) τ ![n] (memory A ε δ)
      ((runDense F (2*i) (2*j) mm qr w v A ε δ τ).map
        (St.addHistory (requestDriverCount i j) 2)) := by
  obtain ⟨hs, _, _, _, _, hc, _⟩ := denseInterp_contracts F.machine id (EntryCodec.pair ℝ) mm qr
  exact requestDriver_result dense _ (Dense.resources w v) (by rfl) (dense_wellTyped w v)
    hs hc one (fun _ => rfl) (fun _ _ => rfl) A hi hj τ

end NLAlib.SpectralBisection.RelativeAutomatic
