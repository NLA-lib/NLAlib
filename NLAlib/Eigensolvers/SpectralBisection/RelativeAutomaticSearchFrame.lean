/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomatic
public import NLAlib.Ops.Reference.Equivalence

/-!
# Passing the two search counters to the automatic diagonalization solver

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.requestFrame_result` transfers a successful solver
  execution to its call frame, including the cost and peak inherited from the two searches.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.RelativeAutomatic

open Ops

/-- The original dimension followed by twice the two completed search counts. The five
intervening index slots contain offsets of resident buffers. -/
def requestDims : List IExp := [.var 0, .const 2 * .var 6, .const 2 * .var 7]

/-- The input matrix, two requests and both output buffers in the original store. -/
def requestOperands : List Operand :=
  [⟨0, .const 0⟩, ⟨1, .const 0⟩, ⟨2, .const 0⟩, ⟨3, .const 0⟩, ⟨4, .const 0⟩]

/-- Structural instructions for passing the computed indices and five resident buffers. -/
noncomputable def requestFrameCost {Op Tst : Type} : Count (Op ⊕ Bookkeeping) Tst :=
  Reference.dimensions requestDims + Reference.operands requestOperands + Reference.core .frame

/-- After releasing search scratch, the old solver can run on the original buffers in its
new frame. Its output has precisely the solver counts plus the incoming and frame counts.
The observed scratch peak is the maximum of the incoming peak and the solver's raw peak. -/
theorem requestFrame_result {Op Tst K : Type} (solver : Program Op Tst 3 5)
    (I : Interp Op Tst K) (R : ResourceModel Op Tst) (τ : Tape K)
    (n i j : ℕ) (m : Mem K) (prior : Count (Op ⊕ Bookkeeping) Tst) (peak : ℕ)
    (typed : solver.wellTyped R (fun _ => .cell) = true) (len : m.store.length = 5)
    (wq : ∀ q ds, R.queryWorkspace q ds = 0) :
    Reference.instrumented I R τ (.frame requestDims requestOperands solver.body)
        (((Program.environment (b := 5) ![n]).pushIdx i).pushIdx j)
        (St.addHistory prior peak (St.init m)) =
      (Ops.exec solver I R (fun _ => .cell) τ ![n, 2*i, 2*j] m).map
        (St.addHistory (prior + requestFrameCost) peak) := by
  let args : List (ℕ × ℕ) := [(0,0), (1,0), (2,0), (3,0), (4,0)]
  have live : m.Live args := by simp [args, Mem.Live, len]
  rw [Reference.instrumented_frame (d := [n, 2*i, 2*j]) (xs := args)
    I R τ _ _ _ _ _ (Nat.zero_le _) rfl rfl live]
  change Reference.instrumented I R τ solver.body (Program.environment (b := 5) ![n, 2*i, 2*j])
    (Reference.charge requestFrameCost (St.addHistory prior peak (St.init m))) = _
  have eqn : Reference.charge requestFrameCost (St.addHistory prior peak (St.init m)) =
      St.addHistory (prior + requestFrameCost) peak (St.init m) := by
    simp [St.init, St.addHistory, Reference.charge]
  have zero (b : Reference.State Op Tst K) : b.reserveQueries R = b := by
    simp [St.reserveQueries, R.queryReserve_of_zero wq]
  simp only [eqn, Ops.exec, if_pos (And.intro typed len), zero, Option.map_id']
  exact (map_addHistory_exec ..).symm

end NLAlib.SpectralBisection.RelativeAutomatic
