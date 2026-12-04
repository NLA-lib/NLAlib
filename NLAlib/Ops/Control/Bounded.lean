/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.BoundedProgram
public import NLAlib.Ops.Control.Procedures

/-!
# Checked launches of high-level control

A bounded unfolding is an ordinary Ops program and can be launched with the existing
machine, formats, work and memory limits. A successful checked launch gives the high-level
return at the chosen height, including the full store and tape cursor.

## Main results

* `NLAlib.Ops.Control.run_of_execBounded` transfers a checked launch to high-level control.
-/

@[expose] public section

namespace NLAlib.Ops.Control

/-- Close a finite control translation at a fixed entry arity. -/
def program {Proc Op Tst : Type} (defs : Proc → Option (Procedure Proc Op Tst)) (height : ℕ)
    (body : Control Proc Op Tst) (r b : ℕ) : Program Op Tst r b := ⟨lower defs height body⟩

/-- Erase a successful resource-checked launch to an execution of the high-level program. -/
theorem run_of_execBounded {Proc Op Tst K : Type} {r b height : ℕ}
    {defs : Proc → Option (Procedure Proc Op Tst)} {body : Control Proc Op Tst}
    {F : KernelMachine Op Tst K} {R : ResourceModel Op Tst} {formats : Fin b → StorageFormat}
    {L : KernelLimits} {τ : Tape K} {d : Fin r → ℕ} {m : Mem K}
    {out : Tools.CSt (Op ⊕ Bookkeeping) Tst K}
    (h : (program defs height body r b).execBounded F R formats L τ d m = .ok out) :
    run defs F.abstractInterp τ height body (Program.environment (b := b) d) m =
      .returned out.mem := by
  have he := Program.eval_of_execBounded h
  change eval _ _ (lower _ _ _) _ _ = _ at he
  rw [eval_lower] at he
  cases hv : run defs F.abstractInterp τ height body (Program.environment (b := b) d) m <;>
    simp [hv, Result.memory] at he
  simp [he]

end NLAlib.Ops.Control
