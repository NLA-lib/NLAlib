/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.BoundedProgram
public import NLAlib.Ops.Catalog.Functional

/-!
# Functional primitives on the bounded executor

The same block functions and decoded comparisons used for a functional access model supply
its concrete execution. With deterministic operations on a carrier of legal words, all
primitive contracts hold at every index limit. Address checks are handled by the program.

## Main results

* `NLAlib.Ops.Functional.contracts_kernelMachine` realizes the declared functional model
  on the checked machine when no operation reads a tape window.
-/

@[expose] public section

namespace NLAlib.Ops.Functional

variable {K Op : Type}

/-- Bounded execution of the local primitive functions and decoded comparisons in a
functional model. The carrier consists of legal words. -/
noncomputable def kernelMachine (dec : K → ℝ) (functions : Op → BlockFn K)
    (subtraction : IndexSubtraction := .checked) : KernelMachine Op CmpTst K where
  operation := functions
  testLens c _ := c.lens
  test c _ xs := some (c.fn dec xs)
  index _ _ := none
  wordFits _ := true
  subtraction := subtraction

/-- A deterministic functional kernel with no samples agrees with its model interpretation
at every index width, including on ill-formed primitive operands. -/
theorem interp_kernelMachine (dec : K → ℝ) (functions : Op → BlockFn K)
    (sub : IndexSubtraction) (limit : ℕ) (hwin : ∀ o ds, (functions o).win ds = 0) :
    (kernelMachine dec functions sub).interp limit = interp dec functions := by
  unfold KernelMachine.interp interp
  congr 1
  · funext o d xs ys τ m
    simp [kernelMachine, hwin, BlockFn.apply, Interp.ofFns]
  · funext c d a m
    cases h : m.readBlocks a c.lens <;> simp [kernelMachine, h]
  · funext c a m
    simp [kernelMachine]

/-- Every deterministic instance of the functional model satisfies its primitive contracts
on the concrete kernel at the chosen width and admitted input. -/
theorem contracts_kernelMachine [Inhabited K] {r b : ℕ} {P : Problem K r b}
    (dec : K → ℝ) (functions : (d : Fin r → ℕ) → P.Input d → Op → BlockFn K)
    (admissible : Op → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Prop)
    (R : ResourceModel Op CmpTst) (d : Fin r → ℕ) (x : P.Input d)
    (sub : IndexSubtraction) (limit : ℕ) (hwin : ∀ o ds, (functions d x o).win ds = 0) :
    (modelWithAdm P dec functions admissible R).contracts d x
      ((kernelMachine dec (functions d x) sub).interp limit) := by
  rw [interp_kernelMachine _ _ _ _ hwin]
  refine ⟨fun o => Interp.ofFns_isFn (Tst := CmpTst) _ .total o _, ?_⟩
  intro c
  exact ⟨(interp_contracts dec (functions d x)).2 c, fun _ _ => rfl⟩

end NLAlib.Ops.Functional
