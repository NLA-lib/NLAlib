/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.CG.Spec
public import NLAlib.Krylov.CG.HSCG.Alg
public import NLAlib.Ops.Blas.Decoded
public import NLAlib.Ops.Logic.Tactic
public import NLAlib.Ops.Logic.RoutineIntro
public import NLAlib.Ops.RoutineSyntax

/-!
# Decoded Hestenes–Stiefel states

The stored iterate, residual and direction determine a mathematical CG state.

## Main results

* `NLAlib.Krylov.CG.HSCG.decodedState_step` identifies the update from its vector equations.
* `NLAlib.Krylov.CG.HSCG.StoresState` relates three live buffers to the state.
-/

@[expose] public section

namespace NLAlib.Krylov.CG.HSCG

open Ops
open scoped Matrix

variable {K : Type} [Inhabited K]

/-- Decode the iterate, residual and direction blocks as the mathematical CG state. -/
def decodedState (dec : K → ℝ) (n : ℕ) (xs rs ps : List K) : CGState ℝ (Fin n) :=
  ⟨decv dec n xs, decv dec n rs, decv dec n ps⟩

/-- The scalar CG coefficients and three vector equations determine the decoded next state. -/
theorem decodedState_step {dec : K → ℝ} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (xs rs ps xs' rs' ps' : List K) (a b : ℝ)
    (ha : a = (decv dec n rs ⬝ᵥ decv dec n rs) /
      (decv dec n ps ⬝ᵥ (A *ᵥ decv dec n ps)))
    (hb : b = (decv dec n rs' ⬝ᵥ decv dec n rs') / (decv dec n rs ⬝ᵥ decv dec n rs))
    (hx : decv dec n xs' = decv dec n xs + a • decv dec n ps)
    (hr : decv dec n rs' = decv dec n rs - a • (A *ᵥ decv dec n ps))
    (hp : decv dec n ps' = decv dec n rs' + b • decv dec n ps) :
    decodedState dec n xs' rs' ps' = cgStep A (decodedState dec n xs rs ps) := by
  rw [cgStep_eq]
  change CGState.mk _ _ _ = CGState.mk
    (decv dec n xs + (_ : ℝ) • decv dec n ps)
    (decv dec n rs - (_ : ℝ) • (A *ᵥ decv dec n ps))
    ((decv dec n rs - (_ : ℝ) • (A *ᵥ decv dec n ps)) + (_ : ℝ) • decv dec n ps)
  dsimp only [decodedState]
  have hrf : (fun i => decv dec n rs i - a * (A *ᵥ decv dec n ps) i) =
      decv dec n rs' := hr.symm
  rw [← ha, ← hr, hrf, ← hb, ← hx, ← hp]

/-- Three blocks store a decoded mathematical CG state. -/
def StoresState (dec : K → ℝ) (n : ℕ) (x r p : ℕ × ℕ) (s : CGState ℝ (Fin n))
    (μ : Mem K) : Prop :=
  ∃ xs rs ps, μ.readBlocks [x, r, p] [n, n, n] = some [xs, rs, ps] ∧
    decodedState dec n xs rs ps = s

end NLAlib.Krylov.CG.HSCG
