/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticExecution
public import NLAlib.Eigensolvers.SpectralBisection.AutomaticScalar

/-!
# Scalar execution of supplied-radius bisection

## Main definitions

* `NLAlib.SpectralBisection.scalarWithRadius` executes the linked program on the stored inputs.

## Main results

* `NLAlib.SpectralBisection.scalarWithRadius_eq` transfers its output on each tape
  to the supplied-kernel interpretation used by the numerical theorem.
-/

@[expose] public section
namespace NLAlib.SpectralBisection
open Ops

/-- Decode the result of the linked scalar program on the original stored input and tape. -/
noncomputable def scalarWithRadius (d : Fin 3 → ℕ)
    (I : Interp SpectralSubdivision.ScalarOperation ScalarIndex.Queries ℝ) (τ : Tape ℝ)
    (A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) (R δ β : ℝ) :=
  let P := problem (K := ℝ) (· = d) ⟨d, rfl⟩
  (bisectionScalarProgram.run I RelativeAutomatic.resources P.formats τ d
    (P.initial d (radiusInput d A R δ β))).bind (readBisection (d 0))

-- Reduction checks storage formats throughout both the dense and scalar instruction trees.
set_option maxHeartbeats 4000000 in
-- Both sides must unfold to the same evaluator on the linked program.
/-- For every tape, the scalar implementation has exactly the output used in the
supplied-radius success theorem with the linked kernel interpretation. -/
theorem scalarWithRadius_eq (d : Fin 3 → ℕ)
    (I : Interp SpectralSubdivision.ScalarOperation ScalarIndex.Queries ℝ) (τ : Tape ℝ)
    (w v : MatrixOp → List ℕ → ℕ)
    (A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) (R δ β : ℝ) :
    scalarWithRadius d I τ A R δ β =
      bisectionWithRadius d (I.link SpectralSubdivision.scalarTable) (Dense.resources w v)
        τ A R δ β := by
  unfold scalarWithRadius bisectionWithRadius bisectionScalarProgram
  exact congrArg (fun (out : Option (Mem ℝ)) => out.bind (readBisection (d 0)))
    (Program.run_link bisectionProgram SpectralSubdivision.scalarTable I (Dense.resources w v)
      RelativeAutomatic.resources _ τ d _ (by rfl) (by rfl))

end NLAlib.SpectralBisection
