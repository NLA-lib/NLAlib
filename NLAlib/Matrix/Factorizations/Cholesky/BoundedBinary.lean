/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.Cholesky.BinaryRange
public import NLAlib.Ops.BoundedProgram

/-!
# Bounded binary arithmetic in checked Cholesky launches

The checked program can use the same partial block functions as the finite-exponent
factorization proof. The scalar interpretation below discharges its primitive contracts
for every index width. Address, payload and instruction admission is separate.

## Main results

* `NLAlib.Cholesky.rightLooking_meets_checkedBinary` transfers the mixed residual guarantee.
-/

@[expose] public section

namespace NLAlib.Cholesky

open Ops Computation

/-- The bounded binary Cholesky theorem at the primitive interpretation used by
`Program.execBounded`. Clipped natural subtraction implements the routine's positive-size
test. The format includes subnormals and rejects arithmetic targets outside its range. -/
theorem rightLooking_meets_checkedBinary (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits)
    (r : ℝ → ℤ) (hr : ∀ x, AbsRelErr 0 (1 / 2) x (r x : ℝ)) (limit : ℕ)
    {B μ Ω : ℝ} (hΩ : Ω ≤ fmt.maxFinite) :
    letI : Inhabited (BinaryFloat fmt) := ⟨BinaryFinite.zero fmt he⟩
    let M := BinaryFinite.machine fmt he r hr
    let ops := M.guardedFn Subtype.val (fun x => |x| ≤ fmt.maxFinite)
    (rightLooking (Op := ScalarOp) (Tst := Empty)).Meets
      ((KernelMachine.ofWordFns ops .saturating).interp limit)
      (rightLookingMixedSpec M Subtype.val ((2 : ℝ)⁻¹ ^ fmt.mantissaBits)
        ((2 : ℝ) ^ fmt.minExponent / 2) B μ Ω) := by
  dsimp only
  rw [KernelMachine.interp_ofWordFns _ _ _ (fun o _ => by cases o <;> rfl)]
  exact rightLooking_meets_binaryFinite fmt he r hr _ (fun o => Interp.ofFns_isFn _ _ o _) hΩ

end NLAlib.Cholesky
