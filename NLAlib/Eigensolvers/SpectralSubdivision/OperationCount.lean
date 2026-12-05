/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Work

/-!
# Instruction count for general complex Schur subdivision

The count includes the setup, both exit paths, and every level of the instrumented Ops tree.
The size-ranked scan gives a cubic budget even with classical kernel costs.

## Main results

* `NLAlib.SpectralSubdivision.schurProgram_instructionCount_le` bounds the counted execution.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- Instruction budget at matrix order `d 0`, subdivision depth `d 1` and Newton cap `d 2`. -/
def operationCount (d : Fin 3 → ℕ) : ℕ :=
  classicalWorkBound (d 0) (d 1) (d 2)

/-- The generic instruction analyzer treats each index query separately. This is its
unrefined polynomial before applying the size-rank bound. -/
theorem countPoly_schurProgram :
    schurProgram.countPoly =
      [(243, []), (198, [1]), (115, [0, 0, 0, 0, 1, 2]), (40, [0, 0, 1, 2]),
       (469, [0, 0, 0, 1, 2]), (117, [0, 1, 2]), (242, [0, 0, 1]), (279, [0, 0, 0, 1]),
       (613, [0, 1]), (29, [0]), (166, [0, 0])] := by
  kernel_rfl

/-- Evaluation of the generic static polynomial, before summing the ranked block costs. -/
theorem eval_countPoly_schurProgram (d : Fin 3 → ℕ) :
    CountPoly.eval (List.ofFn d) schurProgram.countPoly =
      d 1 * d 2 * (115 * d 0 ^ 4 + 469 * d 0 ^ 3 + 40 * d 0 ^ 2 + 117 * d 0) +
      d 1 * (279 * d 0 ^ 3 + 242 * d 0 ^ 2 + 613 * d 0 + 198) +
      166 * d 0 ^ 2 + 29 * d 0 + 243 := by
  rw [countPoly_schurProgram]
  poly_eval []

/-- **Instruction count for Schur subdivision.** At matrix order $n$, subdivision depth
$L$ and Newton cap $c$, every returned execution of $\mathsf{schurProgram}(\mathbf{A},L,c)$,
including a fallback, uses at most
$$Lc(300n^3+978n^2+117n)+L(194n^3+708n^2+612n+230)+166n^2+29n+243$$
unit instructions. Each matrix kernel call, scalar operation, sample, query and structural
instruction has weight one. No printed source.
Result: spectral-subdivision-instruction-count -/
theorem schurProgram_instructionCount_le {K : Type} (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {formats : Fin 5 → StorageFormat}
    {d : Fin 3 → ℕ} {m : Mem K} {st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) K}
    (hr : exec schurProgram I R formats τ d m = some st) :
    (Dense.resources (fun _ _ => 1) (fun _ _ => 0)).work st.cost ≤ operationCount d := by
  simpa [operationCount] using schurProgram_work_le R (fun _ _ => 1) (fun _ _ => 0) 1
    (by decide) (fun _ _ => by simp) hr

end NLAlib.SpectralSubdivision
