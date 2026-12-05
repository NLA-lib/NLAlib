/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Alg
public import NLAlib.Ops.OperationCount

/-!
# Instruction count for general complex Schur subdivision

The count includes the setup, both exit paths, and every level of the instrumented Ops tree.
The static bound charges each scanned block slot at the full matrix order.

## Main results

* `NLAlib.SpectralSubdivision.schurProgram_instructionCount_le` bounds the counted execution.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- Instruction budget at matrix order `d 0`, subdivision depth `d 1` and Newton cap `d 2`. -/
def operationCount (d : Fin 3 → ℕ) : ℕ :=
  d 1 * d 2 * (115 * d 0 ^ 4 + 814 * d 0 ^ 3 + 1323 * d 0 ^ 2 + 741 * d 0) +
    d 1 * (279 * d 0 ^ 3 + 685 * d 0 ^ 2 + 929 * d 0 + 174) +
    166 * d 0 ^ 2 + 29 * d 0 + 243

/-- The polynomial computed from the instrumented native program by the Lean kernel. -/
theorem countPoly_schurProgram :
    schurProgram.countPoly =
      [(243, []), (174, [1]), (115, [0, 0, 0, 0, 1, 2]), (1323, [0, 0, 1, 2]),
       (814, [0, 0, 0, 1, 2]), (741, [0, 1, 2]), (685, [0, 0, 1]),
       (279, [0, 0, 0, 1]), (929, [0, 1]), (29, [0]), (166, [0, 0])] := by
  kernel_rfl

/-- Evaluating the instruction polynomial gives the closed-form budget. -/
theorem eval_countPoly_schurProgram (d : Fin 3 → ℕ) :
    CountPoly.eval (List.ofFn d) schurProgram.countPoly = operationCount d := by
  rw [countPoly_schurProgram]
  simp only [CountPoly.eval, CountPoly.monoEval, operationCount, List.ofFn_succ, List.ofFn_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
    List.getD_cons_zero, List.getD_cons_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

/-- **Instruction count for Schur subdivision.** At matrix order $n$, subdivision depth
$L$ and Newton cap $c$, every returned execution of $\mathsf{schurProgram}(\mathbf{A},L,c)$,
including a fallback, uses at most
$$Lc(115n^4+814n^3+1323n^2+741n)+L(279n^3+685n^2+929n+174)+166n^2+29n+243$$
unit instructions. Each matrix kernel call, scalar operation, sample, query and structural
instruction has weight one. No printed source.
Result: spectral-subdivision-instruction-count -/
theorem schurProgram_instructionCount_le {K : Type} (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {formats : Fin 5 → StorageFormat}
    {d : Fin 3 → ℕ} {m : Mem K} {st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) K}
    (hr : exec schurProgram I R formats τ d m = some st) :
    (Dense.resources (fun _ _ => 1) (fun _ _ => 0)).work st.cost ≤ operationCount d := by
  rw [← eval_countPoly_schurProgram]
  exact schurProgram.exec_weight_le_countPoly R _
    (fun o _ => by cases o <;> simp [Dense.resources]) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) hr

end NLAlib.SpectralSubdivision
