/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Alg
public import NLAlib.Ops.RoutineProblem

/-!
# The dense Ops problem for general complex Schur subdivision

The supplied matrix and the two scale words determine the entire input. Both matrix
outputs and the status have reserved capacity in the initial memory.

## Main results

* `NLAlib.SpectralSubdivision.initialBytes_problem` gives the resident input and output capacity.
* `NLAlib.SpectralSubdivision.run_order_one` computes the entire scalar return on every tape.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

variable {K : Type} [Inhabited K]

/-- Every square matrix of stored word pairs is admitted at every order and pair of caps.
The two input parameters are the Gaussian amplitude and grid spacing. -/
def inputs : Inputs K 3 5 where
  valid _ := True
  In d := Matrix (Fin (d 0)) (Fin (d 0)) (K × K) × (Fin 2 → K)
  accepts _ _ := True
  slot d := ![.stored (Codec.matrix (EntryCodec.pair K) (d 0) (d 0)) Prod.fst,
    .stored (Codec.vector 2) Prod.snd, .blank (2 * (d 0 * d 0)),
    .blank (2 * (d 0 * d 0)), .blank 1]
  faithful d x y _ h := by
    have h0 := h 0
    have h1 := h 1
    simp only [Slot.input, Matrix.cons_val_zero, Matrix.cons_val_one, Option.some.injEq]
      at h0 h1
    exact Prod.ext ((Codec.matrix (EntryCodec.pair K) (d 0) (d 0)).encode_injective h0)
      ((Codec.vector 2).encode_injective h1)
  admitted := ⟨fun _ => 0, trivial⟩
  inhabited _ _ := ⟨(fun _ _ => default, fun _ => default), trivial⟩

/-- The five-buffer native Schur problem, including initially blank output buffers. -/
abbrev problem : Problem K 3 5 := (inputs (K := K)).problem

/-- Supplied resident storage for the original matrix, the two factors, scales and flag. -/
theorem initialBytes_problem (d : Fin 3 → ℕ) (x : (problem (K := K)).Input d) :
    (problem (K := K)).initialBytes d x = 6 * (d 0 * d 0) + 3 := by
  refine ((inputs (K := K)).initialBytes_eq x).trans ?_
  simp [inputs, Slot.len, Codec.matrix, Codec.vector, EntryCodec.pair, List.ofFn_succ]
  ring

/-- The dense primitive signatures and the cell formats of the five supplied slots agree
at every matrix work and workspace profile. -/
theorem wellTyped_schurProgram (work workspace : MatrixOp → List ℕ → ℕ) :
    schurProgram.wellTyped (Dense.resources work workspace) (fun _ => .cell) = true := by
  rfl

section BaseCases

variable (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (work workspace : MatrixOp → List ℕ → ℕ) (τ : Tape K) (L c : ℕ) (scales : Fin 2 → K)

/-- At order zero the dense interpreter returns empty factors and a zero flag, preserving
both parameters and the initial tape position for all caps and tapes. -/
theorem run_order_zero (A : Matrix (Fin 0) (Fin 0) (K × K)) :
    let d := ![0, L, c]
    let x := (inputs (K := K)).input d (A, scales) trivial
    schurProgram.run (denseInterp M dec (EntryCodec.pair K) mm qr) (Dense.resources work workspace)
      (fun _ => .cell) τ d (problem.initial d x) =
      some ⟨[[], [some (scales 0), some (scales 1)], [], [], [some (M.lit 0)]], 0⟩ := by
  rfl

/-- At order one the entire canonical dense run returns the original scalar, the machine
identity and a zero flag. No tape position is consumed. -/
theorem run_order_one (A : Matrix (Fin 1) (Fin 1) (K × K)) :
    let d := ![1, L, c]
    let x := (inputs (K := K)).input d (A, scales) trivial
    let a := [some (A 0 0).1, some (A 0 0).2]
    schurProgram.run (denseInterp M dec (EntryCodec.pair K) mm qr) (Dense.resources work workspace)
      (fun _ => .cell) τ d (problem.initial d x) =
      some ⟨[a, [some (scales 0), some (scales 1)], [some (M.lit 1), some (M.lit 0)],
        a, [some (M.lit 0)]], 0⟩ := by
  have hA : A = fun _ _ => A 0 0 := by
    funext i j
    fin_cases i
    fin_cases j
    rfl
  generalize hv : A 0 0 = v at hA ⊢
  rw [hA]
  rfl

end BaseCases

end NLAlib.SpectralSubdivision
