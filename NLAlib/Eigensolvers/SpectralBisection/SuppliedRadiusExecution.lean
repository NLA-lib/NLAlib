/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.Relative

/-!
# Decoded output of the supplied-radius bisection program

The canonical packed execution returns the basis and eigenvalues of the word algorithm on
the very same tape. This identity holds on every input under the local primitive contracts.

## Main results

* `NLAlib.SpectralBisection.bisectionWithRadius_eq_eigh` identifies the two returned objects
  with the decoded output of the word-level recursion.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops

private theorem readBisection_of_report {n : ℕ} {m : Mem ℝ}
    (result : Matrix (Fin n) (Fin n) (ℝ × ℝ) × (Fin n → ℝ))
    (h : m.readBlocks [(2, 0), (3, 0)] [2 * (n * n), n] =
      some [(EntryCodec.pair ℝ).packFinMatrix result.1, List.ofFn result.2]) :
    readBisection n m = some (decodeMatrix id result.1, result.2) := by
  unfold readBisection
  simp only [resultOperands, resultLengths, Nat.mul_zero, Nat.add_zero]
  rw [h]
  have hvalues : (fun i : Fin n => (List.ofFn result.2)[i.val]?.getD 0) = result.2 := by
    funext i
    simp
  change some (decodeMatrix id ((EntryCodec.pair ℝ).matrix n n _), _) = _
  rw [EntryCodec.matrix_packFinMatrix, hvalues]

/-- Running the supplied-radius program from its canonical packed input returns the word
algorithm's result on the same tape, with its basis decoded as a complex matrix. -/
theorem bisectionWithRadius_eq_eigh
    (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ} (hS : IsScalar M I)
    (hL : DimensionLiterals M I) (hC : IsCmp id I)
    [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm I) (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr I)
    (hQ : IndexQueries id I) (hSample : IsSample I)
    (matrixWork matrixWorkspace : MatrixOp → List ℕ → ℕ) (d : Fin 3 → ℕ) (τ : Tape ℝ)
    (A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) (R eps beta : ℝ)
    (hLit : IsExactNatLit id M (max (d 0) 4)) :
    let B := A.map (fun z => (z.re, z.im))
    let F := tapeMachine M id mm qr (d 0) 0 τ
    let result := eigh F (d 2) (d 1) B R eps beta
      (eighSlotTree F (d 0) (d 2) R beta 0 0 (EighNode.mk (d 0) B R eps (d 1)))
    bisectionWithRadius d I (Dense.resources matrixWork matrixWorkspace) τ A R eps beta =
      some (decodeMatrix id result.1, result.2) := by
  let x := radiusInput d A R eps beta
  let P := problem (K := ℝ) (· = d) ⟨d, rfl⟩
  let μ := P.initial d x
  obtain ⟨hl, _, hroom, hlen, hpos⟩ := initial_problem_geometry d x
  let B := A.map (fun z => (z.re, z.im))
  let ws := (EntryCodec.pair ℝ).packFinMatrix B
  have hread : μ.readBlocks [(0, 0), (1, 0)] [2 * (d 0 * d 0), 3] =
      some [ws, [R, eps, beta]] :=
    Mem.readBlocks_of_cons (initial_readBlock_inputMatrix d x)
      (Mem.readBlocks_of_cons (initial_parameter_words d x) rfl)
  have hw := bisectionRoutine_meets M id mm qr R eps beta B hS hL hC hMM hQR hQ hSample
    [d 0, d 1, d 2] [(0, 0), (1, 0), (2, 0), (3, 0)] τ μ [ws, [R, eps, beta]]
    rfl rfl hl (Routine.separatedAt_of_separated (bisectionRoutine.separated_slots 4) rfl)
    hread ⟨rfl, hLit, rfl, rfl⟩ hroom
  obtain ⟨out, hrun, _, _, ys, hys, hpost⟩ := wp_total_iff.mp hw
  change μ.pos = 0 at hpos
  have htape : τ.shift μ.pos = τ := by
    funext i j
    rw [Tape.shift_apply, hpos, Nat.zero_add]
  rw [htape] at hpost
  change out.readBlocks [(2, 0), (3, 0)] [2 * (d 0 * d 0), d 0] = some ys at hys
  obtain ⟨z, w, us, ds, -, -, -, rfl⟩ := Mem.readBlocks_two hys
  obtain ⟨rfl, rfl⟩ : us = _ ∧ ds = _ := hpost
  have he : eval I τ bisectionProgram.body (Program.environment (b := 4) d) μ = some out := by
    rw [Program.environment_eq_slots]
    have hd : List.ofFn d = [d 0, d 1, d 2] := by
      simp [List.ofFn_succ]
    rw [hd]
    exact hrun
  have ht : bisectionProgram.wellTyped (Dense.resources matrixWork matrixWorkspace) P.formats =
      true := wellTyped_bisectionProgram _ _
  unfold bisectionWithRadius
  change Option.bind (Ops.run bisectionProgram I (Dense.resources matrixWork matrixWorkspace)
    P.formats τ d μ) (readBisection (d 0)) = _
  rw [Ops.run, if_pos ⟨ht, hlen⟩, he]
  change readBisection (d 0) out = _
  let F := tapeMachine M id mm qr (d 0) 0 τ
  let result := eigh F (d 2) (d 1) B R eps beta
    (eighSlotTree F (d 0) (d 2) R beta 0 0 (EighNode.mk (d 0) B R eps (d 1)))
  exact readBisection_of_report result hys

end NLAlib.SpectralBisection
