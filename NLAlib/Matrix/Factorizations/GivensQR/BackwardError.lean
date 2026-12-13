/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.GivensQR.Execution
public import NLAlib.Matrix.Factorizations.GivensQR.EliminationExecution
public import NLAlib.Matrix.Factorizations.GivensQR.Accuracy

/-!
# Backward stability of the scalar full Givens QR program

The native Ops routine returns a triangular factor of a perturbed input, with a unitary
basis close to the computed basis. Both errors use the same unitary. All norms are spectral.

## Main results

* `NLAlib.GivensQR.program_backward` gives the backward-error bound for rectangular QR.
-/
@[expose] public section
namespace NLAlib.GivensQR
open Ops RectangularGivensQR

/-- Full rectangular QR in adversarial relative arithmetic. At call dimension
$d=\max(m,n)$ the coefficient is $24d^2(1+24u)^{d^2}$, at most $48d^2$ when
$24d^2u\le 1/2$. The equation on memory specifies both outputs in write order. -/
theorem program_backward {O T : Type} [Has ScalarOp O] [Has CmpTst T]
    {M : Machine ℝ} {I : Interp O T ℝ} {u : ℝ} (model : StdModel u id M)
    (hu : 0 ≤ u) (small : u ≤ 1 / 100) (one : M.lit 1 = 1)
    (scalar : IsScalar M I) (compare : IsCmp id I) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (τ : Tape ℝ) (s : Mem ℝ) (a q r : ℕ × ℕ)
    (live : s.Live [a, q, r]) (input : HoldsMatrix a A s.store)
    (room : s.Room [q, r] [2 * (m * m), 2 * (n * m)]) :
    ∃ (Q : Matrix (Fin m) (Fin m) ℂ) (R : Matrix (Fin m) (Fin n) ℂ)
        (U : Matrix (Fin m) (Fin m) ℂ) (Δ : Matrix (Fin m) (Fin n) ℂ),
      eval I τ program (Env.frame [m, n] [a, q, r]) s =
        some ((s.updBlock q (matrixWords Q)).updBlock r (matrixWords R)) ∧
      IsUpperTrapezoidal R ∧ HasOrthonormalCols U ∧ A + Δ = U * R ∧
      specNorm (U - Q) ≤ errorCoefficient u (max m n) * u ∧
      specNorm Δ ≤ errorCoefficient u (max m n) * u * specNorm A := by
  let out := fold M ⟨1, A⟩
  have run := eval_of_eliminates scalar model.zero one (eliminates scalar compare model.zero)
    (τ := τ) A live input room
  obtain ⟨tri, U, unit, basis, residual⟩ := fold_backward model hu small A
  exact ⟨out.q, out.r, U, U * out.r - A, run, tri, unit, by abel, basis,
    (specNorm_sub_comm _ _).le.trans residual⟩

end NLAlib.GivensQR
