/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Basic.FullGrade
public import NLAlib.Krylov.CG.HSPCG.Certification

/-!
# The fixed-horizon PCG certificates with their supply discharged

`NLAlib.Krylov.CG.HSPCG.Certification` states its certificates for an arbitrary size domain and
takes as a hypothesis that every size of the domain carries an admissible input,
`supply : ∀ d, domain d → ∃ x, accepts d x` with
`accepts d x = x.1.PosDef ∧ x.2.1.PosDef ∧
d 1 ≤ krylovGrade (x.2.1 * x.1) (x.2.1 *ᵥ x.2.2)`, the second matrix being the applied inverse
preconditioner. This file discharges that hypothesis for the domain $d_1 \le d_0$ with the
full-grade system of `NLAlib.Krylov.Basic.FullGrade` and the
identity preconditioner: `1 * A = A` and `1 *ᵥ b = b`, so the preconditioned grade is
the plain grade $n$ of the full-grade system.

The empty system is the admitted witness (`d = ![0, 0]`): the `n = 0` case is exercised by the
domain's own inhabitance proof, and `accepts_zero` states it directly.

## Main definitions

* `NLAlib.Krylov.CG.fullGradeDomain`: the size domain $d_1 \le d_0$.

## Main results

* `NLAlib.Krylov.CG.HSPCG.accepts_fullGrade`: the full-grade system with the identity
  preconditioner is admitted.
* `NLAlib.Krylov.CG.HSPCG.fullGradeDomain_supply`: the `supply` argument of the certificate.
* `NLAlib.Krylov.CG.HSPCG.algorithm_checked_of_fullGradeDomain`: the execution guarantee of
  `NLAlib.Krylov.CG.HSPCG.Certification.algorithm_checked` with no supply hypothesis.
-/

@[expose] public section

namespace NLAlib.Krylov.CG.HSPCG

open Ops
open scoped Matrix

/-- The full-grade system with the identity preconditioner is admitted: `A` is positive
definite, `1` is positive definite, and the preconditioned grade `krylovGrade (1 * A) (1 *ᵥ b)` is
$d_0 \ge d_1$. -/
theorem accepts_fullGrade (d : Fin 2 → ℕ) (hd : fullGradeDomain d) :
    Certification.accepts d
      (fullGradeMatrix (d 0), (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ), fullGradeRhs (d 0)) :=
  ⟨fullGradeMatrix_posDef (d 0), Matrix.PosDef.one, by
    rw [Matrix.one_mul, Matrix.one_mulVec, krylovGrade_fullGradeMatrix]
    exact hd⟩

/-- The empty system is admitted: `n = k = 0`, with the empty identity preconditioner. -/
theorem accepts_zero :
    Certification.accepts ![0, 0]
      (fullGradeMatrix 0, (1 : Matrix (Fin 0) (Fin 0) ℝ), fullGradeRhs 0) :=
  accepts_fullGrade ![0, 0] (by simp [fullGradeDomain])

/-- As a nonempty example, the system of order and horizon one
with the identity preconditioner is admitted. -/
theorem accepts_one :
    Certification.accepts ![1, 1]
      (fullGradeMatrix 1, (1 : Matrix (Fin 1) (Fin 1) ℝ), fullGradeRhs 1) :=
  accepts_fullGrade ![1, 1] (by simp [fullGradeDomain])

/-- The supply of the fixed-horizon PCG certificate, discharged on $d_1 \le d_0$: every size of
the domain carries an admissible system with an identity preconditioner. -/
theorem fullGradeDomain_supply : ∀ d, fullGradeDomain d →
    ∃ x : Certification.System d, Certification.accepts d x :=
  fun d hd => ⟨_, accepts_fullGrade d hd⟩

/-- The execution guarantee of the PCG certificate at the domain $d_1 \le d_0$, with the supply
discharged rather than assumed: `Certification.algorithm_checked` at `fullGradeDomain`. -/
theorem algorithm_checked_of_fullGradeDomain (cost : Standard.Costing)
    (aw ap sw sp : List ℕ → ℕ) :
    (Certification.inputs fullGradeDomain fullGradeDomain_admitted
        fullGradeDomain_supply).ExecutionGuarantees
      (Certification.algorithm fullGradeDomain fullGradeDomain_admitted fullGradeDomain_supply
        cost aw ap sw sp) :=
  Certification.algorithm_checked fullGradeDomain fullGradeDomain_admitted fullGradeDomain_supply
    cost aw ap sw sp

end NLAlib.Krylov.CG.HSPCG
