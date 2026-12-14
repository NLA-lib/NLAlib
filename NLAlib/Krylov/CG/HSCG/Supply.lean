/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Basic.FullGrade
public import NLAlib.Krylov.CG.HSCG.Certification

/-!
# The fixed-horizon CG certificates with their supply discharged

`NLAlib.Krylov.CG.HSCG.Certification` states its certificates for an arbitrary size domain and
takes as a hypothesis that every size of the domain carries an admissible input,
`supply : ∀ d, domain d → ∃ x, accepts d x` with
`accepts d x = x.1.PosDef ∧ d 1 ≤ krylovGrade x.1 x.2`. This file discharges that hypothesis for
the natural domain $d_1 \le d_0$ — horizon at most the order — with the full-grade system of
`NLAlib.Krylov.Basic.FullGrade`: the diagonal matrix with entries `1, 2, …, n` and the all-ones
right-hand side, whose grade is exactly `n`.

The empty system is the admitted witness (`d = ![0, 0]`, `n = k = 0`): the `n = 0` case is
exercised by the domain's own inhabitance proof, and `accepts_zero` states it directly.

## Main definitions

* `NLAlib.Krylov.CG.fullGradeDomain`: the size domain $d_1 \le d_0$.
* `NLAlib.Krylov.CG.HSCG.countedAlgorithmFullGradeDomain`: the canonical counted certificate,
  instantiated at that domain.

## Main results

* `NLAlib.Krylov.CG.HSCG.accepts_fullGrade`: the full-grade system is admitted.
* `NLAlib.Krylov.CG.HSCG.fullGradeDomain_supply`: every size of the domain carries an admissible
  input — the `supply` argument of the certificate.
* `NLAlib.Krylov.CG.HSCG.cg_checked_of_fullGradeDomain`: the evaluator-level statement of
  `NLAlib.Krylov.CG.HSCG.Certification.cg_checked` with no supply hypothesis.
-/

@[expose] public section

namespace NLAlib.Krylov.CG.HSCG

open Ops
open scoped Matrix

/-- The full-grade system is admitted for every size whose horizon is at most its order:
`accepts d (fullGradeMatrix (d 0), fullGradeRhs (d 0))`, i.e. it is positive definite with
`d 1 ≤ krylovGrade … = d 0`. -/
theorem accepts_fullGrade (d : Fin 2 → ℕ) (hd : fullGradeDomain d) :
    Certification.accepts d (fullGradeMatrix (d 0), fullGradeRhs (d 0)) :=
  ⟨fullGradeMatrix_posDef (d 0), by
    rw [krylovGrade_fullGradeMatrix]
    exact hd⟩

/-- The empty system is admitted: `n = k = 0`, the case in which the Krylov grade is `0`. -/
theorem accepts_zero : Certification.accepts ![0, 0] (fullGradeMatrix 0, fullGradeRhs 0) :=
  accepts_fullGrade ![0, 0] (by simp [fullGradeDomain])

/-- As a nonempty example, the system of order and horizon one is admitted. -/
theorem accepts_one : Certification.accepts ![1, 1] (fullGradeMatrix 1, fullGradeRhs 1) :=
  accepts_fullGrade ![1, 1] (by simp [fullGradeDomain])

/-- The supply of the fixed-horizon certificate, discharged on $d_1 \le d_0$: every size of
the domain carries an admissible input. -/
theorem fullGradeDomain_supply : ∀ d, fullGradeDomain d →
    ∃ x : Matrix (Fin (d 0)) (Fin (d 0)) ℝ × (Fin (d 0) → ℝ), Certification.accepts d x :=
  fun d hd => by
    obtain ⟨A, b, h⟩ := (fullGradeDomain_iff_exists_posDef d).mp hd
    exact ⟨(A, b), h⟩

/-- The counted CG certificate at the domain $d_1 \le d_0$, with the supply discharged rather
than assumed: `Certification.countedAlgorithm` at `fullGradeDomain`. -/
noncomputable def countedAlgorithmFullGradeDomain :
    Algorithm (Certification.unitModel fullGradeDomain fullGradeDomain_admitted
        fullGradeDomain_supply)
      (Certification.countedSpecification fullGradeDomain fullGradeDomain_admitted
        fullGradeDomain_supply) :=
  Certification.countedAlgorithm fullGradeDomain fullGradeDomain_admitted fullGradeDomain_supply

/-- What the certificate states on $d_1 \le d_0$, with no supply hypothesis: for every positive
definite matrix of order `d 0` and right-hand side with grade at least the horizon, the counted run
uses at most $6n + 127k + 92$ work units, counting each vector operation and each product
as one. It leaves the CG iterate, residual and direction after $k$ steps from the zero iterate.
This specializes `Certification.cg_checked` by discharging its supply assumption. -/
theorem cg_checked_of_fullGradeDomain (d : Fin 2 → ℕ) (hd : fullGradeDomain d)
    (A : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) (rhs : Fin (d 0) → ℝ) (hA : A.PosDef)
    (hrhs : d 1 ≤ krylovGrade A rhs) :
    (Certification.countedAlgorithm fullGradeDomain fullGradeDomain_admitted
        fullGradeDomain_supply).ExecutionResult d
      ((Certification.inputs fullGradeDomain fullGradeDomain_admitted
        fullGradeDomain_supply).input d (A, rhs) ⟨hA, hrhs⟩) (fun _ st =>
        (Certification.unitModel fullGradeDomain fullGradeDomain_admitted
          fullGradeDomain_supply).resources.work st.cost ≤
          6 * d 0 + 127 * d 1 + 92 ∧
        (Certification.inputs fullGradeDomain fullGradeDomain_admitted
          fullGradeDomain_supply).bytes d + st.peak ≤
          (Certification.countedSpecification fullGradeDomain fullGradeDomain_admitted
            fullGradeDomain_supply).memory d ∧
        ∃ x r p : Fin (d 0) → ℝ, st.mem.Holds (Codec.vector (d 0)) 1 x ∧
          st.mem.Holds (Codec.vector (d 0)) 2 r ∧ st.mem.Holds (Codec.vector (d 0)) 3 p ∧
          cgState A rhs 0 (d 1) = ⟨x, r, p⟩) :=
  Certification.cg_checked fullGradeDomain fullGradeDomain_admitted fullGradeDomain_supply d hd
    A rhs hA hrhs

end NLAlib.Krylov.CG.HSCG
