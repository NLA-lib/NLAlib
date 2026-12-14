# Full-grade positive definite systems for CG and PCG

## 1. The gap

`NLAlib.Krylov.CG.HSCG.Certification` and `NLAlib.Krylov.CG.HSPCG.Certification` build a
canonical `Ops.Algorithm` certificate whose `Domain.inhabited` field is the hypothesis

    supply : ∀ d, domain d → ∃ x, accepts d x
    accepts (HSCG)  d x = x.1.PosDef ∧ d 1 ≤ krylovGrade x.1 x.2
    accepts (HSPCG) d x = x.1.PosDef ∧ x.2.1.PosDef ∧ d 1 ≤ krylovGrade (x.2.1 * x.1) (x.2.1 *ᵥ x.2.2)

For every order `n` the same explicit positive definite system has grade `n` and
witnesses admission at every horizon `k ≤ n`.

## 2. Construction

    fullGradeMatrix n = diagonal (fun i : Fin n => (i : ℝ) + 1)      -- entries 1, 2, …, n
    fullGradeRhs    n = fun _ => 1

* `PosDef`: `Matrix.PosDef.diagonal` (Mathlib), entries strictly positive.
* The Krylov matrix is Mathlib's Vandermonde matrix at the distinct nodes `i + 1`:
  `krylovMatrix = Matrix.vandermonde (fun i => (i:ℝ)+1)` (`krylovMatrix_diagonal` of
  `NLAlib.Krylov.Basic.KrylovVandermonde`, with `g ≡ 1`), so its determinant is the Vandermonde
  determinant of distinct nodes and `IsUnit (K.det)`.
* `IsUnit K.det → Matrix.IsUnit K → Injective K.mulVec`
  (`Matrix.isUnit_iff_isUnit_det`, `Matrix.mulVec_injective_iff_isUnit`) and
  `krylovMatrix_mulVec_injective_iff` (`NLAlib.Krylov.Basic.Grade`) turns that into
  `n ≤ krylovGrade A b`; `krylovGrade_le_card` gives the reverse inequality, so the grade is
  exactly `n`.

The route reuses `isUnit_det_mul_krylovMatrix` (`KrylovVandermonde.lean:82`) with `Y = 1`,
`d = i + 1` — it is the `Y = 1` case of that theorem, and the file records the Vandermonde
identity separately so the dependency is visible.

This construction includes the empty system. Its Vandermonde determinant is one.

## 3. Discharge for the two certificates

Both certificates use the shared domain in `NLAlib/Krylov/Basic/FullGrade.lean`.

* `fullGradeDomain d := d 1 ≤ d 0` — the size/horizon domain "horizon at most the order".
* `fullGradeDomain_admitted : ∃ d, fullGradeDomain d` — witness `d = ![0, 0]`, i.e. the **empty**
  system, `n = k = 0`: the `n = 0` case is exercised, not just discussed.
* `fullGradeDomain_iff_exists_posDef` proves maximality. No Krylov grade exceeds the order.

The CG application in `NLAlib/Krylov/CG/HSCG/Supply.lean` provides these results.

* `accepts_fullGrade : accepts d (fullGradeMatrix (d 0), fullGradeRhs (d 0))` for `d 1 ≤ d 0`.
* `fullGradeDomain_supply : ∀ d, fullGradeDomain d → ∃ x, accepts d x`.
* `countedAlgorithmFullGradeDomain` — the canonical counted CG certificate on this domain.
* `cg_checked_of_fullGradeDomain` — the evaluator-level statement (same conclusion as
  `Certification.cg_checked`) with `d 1 ≤ d 0` in place of `supply`.

`NLAlib/Krylov/CG/HSPCG/Supply.lean` does the same for PCG with the **identity preconditioner**
`P = 1` (`Matrix.PosDef.one`; `1 * A = A`, `1 *ᵥ b = b`, so the preconditioned grade is the
plain grade).
