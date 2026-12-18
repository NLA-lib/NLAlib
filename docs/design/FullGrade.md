# Full-grade positive definite systems for PCG

## 1. The gap

`NLAlib.Krylov.CG.HSPCG.Certification` builds a
canonical `Ops.Algorithm` certificate whose `Domain.inhabited` field is the hypothesis

    supply : ∀ d, domain d → ∃ x, accepts d x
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

## 3. PCG admission

The PCG certificate uses the domain in `NLAlib/Krylov/Basic/FullGrade.lean`.

* `fullGradeDomain d := d 1 ≤ d 0` — the size/horizon domain "horizon at most the order".
* `fullGradeDomain_admitted : ∃ d, fullGradeDomain d` — witness `d = ![0, 0]`, i.e. the **empty**
  system, `n = k = 0`: the `n = 0` case is exercised, not just discussed.
* `fullGradeDomain_iff_exists_posDef` proves maximality. No Krylov grade exceeds the order.

`NLAlib/Krylov/CG/HSPCG/Supply.lean` constructs the PCG witness with the **identity preconditioner**
`P = 1` (`Matrix.PosDef.one`; `1 * A = A`, `1 *ᵥ b = b`, so the preconditioned grade is the
plain grade).
