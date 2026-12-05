/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SolveCall
public import NLAlibTools.Fortran.SolveResidual

/-!
# Numerical contracts of the four DGETRS triangular call sites

The backend supplies an independent triangular residual law on an admissible pair of
operands. The numerical theorem requires admissibility only at the two executed calls.

## Main results

* `result_residual` bounds the residual of the array written by either source branch.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

variable {n r : Nat}

/-- The full triangular coefficient selected from the packed matrix and transposition flag. -/
def TriKind.factor (k : TriKind) (P : Rect n n) : Rect n n :=
  match k with
  | .lower => Solve.lower P
  | .upper => Solve.upper P
  | .upperTrans => (Solve.upper P).transpose
  | .lowerTrans => (Solve.lower P).transpose

/-- Actual matrix actions of the two DLASWP increments used by DGETRS. -/
def permute (σ : Equiv.Perm (Fin n)) (forward : Bool) (B : Rect n r) : Rect n r :=
  if forward then rows σ B else rows σ.symm B

/-- Each triangular call has its own coefficient and accuracy domain. The diagonal
precondition holds on successful LU factorization. The definition concerns the solution of
one triangular system on the passed factor and the current, possibly intermediate, RHS. -/
def TriangularContract (P : Rect n n) (η : TriKind → ℚ)
    (tri : TriKind → Rect n r → Rect n r) (dom : TriKind → Rect n r → Prop) : Prop :=
  ∀ k b, (∀ i, P i i ≠ 0) → dom k b → TriangularError (η k) (k.factor P) b (tri k b)

/-- Domain obligations on just the two executed triangular calls. Quick returns do no
arithmetic and impose no domain obligation. -/
def SolveRange (normal : Bool) (σ : Equiv.Perm (Fin n)) (tri : TriKind → Rect n r → Rect n r)
    (dom : TriKind → Rect n r → Prop) (B : Rect n r) : Prop :=
  if n = 0 ∨ r = 0 then True else
  if normal then dom .lower (rows σ B) ∧ dom .upper (tri .lower (rows σ B))
  else dom .upperTrans B ∧ dom .lowerTrans (tri .upperTrans B)

/-- Entrywise allowance in the original system, carrying the LU residual through the
solution, and each triangular error through the remaining factor. -/
def residualBudget (normal : Bool) (σ : Equiv.Perm (Fin n)) (P E : Rect n n)
    (η : TriKind → ℚ) (tri : TriKind → Rect n r → Rect n r) (B : Rect n r) : Rect n r :=
  if normal then
    let Y := tri .lower (rows σ B)
    rows σ.symm (solveBudget E (lower P) (upper P) (η .lower) (η .upper) Y (tri .upper Y))
  else
    let Y := tri .upperTrans B
    solveBudget E.transpose (upper P).transpose (lower P).transpose
      (η .upperTrans) (η .lowerTrans) Y (tri .lowerTrans Y)

/-- The magnitude of each returned-solution residual entry is bounded using the packed
factorization error and the separate triangular contracts. The two branches implement
ordinary solve and transposed solve on multiple RHS columns. -/
theorem result_residual {P A E : Rect n n} {B : Rect n r} {η : TriKind → ℚ}
    (normal : Bool) (σ : Equiv.Perm (Fin n)) {tri : TriKind → Rect n r → Rect n r}
    {dom : TriKind → Rect n r → Prop} (hD : ∀ i, P i i ≠ 0)
    (hA : ∀ i j, |A (σ i) j - (lower P * upper P) i j| ≤ E i j)
    (htri : TriangularContract P η tri dom) (hr : SolveRange normal σ tri dom B)
    (i : Fin n) (j : Fin r) :
    |B i j - ((if normal then A else A.transpose) * result normal tri (permute σ) B) i j| ≤
      residualBudget normal σ P E η tri B i j := by
  have hn : ¬(n = 0 ∨ r = 0) := by have := i.isLt; have := j.isLt; omega
  cases normal with
  | false =>
    simp only [SolveRange, hn, Bool.false_eq_true, ↓reduceIte] at hr
    simpa only [result, residualBudget, hn, Bool.false_eq_true, ↓reduceIte, permute] using
      transpose_residual σ hA (htri .upperTrans _ hD hr.1) (htri .lowerTrans _ hD hr.2) i j
  | true =>
    simp only [SolveRange, hn, ↓reduceIte] at hr
    simpa only [result, residualBudget, hn, ↓reduceIte, permute, rows] using
      forward_residual σ hA (htri .lower _ hD hr.1) (htri .upper _ hD hr.2) i j

end NLAlib.Fortran.Lu.Solve
