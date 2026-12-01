/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Lanczos.Reorth.Sweep
public import NLAlib.Ops.Catalog.Compare
public import NLAlib.Ops.Catalog.OrthRoutine

/-!
# Extension of a stored basis by column-wise two-pass classical Gram–Schmidt

The first implementation of the operation `NLAlib.Ops.OrthOp.extend`. Each column of the block is
reduced twice against the stored basis followed by the new columns already written, which form
one contiguous stored block; the coefficients of the two passes are added into the coefficient
block. The reduced column is dropped (a zero column and a zero diagonal coefficient are written)
when its computed norm is at most the threshold $\tau$ times the computed norm of the input
column, and it is divided by its computed norm otherwise. The threshold is a rational literal of
the implementation; at $\tau = 0$ the test is the exact zero guard.
Design: `docs/design/LowRank-BlockLanczos.md` §3.5.

The program calls `NLAlib.Krylov.Lanczos.Reorth.cgsPass`, which is why this file is in the
Krylov layer; its intended home is `NLAlib/Matrix/Factorizations/CGS2/`, next to the pure
lemmas, once the classical pass is moved to the matrix layer.

## LAPACK correspondence

This basis extension always executes two classical projection passes and adds their
coefficients. Its deflation decision compares the computed residual norm with the rounded
product of the rational threshold and computed original-column norm; equality drops the
column. This is not `GEQRF`'s Householder factorization or `GEQP3`'s column-pivoted QR, and its
threshold is not a LAPACK numerical-rank or status rule. The pure matrix-contract files do
not themselves implement this stored routine.
<https://raw.githubusercontent.com/Reference-LAPACK/lapack/v3.12.1/SRC/dgeqp3.f>

## Main definitions

* `NLAlib.CGS2.cgs2Extend`, `NLAlib.CGS2.cgs2ExtendRoutine`: the tree and the routine.
* `NLAlib.CGS2.cgs2ExtendColumnCount`, `NLAlib.CGS2.cgs2ExtendCount`: the operations of one
  column and of the block.
* `NLAlib.CGS2.cgs2ExtendPeak`: the workspace.

## Main results

* `NLAlib.CGS2.stmtCost_cgs2Extend`: the static count of the program.
* `NLAlib.CGS2.stmtPeak_cgs2Extend_le`: the static workspace of the program.
-/

@[expose] public section

namespace NLAlib.CGS2

open Ops Krylov.Lanczos.Reorth

variable {Op Tst : Type} [Has ScalarOp Op] [Has Blas1Op Op] [Has CmpTst Tst]

/-- **Column-wise two-pass classical Gram–Schmidt with threshold deflation**, at the dimensions
`[n, k, b]`. The stored basis `Q` has `k` columns of length `n`; the new block `Qn` is the `b`
columns stored directly after it, so that `Q` read with `k + c` columns is the basis followed by
the new columns before `c`. For each column `c` of the block `W`, in order: the norm of the
column is saved; the rows `k, …, k + b - 1` of column `c` of the coefficient block `C` are set
to zero; a first classical pass against the `k + c` stored columns writes its coefficients to
the rows before `k + c` of that column and a second pass writes its coefficients to scratch,
both reducing the column of `W` in place; the second coefficients are added to the first; the
norm of the reduced column is compared with the rounded product of the literal `τ` and the saved
norm. If it is at most that product the new column is set to zero, and otherwise the new column
is the reduced column divided by its norm, and the norm is the diagonal coefficient at row
`k + c`. The scratch is `k + b` coefficient cells and three scalar cells. -/
def cgs2Extend (τ : ℚ) : Stmt Op Tst := ops% [n, k, b] (Q, W) → (Qn, W, C) {
  let h ← alloc k + b;
  let t ← alloc 3;
  for c < b {
    call (Has.inj Blas1Op.nrm2) [n] (W[c * n]) → (t);
    for r < b {
      call (Has.inj (ScalarOp.lit 0)) [] () → (C[c * (k + b) + k + r])
    };
    run cgsPass [n, k + c] (Q, W[c * n], W[c * n], C[c * (k + b)]);
    run cgsPass [n, k + c] (Q, W[c * n], W[c * n], h);
    for r < k + c {
      call (Has.inj ScalarOp.add) [] (C[c * (k + b) + r], h[r]) → (C[c * (k + b) + r])
    };
    call (Has.inj Blas1Op.nrm2) [n] (W[c * n]) → (t[1]);
    call (Has.inj (ScalarOp.lit τ)) [] () → (t[2]);
    call (Has.inj ScalarOp.mul) [] (t[2], t) → (t[2]);
    if (Has.inj CmpTst.le) [] (t[1], t[2]) {
      for i < n {
        call (Has.inj (ScalarOp.lit 0)) [] () → (Qn[c * n + i])
      }
    } else {
      call (Has.inj Blas1Op.copy) [n] (W[c * n]) → (Qn[c * n]);
      call (Has.inj Blas1Op.scal) [n] (t[1], Qn[c * n]) → (Qn[c * n]);
      call (Has.inj ScalarOp.copy) [] (t[1]) → (C[c * (k + b) + k + c])
    }
  }
}

/-- The routine of the column-wise extension of an orthonormal basis by twice-applied classical
Gram–Schmidt with the deflation threshold `τ`: the tree with the interface of a basis extension
(`NLAlib.Ops.extendRoutine`), three dimensions `[n, k, b]`, the basis `Q` with the new columns
continuing it, the block `W` and the coefficients `C`.
This fixed two-pass CGS extension uses its own relative deflation threshold; it has no
GEQRF/GEQP3 storage or pivot correspondence. -/
def cgs2ExtendRoutine (τ : ℚ) : Routine Op Tst := extendRoutine (cgs2Extend τ)

/-- The operations of column `c` of a block extension at the dimensions `[n, k, b]`: two norms,
`b` zero literals, two classical passes against `k + c` columns, `k + c` additions, the
threshold literal, one multiplication, one comparison, and the larger of the two branches (`n`
zero literals, or a copy, a scaling and a scalar copy). -/
noncomputable def cgs2ExtendColumnCount (τ : ℚ) (n k b c : ℕ) : Count Op Tst :=
  Count.one (Has.inj Blas1Op.nrm2) [n] + b • Count.one (Has.inj (ScalarOp.lit 0)) [] +
    cgsPassCount n (k + c) + cgsPassCount n (k + c) +
    (k + c) • Count.one (Has.inj ScalarOp.add) [] + Count.one (Has.inj Blas1Op.nrm2) [n] +
    Count.one (Has.inj (ScalarOp.lit τ)) [] + Count.one (Has.inj ScalarOp.mul) [] +
    Count.test (Has.inj CmpTst.le) [] +
    (n • Count.one (Has.inj (ScalarOp.lit 0)) [] ⊔
      (Count.one (Has.inj Blas1Op.copy) [n] + Count.one (Has.inj Blas1Op.scal) [n] +
        Count.one (Has.inj ScalarOp.copy) []))

/-- The operations of a block extension at the dimensions `[n, k, b]`: the sum over the `b`
columns of the operations of each column. -/
noncomputable def cgs2ExtendCount (τ : ℚ) (n k b : ℕ) : Count Op Tst :=
  ∑ c ∈ Finset.range b, cgs2ExtendColumnCount τ n k b c

/-- The workspace of a block extension at the dimensions `[n, k, b]`: `k + b` coefficient cells,
three scalar cells, and the largest workspace of a called operation, the scalar cell of a
classical pass included. -/
def cgs2ExtendPeak (W : Op → List ℕ → ℕ) (τ : ℚ) (n k b : ℕ) : ℕ :=
  k + b + 3 + max (W (Has.inj Blas1Op.nrm2) [n]) (max (cgsPassPeak W n)
    (max (W (Has.inj (ScalarOp.lit 0)) []) (max (W (Has.inj ScalarOp.add) [])
      (max (W (Has.inj (ScalarOp.lit τ)) []) (max (W (Has.inj ScalarOp.mul) [])
        (max (W (Has.inj Blas1Op.copy) [n]) (max (W (Has.inj Blas1Op.scal) [n])
          (W (Has.inj ScalarOp.copy) []))))))))

/-- The static count of the block extension is the sum over its columns: every pass, every
coefficient addition and the larger branch of every deflation test are charged. -/
theorem stmtCost_cgs2Extend (τ : ℚ) (n k b q w q' w' c : ℕ) :
    stmtCost (cgs2Extend (Op := Op) (Tst := Tst) τ) [n, k, b, q, w, q', w', c] =
      cgs2ExtendCount τ n k b := by
  simp only [cgs2Extend, stmtCost, stmtCost_alloc, cgs2ExtendCount]
  refine Finset.sum_congr (by simp) fun c _ => ?_
  simp [useCost, testCost, stmtCost_cgsPass, cgs2ExtendColumnCount]
  simp only [add_assoc]

/-- The static workspace of the block extension: the coefficient scratch and the three scalar
cells are held throughout, and the calls borrow at most the largest primitive workspace. -/
theorem stmtPeak_cgs2Extend_le (W : Op → List ℕ → ℕ) (τ : ℚ) (n k b q w q' w' c : ℕ) :
    stmtPeak W (cgs2Extend (Op := Op) (Tst := Tst) τ) [n, k, b, q, w, q', w', c] ≤
      cgs2ExtendPeak W τ n k b := by
  simp only [cgs2Extend, Stmt.alloc, stmtPeak, cgs2ExtendPeak]
  rw [← add_assoc]
  refine Nat.add_le_add (by simp) (Finset.sup_le fun c _ => ?_)
  generalize hM : max (W (Has.inj Blas1Op.nrm2) [n]) _ = M
  have h1 : W (Has.inj Blas1Op.nrm2) [n] ≤ M := by rw [← hM]; simp
  have h2 (c o1 o2 o3 o4 : ℕ) : stmtPeak W (cgsPass (Op := Op) (Tst := Tst))
      [n, k + c, o1, o2, o3, o4] ≤ M := by
    refine (stmtPeak_cgsPass_le W n (k + c) o1 o2 o3 o4).trans ?_
    rw [← hM]; simp
  have h3 : W (Has.inj (ScalarOp.lit 0)) [] ≤ M := by rw [← hM]; simp
  have h4 : W (Has.inj ScalarOp.add) [] ≤ M := by rw [← hM]; simp
  have h5 : W (Has.inj (ScalarOp.lit τ)) [] ≤ M := by rw [← hM]; simp
  have h6 : W (Has.inj ScalarOp.mul) [] ≤ M := by rw [← hM]; simp
  have h7 : W (Has.inj Blas1Op.copy) [n] ≤ M := by rw [← hM]; simp
  have h8 : W (Has.inj Blas1Op.scal) [n] ≤ M := by rw [← hM]; simp
  have h9 : W (Has.inj ScalarOp.copy) [] ≤ M := by rw [← hM]; simp
  clear hM
  simp only [IExp.evalList, IExp.eval, List.map]
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

end NLAlib.CGS2
