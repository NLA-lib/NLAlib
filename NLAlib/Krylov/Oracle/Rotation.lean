/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.VectorSteps

/-!
# Exact execution of a real Givens rotation

The computed norm is retained in the pivot slot. The two zero-pivot outputs
are exactly the identity rotation.

## Main results

* `NLAlib.Krylov.OracleSolvers.Registers.rotate_run` verifies the rotation.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers.Registers

open Ops Ops.RealKernels SpectralKernels

variable {L : Layout} {d : List ℕ} {f : File} {a b : ℝ}
  {I : Interp DenseSpectralOracleOp CmpTst ℝ}

/-- Coverage of the positive-pivot and zero-pivot branches. -/
theorem rotate_run (h : ExactLocal I) (x y c s r t : ℕ)
    (hx : lookup f x = some (.scalar a)) (hy : lookup f y = some (.scalar b))
    (dx : d[x]? = some 1) (dy : d[y]? = some 1) (dc : d[c]? = some 1)
    (ds : d[s]? = some 1) (dr : d[r]? = some 1) (dt : d[t]? = some 1)
    (nc : c ≠ 0) (ns : s ≠ 0) (nr : r ≠ 0) (nt : t ≠ 0)
    (xr : x ≠ r) (xt : x ≠ t) (yr : y ≠ r) (yt : y ≠ t) (yc : y ≠ c)
    (rt : r ≠ t) (rc : r ≠ c) :
    Runs I L d (Env.frame [] [L.ptr x, L.ptr y, L.ptr c, L.ptr s, L.ptr r, L.ptr t]) rotate f
      ((s, .scalar (givensCoeffs a b).2) :: (c, .scalar (givensCoeffs a b).1) ::
       (r, .scalar (pivot a b)) :: (r, .scalar (a * a + b * b)) ::
       (t, .scalar (b * b)) :: (r, .scalar (a * a)) :: f) := by
  unfold rotate
  refine Runs.seq (mul h x x r hx hx dx dx dr nr rfl rfl) ?_
  refine Runs.seq (mul h y y t (a := b) (b := b) (by simp [lookup, yr, hy])
    (by simp [lookup, yr, hy]) dy dy dt nt rfl rfl) ?_
  refine Runs.seq (plus h r t r (a := a * a) (b := b * b) (by simp [lookup, rt])
    (by simp [lookup]) dr dt dr nr rfl rfl) ?_
  refine Runs.seq (root h r r (a := a * a + b * b) (by simp [lookup]) dr dr nr rfl rfl) ?_
  rw [rotation_eq]
  refine branch h r (a := pivot a b) (by simp [lookup, pivot]) dr rfl ?_ ?_
  · intro hp
    rw [if_pos hp]
    refine Runs.seq (divide h x r c (a := a) (b := pivot a b)
      (by simp [lookup, xt, xr, hx]) (by simp [lookup, pivot]) dx dr dc nc rfl rfl) ?_
    exact divide h y r s (by simp [lookup, yr, yt, yc, hy])
      (by simp [lookup, rc, pivot]) dy dr ds ns rfl rfl
  · intro hn
    rw [if_neg hn]
    exact Runs.seq (one h c dc nc rfl) (zero h s ds ns rfl)

end NLAlib.Krylov.OracleSolvers.Registers
