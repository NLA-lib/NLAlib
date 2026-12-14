/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.OracleLate

/-!
# Arithmetic and workspace for low-rank factors

The static count charges two operations per dense multiply-accumulate and one per
scalar multiplication or division. Thin SVD has a user-supplied price. Copies, tests,
constants and batched calls are outside this local arithmetic count. Workspace counts
explicit scratch cells only, excluding inputs, outputs and kernel-private storage.

## Main results

* `NLAlib.LowRank.Oracle.factor_resources` gives the shared work and scratch formulas.
* `NLAlib.LowRank.Oracle.compress_resources` accounts for local truncation.
-/

@[expose] public section

namespace NLAlib.LowRank.Oracle

open Ops Ops.RealKernels
open scoped Matrix

local notation "Op" => DenseSpectralOracleOp
local notation "Counts" => Count Op CmpTst

/-- Dense product charge, including the accumulation into zero. -/
def gemmWork (a b c : ℕ) := 2 * a * b * c

/-- Local arithmetic price for the primitives used by these routines. -/
def arithmeticPrice (sv : ℕ → ℕ → ℕ) : Op ⊕ CmpTst → List ℕ → ℕ
  | .inl (.inl (.inr .svd)), [a, b] => sv a b
  | .inl (.inl (.inl (.inl (.inr .mul)))), [a, b, c] => gemmWork a b c
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl .mul)))))), [] => 1
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl .div)))))), [] => 1
  | _, _ => 0

/-- Add up local arithmetic in a static call count. -/
noncomputable def localWork (sv : ℕ → ℕ → ℕ) : Counts →+ ℕ :=
  Count.lift (arithmeticPrice sv)

variable (sv : ℕ → ℕ → ℕ)

private theorem price_one (o : Op) (ds : List ℕ) :
    localWork sv (Count.one o ds) = arithmeticPrice sv (.inl o) ds := by
  simp [localWork, Count.one, Count.lift_single]

private theorem price_test (q : CmpTst) (ds : List ℕ) :
    localWork sv (Count.test q ds) = 0 := by
  simp [localWork, Count.test, Count.lift_single, arithmeticPrice]

private theorem price_guard (l : ℕ) :
    localWork sv ((l • Count.one (Has.inj (ScalarOp.lit 0) : Op) []) ⊔
      (l • Count.one (Has.inj ScalarOp.div : Op) [])) = l := by
  let x : Counts := Count.one (Has.inj (ScalarOp.lit 0)) []
  let y : Counts := Count.one (Has.inj ScalarOp.div) []
  have eq : (l • x) ⊔ (l • y) = l • x + l • y := by
    classical
    ext i
    simp only [Finsupp.sup_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      x, y, Count.one, Finsupp.single_apply]
    split_ifs with h h'
    · exact False.elim (by cases h.trans h'.symm)
    all_goals simp
  rw [eq, map_add, map_nsmul, map_nsmul]
  simp [x, y, price_one, Has.inj, arithmeticPrice]

/-- Arithmetic of the guarded inverse of a rectangular cross sketch. -/
def inverseWork (a b : ℕ) :=
  sv a b + min a b * b + gemmWork b (min a b) a

/-- Scratch cells in the guarded inverse. -/
def inverseSpace (a b : ℕ) :=
  a * min a b + min a b + b * min a b + a * min a b + b * min a b

/-- Arithmetic of the products and inverse that form the factors. -/
def factorWork (m l p : ℕ) :=
  gemmWork p m l + inverseWork sv p l + gemmWork m l p

/-- The transpose, cross product, inverse and nested scratch. -/
def factorSpace (m l p : ℕ) := m * p + p * l + l * p + inverseSpace p l

/-- The pseudoinverse charges at most one division per retained right-frame entry. -/
theorem pseudoinverse_resources (a b i j : ℕ) :
    localWork sv (stmtCost pseudoinverse.body [a, b, i, j]) = inverseWork sv a b ∧
    stmtPeak (fun _ _ => 0) pseudoinverse.body [a, b, i, j] = inverseSpace a b := by
  simp [pseudoinverse, transpose, stmtCost, stmtPeak, useCost, testCost, IExp.evalList,
    IExp.eval, clip, Finset.sum_const, price_guard, price_one, price_test, inverseWork,
    inverseSpace, add_assoc]
  simp [Has.inj, arithmeticPrice]

/-- Static work and scratch for direct factor formation. -/
theorem factor_resources (m n l p i j k b : ℕ) :
    localWork sv (stmtCost factor.body [m, n, l, p, i, j, k, b]) = factorWork sv m l p ∧
    stmtPeak (fun _ _ => 0) factor.body [m, n, l, p, i, j, k, b] = factorSpace m l p := by
  simp [factor, transpose, stmtCost, stmtPeak, useCost, IExp.evalList, IExp.eval,
    Finset.sum_const, price_one, factorWork, factorSpace, add_assoc,
    (pseudoinverse_resources sv p l 0 0).1, (pseudoinverse_resources sv p l 0 0).2]
  simp [Has.inj, arithmeticPrice]

/-- Work of a small-core SVD, weighting and lifting. -/
def liftWork (m d n k : ℕ) :=
  let r := min k (min d n)
  sv d n + gemmWork d n r + gemmWork m d r

/-- Storage for the small SVD and weighted left frame. -/
def liftSpace (d n k : ℕ) :=
  let t := min d n
  d * t + t + n * t + d * min k t

/-- Lifting costs two products after the SVD. -/
theorem liftFactors_resources (m d n k : ℕ) :
    localWork sv (stmtCost liftFactors.body [m, d, n, k, 0, 0, 0]) = liftWork sv m d n k ∧
    stmtPeak (fun _ _ => 0) liftFactors.body [m, d, n, k, 0, 0, 0] = liftSpace d n k := by
  simp [liftFactors, transpose, stmtCost, stmtPeak, useCost, IExp.evalList, IExp.eval,
    Finset.sum_const, price_one, liftWork, liftSpace, add_assoc, clip, Has.inj, arithmeticPrice]

/-- Work of late truncation without forming the target. -/
def compressWork (m n p k : ℕ) :=
  let d := min m p
  sv m p + gemmWork d m p + gemmWork d p n + liftWork sv m d n k

/-- Explicit scratch while compressing the pair. -/
def compressSpace (m n p k : ℕ) :=
  let d := min m p
  m * d + d + p * d + m * d + d * p + d * n + liftSpace d n k

/-- Arithmetic and scratch cells for compression in left-frame coordinates. -/
theorem compress_resources (m n p k : ℕ) :
    localWork sv (stmtCost compress.body [m, n, p, k, 0, 0]) = compressWork sv m n p k ∧
    stmtPeak (fun _ _ => 0) compress.body [m, n, p, k, 0, 0] = compressSpace m n p k := by
  simp [compress, transpose, stmtCost, stmtPeak, useCost, IExp.evalList, IExp.eval,
    Finset.sum_const, price_one, compressWork, compressSpace, add_assoc, clip,
    Has.inj, arithmeticPrice, (liftFactors_resources sv m (min m p) n k).1,
    (liftFactors_resources sv m (min m p) n k).2]

/-- Work for truncating the forward sketch at the start of generalized Nyström. -/
def sketchWork (m l k : ℕ) :=
  let r := min k (min m l)
  sv m l + r * m + gemmWork m r l

/-- Temporary storage for early sketch truncation. -/
def sketchSpace (m l k : ℕ) :=
  let d := min m l
  m * d + d + l * d + l * min k d + m * min k d

/-- Work and storage for the forward sketch truncation kernel. -/
theorem truncate_resources (m l k : ℕ) :
    localWork sv (stmtCost truncate.body [m, l, k, 0, 0]) = sketchWork sv m l k ∧
    stmtPeak (fun _ _ => 0) truncate.body [m, l, k, 0, 0] = sketchSpace m l k := by
  simp [truncate, transpose, stmtCost, stmtPeak, useCost, IExp.evalList, IExp.eval,
    Finset.sum_const, price_one, sketchWork, sketchSpace, add_assoc, clip, Has.inj,
        arithmeticPrice]

/-- Optional materialization costs one product and no explicit scratch. -/
theorem materializeFactors_resources (m n p : ℕ) :
    localWork sv (stmtCost materializeFactors.body [m, n, p, 0, 0]) = gemmWork m p n ∧
    stmtPeak (fun _ _ => 0) materializeFactors.body [m, n, p, 0, 0] = 0 := by
  simp [materializeFactors, stmtCost, stmtPeak, useCost, IExp.evalList, IExp.eval,
    price_one, Has.inj, arithmeticPrice]

/-! ### Algorithm budgets -/

/-- Static local operations and peak explicit scratch in `generalizedNystromFactors`. -/
theorem generalizedNystromFactors_resources (m n l p : ℕ) :
    localWork sv (stmtCost generalizedNystromFactors.body [m, n, l, p, 0, 0, 0]) =
      factorWork sv m l p ∧
    stmtPeak (fun _ _ => 0) generalizedNystromFactors.body [m, n, l, p, 0, 0, 0] =
      m * l + n * p + factorSpace m l p := by
  have hn := factor_resources sv m n l p 0 0 0 0
  simp [generalizedNystromFactors, batchedGeneralizedNystrom, stmtCost, stmtPeak,
        IExp.evalList, IExp.eval, useCost, price_one, Has.inj, arithmeticPrice, add_assoc,
        hn.1, hn.2]

/-- Static local operations and peak explicit scratch in `rsvdFactors`. -/
theorem rsvdFactors_resources (m n l : ℕ) :
    localWork sv (stmtCost rsvdFactors.body [m, n, l, 0, 0]) =
      factorWork sv m l l ∧
    stmtPeak (fun _ _ => 0) rsvdFactors.body [m, n, l, 0, 0] =
      m * l + n * l + factorSpace m l l := by
  have hn := factor_resources sv m n l l 0 0 0 0
  simp [rsvdFactors, batchedRSVD, stmtCost, stmtPeak, IExp.evalList, IExp.eval, useCost,
        price_one, Has.inj, arithmeticPrice, add_assoc, hn.1, hn.2]

/-- Static local operations and peak explicit scratch in `nystromFactors`. -/
theorem nystromFactors_resources (n l : ℕ) :
    localWork sv (stmtCost nystromFactors.body [n, l, 0, 0]) =
      factorWork sv n l l ∧
    stmtPeak (fun _ _ => 0) nystromFactors.body [n, l, 0, 0] =
      n * l + factorSpace n l l := by
  have hn := factor_resources sv n n l l 0 0 0 0
  simp [nystromFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, useCost, price_one,
        Has.inj, arithmeticPrice, hn.1, hn.2]

/-- Static local operations and peak explicit scratch in `rsiFactors`. -/
theorem rsiFactors_resources (m n l q : ℕ) :
    localWork sv (stmtCost rsiFactors.body [m, n, l, q, 0, 0]) =
      factorWork sv m l l ∧
    stmtPeak (fun _ _ => 0) rsiFactors.body [m, n, l, q, 0, 0] =
      n * l + m * l + (m * l + n * l) + factorSpace m l l := by
  have hn := rsvdFactors_resources sv m n l
  simp [rsiFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, useCost, price_one,
        Has.inj, arithmeticPrice, Finset.sum_const, add_assoc, hn.1, hn.2]

/-- Static local operations and peak explicit scratch in `nystromSIFactors`. -/
theorem nystromSIFactors_resources (n l q : ℕ) :
    localWork sv (stmtCost nystromSIFactors.body [n, l, q, 0, 0]) =
      factorWork sv n l l ∧
    stmtPeak (fun _ _ => 0) nystromSIFactors.body [n, l, q, 0, 0] =
      n * l + n * l + factorSpace n l l := by
  have hn := nystromFactors_resources sv n l
  simp [nystromSIFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, useCost, price_one,
        Has.inj, arithmeticPrice, Finset.sum_const, add_assoc, hn.1, hn.2]

/-- Static local operations and peak explicit scratch in `nystromBKIFactors`. -/
theorem nystromBKIFactors_resources (n l q : ℕ) :
    localWork sv (stmtCost nystromBKIFactors.body [n, l, q, 0, 0]) =
      factorWork sv n (q * l) (q * l) ∧
    stmtPeak (fun _ _ => 0) nystromBKIFactors.body [n, l, q, 0, 0] =
      (q + 1) * n * l + factorSpace n (q * l) (q * l) := by
  have hn := factor_resources sv n n (q * l) (q * l) (n * l) 0 (n * l) 0
  simp [nystromBKIFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, useCost, price_one,
        Has.inj, arithmeticPrice, Finset.sum_const, hn.1, hn.2]

/-- Combined width after the shared and extra Krylov levels. -/
abbrev sumWidth (l p r d : ℕ) := r * (p + l) + d * l

/-- Static local operations and peak explicit scratch in `rbkiSumFactors`. -/
theorem rbkiSumFactors_resources (m n l p r d : ℕ) :
    localWork sv (stmtCost rbkiSumFactors.body [m, n, l, p, r, d, 0, 0, 0]) =
      factorWork sv m (sumWidth l p r d) (sumWidth l p r d) ∧
    stmtPeak (fun _ _ => 0) rbkiSumFactors.body [m, n, l, p, r, d, 0, 0, 0] =
      n * ((r + 1) * (p + l) + d * l) + m * (sumWidth l p r d) +
        factorSpace m (sumWidth l p r d) (sumWidth l p r d) := by
  have hn := factor_resources sv m n (r * (p + l) + d * l) (r * (p + l) + d * l) 0 0 ((p +
        l) * n) 0
  simp [rbkiSumFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, useCost, price_one,
        Has.inj, arithmeticPrice, Finset.sum_const, sumWidth, add_assoc, hn.1, hn.2]

/-- Static local operations and peak explicit scratch in `rbkiFactors`. -/
theorem rbkiFactors_resources (m n l q : ℕ) :
    localWork sv (stmtCost rbkiFactors.body [m, n, l, q, 0, 0]) =
      factorWork sv m (q * l) (q * l) ∧
    stmtPeak (fun _ _ => 0) rbkiFactors.body [m, n, l, q, 0, 0] =
      n * (l + q * l) + m * (q * l) + factorSpace m (q * l) (q * l) := by
  have hn := rbkiSumFactors_resources sv m n l 0 0 q
  simp [rbkiFactors, sumWidth, stmtCost, stmtPeak, IExp.evalList, IExp.eval, add_assoc, hn.1, hn.2]

/-- Static local operations and peak explicit scratch in `earlyGNFactors`. -/
theorem earlyGNFactors_resources (m n l p k : ℕ) :
    localWork sv (stmtCost earlyGNFactors.body [m, n, l, p, k, 0, 0, 0]) =
      sketchWork sv m l k + factorWork sv m l p ∧
    stmtPeak (fun _ _ => 0) earlyGNFactors.body [m, n, l, p, k, 0, 0, 0] =
      m * l + n * p + m * l + max (sketchSpace m l k) (factorSpace m l p) := by
  have hn := factor_resources sv m n l p 0 0 0 0
  have ht := truncate_resources sv m l k
  simp [earlyGNFactors, batchedGeneralizedNystrom, stmtCost, stmtPeak, IExp.evalList,
        IExp.eval, useCost, price_one, Has.inj, arithmeticPrice, ht.1, ht.2, add_assoc, hn.1,
        hn.2]

/-- Static local operations and peak explicit scratch in `earlyRSVDFactors`. -/
theorem earlyRSVDFactors_resources (m n l k : ℕ) :
    localWork sv (stmtCost earlyRSVDFactors.body [m, n, l, k, 0, 0]) =
      sv m l + gemmWork m l (min k (min m l)) +
        factorWork sv m (min k (min m l)) (min k (min m l)) ∧
    stmtPeak (fun _ _ => 0) earlyRSVDFactors.body [m, n, l, k, 0, 0] =
      m * l + m * min m l + min m l + l * min m l + m * (min k (min m l)) +
        n * (min k (min m l)) + factorSpace m (min k (min m l)) (min k (min m l)) := by
  have hn := factor_resources sv m n (min k (min m l)) (min k (min m l)) 0 0 0 0
  simp [earlyRSVDFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, useCost, price_one,
        Has.inj, arithmeticPrice, clip, add_assoc, hn.1, hn.2]

/-! ### Compression budgets -/

/-- The two stages share scratch beyond the temporary pair of factors. -/
theorem lateGNFactors_resources (m n l p k : ℕ) :
    localWork sv (stmtCost lateGNFactors.body [m, n, l, p, k, 0, 0, 0]) =
      localWork sv (stmtCost generalizedNystromFactors.body [m, n, l, p, 0, 0, 0]) +
        compressWork sv m n p k ∧
    stmtPeak (fun _ _ => 0) lateGNFactors.body [m, n, l, p, k, 0, 0, 0] =
      m * p + p * n +
        max (stmtPeak (fun _ _ => 0) generalizedNystromFactors.body [m, n, l, p, 0, 0, 0])
          (compressSpace m n p k) := by
  have hc := compress_resources sv m n p k
  simp [lateGNFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, hc.1, hc.2]

/-- The two stages share scratch beyond the temporary pair of factors. -/
theorem lateRSVDFactors_resources (m n l k : ℕ) :
    localWork sv (stmtCost lateRSVDFactors.body [m, n, l, k, 0, 0]) =
      localWork sv (stmtCost rsvdFactors.body [m, n, l, 0, 0]) +
        compressWork sv m n l k ∧
    stmtPeak (fun _ _ => 0) lateRSVDFactors.body [m, n, l, k, 0, 0] =
      m * l + l * n +
        max (stmtPeak (fun _ _ => 0) rsvdFactors.body [m, n, l, 0, 0])
          (compressSpace m n l k) := by
  have hc := compress_resources sv m n l k
  simp [lateRSVDFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, hc.1, hc.2]

/-- The two stages share scratch beyond the temporary pair of factors. -/
theorem lateNystromFactors_resources (n l k : ℕ) :
    localWork sv (stmtCost lateNystromFactors.body [n, l, k, 0, 0]) =
      localWork sv (stmtCost nystromFactors.body [n, l, 0, 0]) +
        compressWork sv n n l k ∧
    stmtPeak (fun _ _ => 0) lateNystromFactors.body [n, l, k, 0, 0] =
      n * l + l * n +
        max (stmtPeak (fun _ _ => 0) nystromFactors.body [n, l, 0, 0])
          (compressSpace n n l k) := by
  have hc := compress_resources sv n n l k
  simp [lateNystromFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, hc.1, hc.2]

/-- The two stages share scratch beyond the temporary pair of factors. -/
theorem lateRSIFactors_resources (m n l q k : ℕ) :
    localWork sv (stmtCost lateRSIFactors.body [m, n, l, q, k, 0, 0]) =
      localWork sv (stmtCost rsiFactors.body [m, n, l, q, 0, 0]) +
        compressWork sv m n l k ∧
    stmtPeak (fun _ _ => 0) lateRSIFactors.body [m, n, l, q, k, 0, 0] =
      m * l + l * n +
        max (stmtPeak (fun _ _ => 0) rsiFactors.body [m, n, l, q, 0, 0])
          (compressSpace m n l k) := by
  have hc := compress_resources sv m n l k
  simp [lateRSIFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, hc.1, hc.2]

/-- The two stages share scratch beyond the temporary pair of factors. -/
theorem lateNystromSIFactors_resources (n l q k : ℕ) :
    localWork sv (stmtCost lateNystromSIFactors.body [n, l, q, k, 0, 0]) =
      localWork sv (stmtCost nystromSIFactors.body [n, l, q, 0, 0]) +
        compressWork sv n n l k ∧
    stmtPeak (fun _ _ => 0) lateNystromSIFactors.body [n, l, q, k, 0, 0] =
      n * l + l * n +
        max (stmtPeak (fun _ _ => 0) nystromSIFactors.body [n, l, q, 0, 0])
          (compressSpace n n l k) := by
  have hc := compress_resources sv n n l k
  simp [lateNystromSIFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, hc.1, hc.2]

/-- The two stages share scratch beyond the temporary pair of factors. -/
theorem lateNystromBKIFactors_resources (n l q k : ℕ) :
    localWork sv (stmtCost lateNystromBKIFactors.body [n, l, q, k, 0, 0]) =
      localWork sv (stmtCost nystromBKIFactors.body [n, l, q, 0, 0]) +
        compressWork sv n n (q * l) k ∧
    stmtPeak (fun _ _ => 0) lateNystromBKIFactors.body [n, l, q, k, 0, 0] =
      n * (q * l) + (q * l) * n +
        max (stmtPeak (fun _ _ => 0) nystromBKIFactors.body [n, l, q, 0, 0])
          (compressSpace n n (q * l) k) := by
  have hc := compress_resources sv n n (q * l) k
  simp [lateNystromBKIFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, hc.1, hc.2]

/-- The two stages share scratch beyond the temporary pair of factors. -/
theorem lateRBKIFactors_resources (m n l q k : ℕ) :
    localWork sv (stmtCost lateRBKIFactors.body [m, n, l, q, k, 0, 0]) =
      localWork sv (stmtCost rbkiFactors.body [m, n, l, q, 0, 0]) +
        compressWork sv m n (q * l) k ∧
    stmtPeak (fun _ _ => 0) lateRBKIFactors.body [m, n, l, q, k, 0, 0] =
      m * (q * l) + (q * l) * n +
        max (stmtPeak (fun _ _ => 0) rbkiFactors.body [m, n, l, q, 0, 0])
          (compressSpace m n (q * l) k) := by
  have hc := compress_resources sv m n (q * l) k
  simp [lateRBKIFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, hc.1, hc.2]

/-- The two stages share scratch beyond the temporary pair of factors. -/
theorem lateRBKISumFactors_resources (m n l p r d k : ℕ) :
    localWork sv (stmtCost lateRBKISumFactors.body [m, n, l, p, r, d, k, 0, 0, 0]) =
      localWork sv (stmtCost rbkiSumFactors.body [m, n, l, p, r, d, 0, 0, 0]) +
        compressWork sv m n (sumWidth l p r d) k ∧
    stmtPeak (fun _ _ => 0) lateRBKISumFactors.body [m, n, l, p, r, d, k, 0, 0, 0] =
      m * (sumWidth l p r d) + (sumWidth l p r d) * n +
        max (stmtPeak (fun _ _ => 0) rbkiSumFactors.body [m, n, l, p, r, d, 0, 0, 0])
          (compressSpace m n (sumWidth l p r d) k) := by
  have hc := compress_resources sv m n (sumWidth l p r d) k
  simp [lateRBKISumFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, sumWidth, hc.1, hc.2]

/-- The two stages share scratch beyond the temporary pair of factors. -/
theorem earlyLateRSVDFactors_resources (m n l j k : ℕ) :
    localWork sv (stmtCost earlyLateRSVDFactors.body [m, n, l, j, k, 0, 0]) =
      localWork sv (stmtCost earlyRSVDFactors.body [m, n, l, j, 0, 0]) +
        compressWork sv m n (min j (min m l)) k ∧
    stmtPeak (fun _ _ => 0) earlyLateRSVDFactors.body [m, n, l, j, k, 0, 0] =
      m * (min j (min m l)) + (min j (min m l)) * n +
        max (stmtPeak (fun _ _ => 0) earlyRSVDFactors.body [m, n, l, j, 0, 0])
          (compressSpace m n (min j (min m l)) k) := by
  have hc := compress_resources sv m n (min j (min m l)) k
  simp [earlyLateRSVDFactors, stmtCost, stmtPeak, IExp.evalList, IExp.eval, clip, hc.1, hc.2]

end NLAlib.LowRank.Oracle
