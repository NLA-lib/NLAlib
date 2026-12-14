/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.BatchedSketch
public import NLAlib.LowRank.Structural.BlockKrylovSum
public import NLAlib.Matrix.Factorizations.DenseSpectralOracle
public import NLAlib.Ops.CallSupport

/-!
# Low-rank programs with batched access and local spectral reconstruction

All matrices are column major. The caller supplies the starts. The returned
buffer here is a dense approximation.
See the `OracleFactors` module for packed outputs.
A separate local routine performs optional
rank truncation using the same thin SVD kernel. All arithmetic is exact.

## Main results

* `NLAlib.LowRank.Oracle.generalizedNystrom` and `NLAlib.LowRank.Oracle.rsvd`
  reconstruct the approximation from one and two batches respectively.
* `NLAlib.LowRank.Oracle.truncatedRBKISum_oracleCost` counts passes and products
  through final rank truncation for the two-run algorithm.
* `NLAlib.LowRank.Oracle.reconstruction_eq_rbkiSum` identifies the projection
  from the jointly packed sketches with the sum of the two Krylov spaces.
-/

@[expose] public section

namespace NLAlib.LowRank.Oracle

open Ops Ops.RealKernels
open scoped Matrix

local notation "ProgramR" => Routine DenseSpectralOracleOp CmpTst

/-- Transpose a real matrix into a separate buffer. -/
def transpose : ProgramR :=
  routine% [m, n] (X : m * n) → (Y : n * m) {
    for j < n {
      for i < m {
        call (Has.inj ScalarOp.copy) [] (X[j * m + i]) → (Y[i * n + j])
      }
    }
  }

/-- Thin SVD pseudoinverse. The expression `m - (m - n)` gives the thin dimension.
Singular vectors with zero singular value contribute the zero column. -/
def pseudoinverse : ProgramR :=
  routine% [m, n] (X : m * n) → (Y : n * m) {
    let U ← alloc (m * (m - (m - n)));
    let S ← alloc (m - (m - n));
    let V ← alloc (n * (m - (m - n)));
    let T ← alloc (m * (m - (m - n)));
    let W ← alloc (n * (m - (m - n)));
    call (Has.inj SpectralOp.svd) [m, n] (X) → (U, S, V);
    for j < m - (m - n) {
      if CmpTst.isZero [] (S[j]) {
        for i < n { call (Has.inj (ScalarOp.lit 0)) [] () → (W[j * n + i]) }
      } else {
        for i < n { call (Has.inj ScalarOp.div) [] (V[j * n + i], S[j]) → (W[j * n + i]) }
      }
    };
    run transpose [m, m - (m - n)] (U, T);
    call (Has.inj ProductOp.mul) [n, m - (m - n), m] (W, T) → (Y)
  }

/-- Local rank truncation. Retain the first `min k (min m n)` terms of the thin SVD. -/
def truncate : ProgramR :=
  routine% [m, n, k] (X : m * n) → (Y : m * n) {
    let U ← alloc (m * (m - (m - n)));
    let S ← alloc (m - (m - n));
    let V ← alloc (n * (m - (m - n)));
    let T ← alloc (n * (k - (k - (m - (m - n)))));
    let W ← alloc (m * (k - (k - (m - (m - n)))));
    call (Has.inj SpectralOp.svd) [m, n] (X) → (U, S, V);
    for j < k - (k - (m - (m - n))) {
      for i < m { call (Has.inj ScalarOp.mul) [] (U[j * m + i], S[j]) → (W[j * m + i]) }
    };
    run transpose [n, k - (k - (m - (m - n)))] (V, T);
    call (Has.inj ProductOp.mul) [m, k - (k - (m - (m - n))), n] (W, T) → (Y)
  }

/-- Form the dense product
$\mathbf{Y}(\mathbf{P}^{\mathsf{T}}\mathbf{Y})^+\mathbf{Z}^{\mathsf{T}}$.
Read-only inputs may coincide. -/
def reconstruct : ProgramR :=
  routine% [m, n, l, p] (Y : m * l, P : m * p, Z : n * p) → (B : m * n) {
    let T ← alloc (m * p);
    let G ← alloc (p * l);
    let H ← alloc (l * p);
    let W ← alloc (m * p);
    let R ← alloc (p * n);
    run transpose [m, p] (P, T);
    call (Has.inj ProductOp.mul) [p, m, l] (T, Y) → (G);
    run pseudoinverse [p, l] (G, H);
    call (Has.inj ProductOp.mul) [m, l, p] (Y, H) → (W);
    run transpose [n, p] (Z, R);
    call (Has.inj ProductOp.mul) [m, p, n] (W, R) → (B)
  }

/-- Generalized Nyström with both sketches submitted together. -/
def generalizedNystrom : ProgramR :=
  routine% [m, n, l, p] (X : n * l, P : m * p) → (B : m * n) {
    let Y ← alloc (m * l);
    let Z ← alloc (n * p);
    run (batchedGeneralizedNystrom : ProgramR) [m, n, l, p] (X, P, Y, Z);
    run reconstruct [m, n, l, p] (Y, P, Z, B)
  }

/-- Randomized SVD with a second pass on the forward block. -/
def rsvd : ProgramR :=
  routine% [m, n, l] (X : n * l) → (B : m * n) {
    let Y ← alloc (m * l);
    let Z ← alloc (n * l);
    run (batchedRSVD : ProgramR) [m, n, l] (X, Y, Z);
    run reconstruct [m, n, l, l] (Y, Y, Z, B)
  }

/-- Two block Krylov runs with `r` shared levels and `d` extra levels for X.
Pack Z before X so that after the last shared level, its trailing X columns
and all subsequent X answers form one contiguous run. -/
def rbkiSum : ProgramR :=
  routine% [m, n, l, p, r, d] (X : n * l, Z : n * p) → (B : m * n) {
    let G ← alloc (n * ((r + 1) * (p + l) + d * l));
    let Y ← alloc (m * (r * (p + l) + d * l));
    for i < n * p { call (Has.inj ScalarOp.copy) [] (Z[i]) → (G[i]) };
    for i < n * l { call (Has.inj ScalarOp.copy) [] (X[i]) → (G[n * p + i]) };
    for j < r {
      call (Has.inj BatchedOperatorOp.forward) [p + l]
        (G[j * (p + l) * n]) → (Y[j * (p + l) * m]);
      call (Has.inj BatchedOperatorOp.adjoint) [p + l]
        (Y[j * (p + l) * m]) → (G[(j + 1) * (p + l) * n])
    };
    for j < d {
      call (Has.inj BatchedOperatorOp.forward) [l]
        (G[(r * (p + l) + p + j * l) * n]) → (Y[(r * (p + l) + j * l) * m]);
      call (Has.inj BatchedOperatorOp.adjoint) [l]
        (Y[(r * (p + l) + j * l) * m]) → (G[((r + 1) * (p + l) + j * l) * n])
    };
    run reconstruct [m, n, r * (p + l) + d * l, r * (p + l) + d * l]
      (Y, Y, G[(p + l) * n], B)
  }

/-- One Krylov run with `q` forward blocks and their adjoint images. -/
def rbki : ProgramR :=
  routine% [m, n, l, q] (X : n * l) → (B : m * n) {
    run rbkiSum [m, n, l, 0, 0, q] (X, X, B)
  }

/-- Subspace iteration with `q` power steps followed by randomized SVD. -/
def rsi : ProgramR :=
  routine% [m, n, l, q] (X : n * l) → (B : m * n) {
    let G ← alloc (n * l);
    let Y ← alloc (m * l);
    for i < n * l { call (Has.inj ScalarOp.copy) [] (X[i]) → (G[i]) };
    for j < q {
      call (Has.inj BatchedOperatorOp.forward) [l] (G) → (Y);
      call (Has.inj BatchedOperatorOp.adjoint) [l] (Y) → (G)
    };
    run rsvd [m, n, l] (G, B)
  }

/-- Nyström on a symmetric input. The forward sketch also supplies the adjoint sketch. -/
def nystrom : ProgramR :=
  routine% [n, l] (X : n * l) → (B : n * n) {
    let Y ← alloc (n * l);
    call (Has.inj BatchedOperatorOp.forward) [l] (X) → (Y);
    run reconstruct [n, n, l, l] (Y, X, Y, B)
  }

/-- Block Krylov Nyström on a symmetric input. The consecutive powers in G
give the probes and, shifted by one block, their forward images. -/
def nystromBKI : ProgramR :=
  routine% [n, l, q] (X : n * l) → (B : n * n) {
    let G ← alloc ((q + 1) * n * l);
    for i < n * l { call (Has.inj ScalarOp.copy) [] (X[i]) → (G[i]) };
    for j < q {
      call (Has.inj BatchedOperatorOp.forward) [l] (G[j * n * l]) → (G[(j + 1) * n * l])
    };
    run reconstruct [n, n, q * l, q * l] (G[n * l], G, G[n * l], B)
  }

/-- Nyström subspace iteration on a symmetric input with `q` power steps. -/
def nystromSI : ProgramR :=
  routine% [n, l, q] (X : n * l) → (B : n * n) {
    let G ← alloc (n * l);
    for i < n * l { call (Has.inj ScalarOp.copy) [] (X[i]) → (G[i]) };
    for j < q {
      call (Has.inj BatchedOperatorOp.forward) [l] (G) → (G)
    };
    run nystrom [n, l] (G, B)
  }

/-- A computation built from local kernels incurs no oracle costs. -/
theorem local_zero (s : Stmt DenseSpectralOracleOp CmpTst)
    (h : s.allOps Sum.isLeft = true) (idx : List ℕ) :
    Count.oracleCost (stmtCost s idx) = 0 := by
  have hs := Stmt.allOps_callsSatisfy Sum.isLeft (fun o _ => o.isLeft = true)
    (fun _ ho _ => ho) s h idx
  unfold Count.oracleCost Count.lift
  rw [Finsupp.liftAddHom_apply]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero fun k hk => ?_
  rcases k with ⟨(o | t), d⟩
  · cases o with
    | inl a => simp [Has.proj]
    | inr a => exact absurd (hs _ _ (Finsupp.mem_support_iff.mp hk)) (by simp)
  · simp

/-- No additional passes or products are needed for local reconstruction. -/
@[simp] theorem reconstruct_oracleCost (idx : List ℕ) :
    Count.oracleCost (stmtCost reconstruct.body idx) = 0 :=
  local_zero _ (by rfl) idx

/-- Local rank truncation adds no oracle products. -/
@[simp] theorem truncate_oracleCost (idx : List ℕ) :
    Count.oracleCost (stmtCost truncate.body idx) = 0 :=
  local_zero _ (by rfl) idx

/-- A single joint pass suffices for generalized Nyström including reconstruction. -/
theorem generalizedNystrom_oracleCost (m n l p : ℕ) :
    Count.oracleCost (stmtCost generalizedNystrom.body [m, n, l, p, 0, 0, 0]) = (1, l, p) := by
  simp [generalizedNystrom, stmtCost, IExp.evalList, IExp.eval,
    batchedGeneralizedNystrom_oracleCost]

/-- Two passes of width `l` suffice for randomized SVD including reconstruction. -/
theorem rsvd_oracleCost (m n l : ℕ) :
    Count.oracleCost (stmtCost rsvd.body [m, n, l, 0, 0]) = (2, l, l) := by
  simp [rsvd, stmtCost, IExp.evalList, IExp.eval, batchedRSVD_oracleCost]

private theorem copy_cost (idx : List ℕ) :
    Count.oracleCost (Count.one (Has.inj ScalarOp.copy : DenseSpectralOracleOp)
      idx (Tst := CmpTst)) = 0 := Count.oracleCost_local _ _ rfl

/-- Shared levels cost two passes each, regardless of their combined width. -/
theorem rbkiSum_oracleCost (m n l p r d : ℕ) :
    Count.oracleCost (stmtCost rbkiSum.body [m, n, l, p, r, d, 0, 0, 0]) =
      (2 * (r + d), (r + d) * l + r * p, (r + d) * l + r * p) := by
  simp [rbkiSum, stmtCost, useCost, IExp.evalList, IExp.eval, copy_cost,
    BatchedOperatorOp.cost, Finset.sum_const]
  constructor <;> ring

/-- The rank-k two-run approximation, with final truncation charged to local work.
The X run has depth r + d, and the Z run has depth r. -/
def truncatedRBKISum : ProgramR :=
  routine% [m, n, l, p, r, d, k] (X : n * l, Z : n * p) → (B : m * n) {
    let F ← alloc (m * n);
    run rbkiSum [m, n, l, p, r, d] (X, Z, F);
    run truncate [m, n, k] (F, B)
  }

/-- Final rank truncation preserves the two-run budget. -/
theorem truncatedRBKISum_oracleCost (m n l p r d k : ℕ) :
    Count.oracleCost (stmtCost truncatedRBKISum.body [m, n, l, p, r, d, k, 0, 0, 0]) =
      (2 * (r + d), (r + d) * l + r * p, (r + d) * l + r * p) := by
  simp [truncatedRBKISum, stmtCost, IExp.evalList, IExp.eval, rbkiSum_oracleCost]

/-- A single block Krylov run costs one forward and one adjoint pass per level. -/
theorem rbki_oracleCost (m n l q : ℕ) :
    Count.oracleCost (stmtCost rbki.body [m, n, l, q, 0, 0]) = (2 * q, q * l, q * l) := by
  simp [rbki, stmtCost, IExp.evalList, IExp.eval, rbkiSum_oracleCost]

/-- Each power step adds two passes to randomized SVD. -/
theorem rsi_oracleCost (m n l q : ℕ) :
    Count.oracleCost (stmtCost rsi.body [m, n, l, q, 0, 0]) =
      (2 * (q + 1), (q + 1) * l, (q + 1) * l) := by
  simp [rsi, stmtCost, useCost, IExp.evalList, IExp.eval, copy_cost,
    BatchedOperatorOp.cost, Finset.sum_const, rsvd_oracleCost]
  constructor <;> ring

/-- The symmetric Nyström sketch needs only a forward pass. -/
theorem nystrom_oracleCost (n l : ℕ) :
    Count.oracleCost (stmtCost nystrom.body [n, l, 0, 0]) = (1, l, 0) := by
  simp [nystrom, stmtCost, useCost, IExp.evalList, IExp.eval, BatchedOperatorOp.cost]

/-- Block Krylov Nyström uses one pass per level. -/
theorem nystromBKI_oracleCost (n l q : ℕ) :
    Count.oracleCost (stmtCost nystromBKI.body [n, l, q, 0, 0]) = (q, q * l, 0) := by
  simp [nystromBKI, stmtCost, useCost, IExp.evalList, IExp.eval, copy_cost,
    BatchedOperatorOp.cost, Finset.sum_const]

/-- Each power step adds one pass to symmetric Nyström. -/
theorem nystromSI_oracleCost (n l q : ℕ) :
    Count.oracleCost (stmtCost nystromSI.body [n, l, q, 0, 0]) =
      (q + 1, (q + 1) * l, 0) := by
  simp [nystromSI, stmtCost, useCost, IExp.evalList, IExp.eval, copy_cost,
    BatchedOperatorOp.cost, Finset.sum_const, nystrom_oracleCost, add_mul]

/-! ### Algebra of the local kernels -/

variable {M N L P : Type*} [Fintype M] [Fintype N] [Fintype L] [Fintype P]

/-- The guarded divisions in `pseudoinverse` scale the columns of the right frame.
The identity also holds for a singular or rectangular input. -/
theorem mul_conjTranspose_svdU_eq_pinv (G : Matrix P L ℝ) :
    (Matrix.of fun i (j : Fin (min (Fintype.card P) (Fintype.card L))) =>
      if singularValues G j = 0 then 0 else
      svdV G i j / singularValues G j) * (svdU G)ᴴ = pinv G := by
  rw [(isSVD_svdU_svdV G).pinv_eq]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.mul_diagonal]
  split_ifs with h
  · simp [h]
  · simp [div_eq_mul_inv]

/-- The prefix product in `truncate` agrees with the library's rank truncation
for any requested rank, including zero and ranks above the thin dimension. -/
theorem mul_conjTranspose_svdV_eq_truncatedSVD (B : Matrix M N ℝ) (k : ℕ) :
    let t := min (Fintype.card M) (Fintype.card N)
    let f := Fin.castLE (min_le_right k t)
    (Matrix.of fun i j => svdU B i (f j) * singularValues B (f j)) *
      ((svdV B).submatrix id f)ᴴ = truncatedSVD B k := by
  intro t f
  ext i j
  rw [truncatedSVD_def, Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_of_injective f (Fin.castLE_injective _) _ _ ?_ ?_
  · intro a ha
    have hk : ¬a.val < k := fun h => ha ⟨⟨a.val, lt_min h a.isLt⟩, rfl⟩
    simp [Matrix.mul_diagonal, hk]
  · intro a
    have hk : (f a).val < k := lt_of_lt_of_le a.isLt (min_le_left _ _)
    simp [Matrix.mul_diagonal, hk]

/-- Three local matrix products and the pseudoinverse of the cross sketch. -/
noncomputable def reconstruction (Y : Matrix M L ℝ) (P₀ : Matrix M P ℝ) (Z : Matrix N P ℝ) :=
  Y * pinv (P₀ᴴ * Y) * Zᴴ

/-- Joint forward and adjoint answers give the generalized Nyström approximation. -/
theorem reconstruction_eq_generalizedNystrom (A : Matrix M N ℝ) (X : Matrix N L ℝ)
    (Z : Matrix M P ℝ) :
    reconstruction (A * X) Z (Aᴴ * Z) = NLAlib.generalizedNystrom A X Z := by
  rw [reconstruction, Matrix.conjTranspose_mul Aᴴ, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc _ _ A, ← Matrix.mul_assoc Zᴴ, generalizedNystrom_def]

/-- On symmetric inputs one forward block supplies both answers. -/
theorem reconstruction_eq_nystrom {H : Matrix N N ℝ} (h : H.IsHermitian) (X : Matrix N L ℝ) :
    reconstruction (H * X) X (H * X) = NLAlib.nystrom H X := by
  simpa only [h.eq, NLAlib.nystrom] using reconstruction_eq_generalizedNystrom H X X

/-- Reusing the first answer as the second probe gives the range projection. -/
theorem reconstruction_eq_rsvd (A : Matrix M N ℝ) (X : Matrix N L ℝ) :
    reconstruction (A * X) (A * X) (Aᴴ * (A * X)) = NLAlib.rsvd A X := by
  rw [reconstruction, Matrix.conjTranspose_mul Aᴴ, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc _ _ A, mul_pinv_conjTranspose_mul_self_mul_conjTranspose, NLAlib.rsvd]

variable [DecidableEq N]

omit [Fintype L] [Fintype P] in
private theorem packed_cols (G : Matrix N N ℝ) (X : Matrix N L ℝ) (Z : Matrix N P ℝ)
    (r d : ℕ) :
    Set.range (Matrix.fromCols (blockKrylovMatrix G (Matrix.fromCols Z X) r)
      (blockKrylovMatrix G (G ^ r * X) d)).col =
    Set.range (Matrix.fromCols (blockKrylovMatrix G X (r + d))
      (blockKrylovMatrix G Z r)).col := by
  apply Set.Subset.antisymm
  · rintro _ ⟨(⟨j, z | x⟩ | ⟨j, x⟩), rfl⟩
    · refine ⟨.inr (j, z), ?_⟩
      funext i
      simp [Matrix.col, Matrix.mul_fromCols]
    · refine ⟨.inl (Fin.castAdd d j, x), ?_⟩
      funext i
      simp [Matrix.col, Matrix.mul_fromCols]
    · refine ⟨.inl (Fin.natAdd r j, x), ?_⟩
      funext i
      simp [Matrix.col, ← Matrix.mul_assoc, ← pow_add, Nat.add_comm]
  · rintro _ ⟨(⟨j, x⟩ | ⟨j, z⟩), rfl⟩
    · by_cases hj : j.val < r
      · refine ⟨.inl (⟨j.val, hj⟩, .inr x), ?_⟩
        funext i
        simp [Matrix.col, Matrix.mul_fromCols]
      · refine ⟨.inr (⟨j.val - r, by omega⟩, x), ?_⟩
        funext i
        simp [Matrix.col, ← Matrix.mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : r ≤ j.val)]
    · refine ⟨.inl (j, .inl z), ?_⟩
      funext i
      simp [Matrix.col, Matrix.mul_fromCols]

/-- The jointly scheduled run has the same approximation as the two separate
Krylov runs. It places Z first inside shared blocks and continues only X. -/
theorem reconstruction_eq_rbkiSum (A : Matrix M N ℝ) (X : Matrix N L ℝ) (Z : Matrix N P ℝ)
    (r d : ℕ) :
    let G := Aᴴ * A
    let K := Matrix.fromCols (blockKrylovMatrix G (Matrix.fromCols Z X) r)
      (blockKrylovMatrix G (G ^ r * X) d)
    reconstruction (A * K) (A * K) (Aᴴ * (A * K)) = NLAlib.rbkiSum A X Z (r + d) r := by
  dsimp only
  rw [reconstruction_eq_rsvd, NLAlib.rbkiSum, NLAlib.rsvd, NLAlib.rsvd]
  congr 1
  apply rangeProjector_inj.mpr
  apply range_mul_eq_of_range_eq
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, packed_cols]

end NLAlib.LowRank.Oracle
