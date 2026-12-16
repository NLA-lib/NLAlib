/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Arnoldi.Oracle
public import NLAlib.Krylov.LinearSystems.GMRESArnoldi
public import NLAlib.Krylov.LinearSystems.MINRESRecurrence
public import NLAlib.Matrix.Factorizations.SpectralExecution

/-!
# Minimum residual iteration from Arnoldi images

The initial iterate is zero. Solve the least-squares problem in the retained
image block and lift its minimum-norm solution through the corresponding basis.
This works even for singular operators or rank-deficient images.

## Main results

* `NLAlib.Krylov.Arnoldi.gmres_meets` identifies the returned iterate.
* `NLAlib.Krylov.Arnoldi.gmres_oracleCost` counts only the basis construction.
-/

@[expose] public section

namespace NLAlib.Krylov.Arnoldi

open Ops Ops.RealKernels SpectralKernels
open scoped Matrix

local notation "Target" => DenseSpectralOracleOp

/-- Solve on the stored images and lift through the first k Arnoldi columns. -/
def gmres : Routine Target CmpTst :=
  routine% [n, k] (B : n) → (X : n) {
    let V ← alloc ((k + 1) * n);
    let Y ← alloc (k * n);
    let Z ← alloc (k * n);
    let C ← alloc k;
    run basis [n, k] (B, V, Y);
    run pseudoinverse [n, k] (Y, Z);
    call (Has.inj ProductOp.mul) [k, n, 1] (Z, B) → (C);
    call (Has.inj ProductOp.mul) [n, k, 1] (V, C) → (X)
  }

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {I : Interp Target CmpTst ℝ}

/-- The identity uses the partial isometry of a zero-padded Krylov basis. -/
theorem gmres_eq (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (k : ℕ) :
    gmresIterate A b 0 k = mgsArnoldiMatrix A b k *ᵥ
      (pinv (A * mgsArnoldiMatrix A b k) *ᵥ b) := by
  have h := gramSchmidtQ_mul_conjTranspose_gramSchmidtQ_mul_self (krylovMatrix A b k)
  rw [← arnoldiMatrix] at h
  rw [gmresIterate, Matrix.mulVec_zero, sub_zero, zero_add, minResidualInverse,
    ← gramSchmidtQ_mul_conjTranspose, ← arnoldiMatrix, ← Matrix.mul_assoc A,
    pinv_mul_conjTranspose_of_mul_conjTranspose_mul_self_eq (by
      simp only [Matrix.mul_assoc, h]), Matrix.mulVec_mulVec, mgsArnoldiMatrix_eq_arnoldiMatrix]

/-- The zero-start minimum-residual solution for the requested Krylov space. -/
noncomputable def gmresSpec (A : Matrix (Fin n) (Fin n) ℝ) : Routine.Spec ℝ :=
  spec% [m, k] (bs) → (xs) requires m = n ensures
    xs = List.ofFn (gmresIterate A (decv id n bs) 0 k)

/-- The basis is a prefix of the longer output even when the process breaks down. -/
theorem storedBasis {s : Mem ℝ} {b : Fin n → ℝ} {v k : ℕ}
    (hv : Stored s v 0 (mgsArnoldiMatrix A b (k + 1))) :
    Stored s v 0 (mgsArnoldiMatrix A b k) :=
  Stored.of_get fun i j => hv.get i j.castSucc

/-- Read a right-hand side as a single-column matrix. -/
theorem storedColumn {μ : Mem ℝ} {B : ℕ × ℕ} {b : Fin n → ℝ}
    (hx : μ.store.readBlock B.1 B.2 n = some (List.ofFn b)) :
    Stored μ B.1 B.2 (Matrix.of fun i (_ : Fin 1) => b i) := by
    unfold Stored
    rw [Nat.mul_comm]
    apply Store.readBlock_scalar_matrix_of_columns
    intro j
    have hj : j.val = 0 := by omega
    change μ.store.readBlock B.1 (B.2 + j.val * n) n = some (List.ofFn b)
    simpa [hj] using hx

/-- Recover a vector from a matrix product with one column. -/
theorem readColumn {t : Mem ℝ} {z o : ℕ} {D : Matrix (Fin n) (Fin 1) ℝ}
    (h : Stored t z o D) : t.store.readBlock z o n = some (List.ofFn (D.col 0)) := by
  have h' := Store.readBlock_scalar_matrix_column (A := D) (s := t.store)
    (b := z) (off := o) (by simpa [Stored] using h) 0
  simpa only [Fin.val_zero, zero_mul, add_zero] using h'

/-- The two consecutive outputs are entirely in the allocated scratch region. -/
theorem basisFootprint (a m l : ℕ) :
    Fp.blocks [(a, 0), (a + 1, 0)] [m, l] ≤ Fp.above a := by
    simp only [Fp.blocks]
    exact sup_le (by intro i j hij; exact le_of_eq hij.1.symm)
      (sup_le (by intro i j hij; exact le_trans (Nat.le_succ _) (le_of_eq hij.1.symm)) bot_le)

/-- Decode the two outputs of the Arnoldi routine in matrix form. -/
theorem storedPair {u : Mem ℝ} {a k : ℕ} {b : Fin n → ℝ}
    (hread : u.readBlocks [(a, 0), (a + 1, 0)] [(k + 1) * n, k * n] =
      some [(EntryCodec.scalar ℝ).packFinMatrix (mgsArnoldiMatrix A b (k + 1)),
        (EntryCodec.scalar ℝ).packFinMatrix (A * mgsArnoldiMatrix A b k)]) :
    Stored u a 0 (mgsArnoldiMatrix A b (k + 1)) ∧
    Stored u (a + 1) 0 (A * mgsArnoldiMatrix A b k) := by
    obtain ⟨vs, rest, hv, hrest, heq⟩ := Mem.readBlocks_cons_eq_some.mp hread
    obtain ⟨ys, _, hy, _, rfl⟩ := Mem.readBlocks_cons_eq_some.mp hrest
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, rfl, _⟩ := heq
    simpa [Stored, Nat.mul_comm n] using And.intro hv hy

/-- The exact computation returns the analyzed GMRES iterate at every horizon. -/
theorem gmres_meets [IsBatchedOracle I A] (h : ExactLocal I)
    (hB : RCLikeBlas.IsExact I) : gmres.Meets I (gmresSpec A) := by
  routine_intro [m, k] (B, X) reads (bs) memory μ
  obtain rfl : n = m := Eq.symm hpre
  let b := decv id n bs
  have hx : μ.store.readBlock B.1 B.2 n = some (List.ofFn b) := by
    simp only [b, ofFn_decv (Store.length_of_readBlock hbs), hbs]
  have hd := storedColumn (B := B) hx
  let a := μ.store.length
  obtain ⟨hb, hz⟩ : B.1 < a ∧ X.1 < a := by simpa [a] using hl
  have hc : X.2 + n ≤ μ.store.len X.1 := by simpa using hroom
  refine writes_allocs (lens := [(.var 1 + .const 1) * .var 0, .var 1 * .var 0,
    .var 1 * .var 0, .var 1]) (ns := [(k + 1) * n, k * n, k * n, k]) rfl ?_
  intro s hs hlens he
  change s.length = a + 4 at hs
  have h₀ : s.len a = (k + 1) * n := hlens 0 (by simp)
  have h₁ : s.len (a + 1) = k * n := hlens 1 (by simp)
  have h₂ : s.len (a + 2) = k * n := hlens 2 (by simp)
  have h₃ : s.len (a + 3) = k := hlens 3 (by simp)
  have live : (⟨s, μ.pos⟩ : Mem ℝ).Live [B, (a, 0), (a + 1, 0)] := by simp [hs]; omega
  refine Writes.seq_le ((basis_writes (A := A) h.scalar hB h.cmp b k live
    (by simp; omega) (by simp) (he.readBlock_of hb hx) (by simp [h₀])
    (by simp [h₁])).in_frame rfl rfl live) ?_ ?_
  · exact le_sup_of_le_right (basisFootprint a _ _)
  intro u hu ⟨pu, hread⟩
  have hv := storedPair (A := A) (b := b) hread
  refine Writes.seq_le ((pseudoinverse_writes (z := a + 2) h hv.2
    (by rw [hu.length_eq, hs]; omega) (by rw [hu.length_eq, hs]; omega)
    (by rw [hu.len_eq, h₂])).in_frame rfl rfl (by simp [hu.length_eq, hs]))
    (Fp.inBlock_le_sup_above (by dsimp [a]; omega)) ?_
  intro v hv' ⟨pv, hpinv⟩
  have hd' := ((hd.extend he hb).keep hu (by simp [Fp.blocks, Store.inBlock]; omega)).keep
    hv' (by simp [Store.inBlock]; omega)
  refine Writes.seq_le (product_writes (z := a + 3) (w := 0) h hpinv hd' rfl rfl rfl
    (by simp [hv'.length_eq, hu.length_eq, hs]; omega) (by simp [hv'.len_eq, hu.len_eq, h₃]))
    (Fp.inBlock_le_sup_above (by dsimp [a]; omega)) ?_
  intro w hw ⟨pw, hc'⟩
  have hq := ((storedBasis hv.1).keep hv' (by simp [Store.inBlock])).keep hw
    (by simp [Store.inBlock])
  refine (product_writes (z := X.1) (w := X.2) h hq hc' rfl rfl rfl
    (by simp [hw.length_eq, hv'.length_eq, hu.length_eq, hs]; omega)
    (by simpa [hw.len_eq, hv'.len_eq, hu.len_eq, (he X.1 hz).1] using hc)).mono ?_ ?_
  · simp only [mul_one]; exact le_sup_of_le_left le_sup_left
  intro t _ ⟨pt, hout⟩ s' _ keep
  refine ⟨pt.trans (pw.trans (pv.trans pu)), [List.ofFn (gmresIterate A b 0 k)],
    Mem.readBlocks_of_cons ?_ rfl, rfl⟩
  rw [gmres_eq]
  exact keep.readBlock_of hz (readColumn hout)

private theorem inverse_local (idx : List ℕ) :
    Count.oracleCost (stmtCost pseudoinverse.body idx) = 0 :=
  local_zero _ (by rfl) idx

private theorem mul_local (d : List ℕ) :
    Count.oracleCost (Count.one (Has.inj ProductOp.mul : Target) d (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

/-- Projected least squares and the lift require no further products with the oracle. -/
theorem gmres_oracleCost (n k b x : ℕ) :
    Count.oracleCost (stmtCost gmres.body [n, k, b, x]) = (k, k, 0) := by
  let _ : Apart BatchedOperatorOp Blas1Op Target := ⟨fun _ => rfl⟩
  let _ : Apart BatchedOperatorOp ScalarOp Target := ⟨fun _ => rfl⟩
  simp [gmres, stmtCost, useCost, basis_oracleCost, inverse_local, mul_local]


/-- The iterate of unpreconditioned MINRES starting from zero. -/
noncomputable def minresSpec (A : Matrix (Fin n) (Fin n) ℝ) : Routine.Spec ℝ :=
  spec% [m, k] (bs) → (xs) requires m = n ensures
    xs = List.ofFn (minresState A 1 (decv id n bs) 0 k).x

/-- Full orthogonalization computes the MINRES iterate for invertible symmetric inputs. -/
theorem gmres_minres_meets [IsBatchedOracle I A] (h : ExactLocal I)
    (hB : RCLikeBlas.IsExact I) (hA : A.IsHermitian) (hu : IsUnit A) :
    gmres.Meets I (minresSpec A) := by
  simpa only [gmresSpec, minresSpec, hA.minresState_x_eq_gmresIterate hu] using
    gmres_meets (A := A) h hB

end NLAlib.Krylov.Arnoldi
