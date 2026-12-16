/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.LinearSystems.CGLanczos
public import NLAlib.Krylov.Oracle.Solvers

/-!
# Exact full orthogonalization

The projected solve uses the pseudoinverse even after Arnoldi breakdown.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers

open Arnoldi Ops Ops.RealKernels SpectralKernels
open scoped Matrix

local notation "Target" => DenseSpectralOracleOp

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {I : Interp Target CmpTst ℝ}

/-- The projected solve is the Galerkin formula, including at rank loss.
For positive definite matrices this gives the energy-optimal CG iterate. -/
theorem fom_eq (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (k : ℕ) :
    cgIterate A b 0 k = mgsArnoldiMatrix A b k *ᵥ
      (pinv ((mgsArnoldiMatrix A b k)ᴴ * (A * mgsArnoldiMatrix A b k)) *ᵥ
        ((mgsArnoldiMatrix A b k)ᴴ *ᵥ b)) := by
  simp only [cgIterate, Matrix.mulVec_zero, sub_zero, zero_add,
    galerkinInverse_krylovMatrix_eq_arnoldiMatrix, mgsArnoldiMatrix_eq_arnoldiMatrix,
    Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Exact return value at any requested horizon. -/
noncomputable def fomSpec (A : Matrix (Fin n) (Fin n) ℝ) : Routine.Spec ℝ :=
  spec% [m, k] (bs) → (xs) requires m = n ensures
    xs = List.ofFn (cgIterate A (decv id n bs) 0 k)

/-- The basis is a prefix of the longer output even when the process breaks down. -/
private theorem storedBasis {s : Mem ℝ} {b : Fin n → ℝ} {v k : ℕ}
    (hv : Stored s v 0 (mgsArnoldiMatrix A b (k + 1))) :
    Stored s v 0 (mgsArnoldiMatrix A b k) :=
  Stored.of_get fun i j => hv.get i j.castSucc

/-- The exact computation returns the FOM iterate at every horizon. -/
theorem fom_meets [IsBatchedOracle I A] (h : ExactLocal I)
    (hB : RCLikeBlas.IsExact I) : fom.Meets I (fomSpec A) := by
  routine_intro [m, k] (B, X) reads (bs) memory μ
  obtain rfl : n = m := Eq.symm hpre
  let b := decv id n bs
  let D : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => b i
  have hx : μ.store.readBlock B.1 B.2 n = some (List.ofFn b) := by
    simp only [b, ofFn_decv (Store.length_of_readBlock hbs), hbs]
  have hd : Stored μ B.1 B.2 D := by
    unfold Stored
    rw [Nat.mul_comm]
    apply Store.readBlock_scalar_matrix_of_columns
    intro j
    have hj : j.val = 0 := by omega
    change μ.store.readBlock B.1 (B.2 + j.val * n) n = some (List.ofFn b)
    simpa [hj] using hx
  let a := μ.store.length
  obtain ⟨hb, hz⟩ : B.1 < a ∧ X.1 < a := by simpa [a] using hl
  have hc : X.2 + n ≤ μ.store.len X.1 := by simpa using hroom
  refine writes_allocs (lens := [(.var 1 + .const 1) * .var 0, .var 1 * .var 0,
    .var 1 * .var 0, .var 1 * .var 1, .var 1 * .var 1, .var 1, .var 1])
    (ns := [(k + 1) * n, k * n, k * n, k * k, k * k, k, k]) rfl ?_
  intro s hs hlens he
  change s.length = a + 7 at hs
  have h₀ : s.len a = (k + 1) * n := hlens 0 (by simp)
  have h₁ : s.len (a + 1) = k * n := hlens 1 (by simp)
  have h₂ : s.len (a + 2) = k * n := hlens 2 (by simp)
  have h₃ : s.len (a + 3) = k * k := hlens 3 (by simp)
  have h₄ : s.len (a + 4) = k * k := hlens 4 (by simp)
  have h₅ : s.len (a + 5) = k := hlens 5 (by simp)
  have h₆ : s.len (a + 6) = k := hlens 6 (by simp)
  have live : (⟨s, μ.pos⟩ : Mem ℝ).Live [B, (a, 0), (a + 1, 0)] := by simp [hs]; omega
  refine Writes.seq_le ((basis_writes (A := A) h.scalar hB h.cmp b k live
    (by simp; omega) (by simp) (he.readBlock_of hb hx) (by simp [h₀])
    (by simp [h₁])).in_frame rfl rfl live) ?_ ?_
  · apply le_sup_of_le_right
    simp only [Fp.blocks]
    exact sup_le (by intro i j hij; exact le_of_eq hij.1.symm)
      (sup_le (by intro i j hij; exact le_trans (Nat.le_succ _) (le_of_eq hij.1.symm)) bot_le)
  intro u hu ⟨pu, hread⟩
  have hv : Stored u a 0 (mgsArnoldiMatrix A b (k + 1)) ∧
      Stored u (a + 1) 0 (A * mgsArnoldiMatrix A b k) := by
    obtain ⟨vs, rest, hv, hrest, heq⟩ := Mem.readBlocks_cons_eq_some.mp hread
    obtain ⟨ys, _, hy, _, rfl⟩ := Mem.readBlocks_cons_eq_some.mp hrest
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, rfl, _⟩ := heq
    simpa [Stored, Nat.mul_comm n] using And.intro hv hy
  have q := storedBasis hv.1
  have d := (hd.extend he hb).keep hu (by simp [Fp.blocks, Store.inBlock]; omega)
  refine Writes.seq_le ((transpose_writes (z := a + 2) (w := 0) h q (by omega)
    (by simp [hu.len_eq, h₂])).in_frame rfl rfl
      (by simp [hu.length_eq, hs]))
    (Fp.inBlock_le_sup_above (by dsimp [a]; omega)) ?_
  intro u2 f2 ⟨p2, tr⟩
  have y := hv.2.keep f2 (by simp [Store.inBlock])
  refine Writes.seq_le (product_writes (z := a + 3) (w := 0) h tr y rfl rfl rfl
    (by simp [f2.length_eq, hu.length_eq, hs])
    (by simp [f2.len_eq, hu.len_eq, h₃]))
    (Fp.inBlock_le_sup_above (by dsimp [a]; omega)) ?_
  intro u3 f3 ⟨p3, g⟩
  refine Writes.seq_le ((pseudoinverse_writes (z := a + 4) h g
    (by simp [f3.length_eq, f2.length_eq, hu.length_eq, hs])
    (by simp [f3.length_eq, f2.length_eq, hu.length_eq, hs])
    (by simp [f3.len_eq, f2.len_eq, hu.len_eq, h₄])).in_frame rfl rfl
      (by simp [f3.length_eq, f2.length_eq, hu.length_eq, hs]))
    (Fp.inBlock_le_sup_above (by dsimp [a]; omega)) ?_
  intro u4 f4 ⟨p4, z⟩
  have tr := tr.keep f3 (by simp [Store.inBlock])
  have tr := tr.keep f4 (by simp [Store.inBlock])
  have d := d.keep f2 (by simp [Store.inBlock]; omega)
  have d := d.keep f3 (by simp [Store.inBlock]; omega)
  have d := d.keep f4 (by simp [Store.inBlock]; omega)
  refine Writes.seq_le (product_writes (z := a + 5) (w := 0) h tr d rfl rfl rfl
    (by simp [f4.length_eq, f3.length_eq, f2.length_eq, hu.length_eq, hs]; omega)
    (by simp [f4.len_eq, f3.len_eq, f2.len_eq, hu.len_eq, h₅]))
    (Fp.inBlock_le_sup_above (by dsimp [a]; omega)) ?_
  intro u5 f5 ⟨p5, rhs⟩
  have z := z.keep f5 (by simp [Store.inBlock])
  refine Writes.seq_le (product_writes (z := a + 6) (w := 0) h z rhs rfl rfl rfl
    (by simp [f5.length_eq, f4.length_eq, f3.length_eq, f2.length_eq, hu.length_eq, hs])
    (by simp [f5.len_eq, f4.len_eq, f3.len_eq, f2.len_eq, hu.len_eq, h₆]))
    (Fp.inBlock_le_sup_above (by dsimp [a]; omega)) ?_
  intro u6 f6 ⟨p6, coef⟩
  have q := q.keep f2 (by simp [Store.inBlock])
  have q := q.keep f3 (by simp [Store.inBlock])
  have q := q.keep f4 (by simp [Store.inBlock])
  have q := q.keep f5 (by simp [Store.inBlock])
  have q := q.keep f6 (by simp [Store.inBlock])
  refine (product_writes (z := X.1) (w := X.2) h q coef rfl rfl rfl
    (by simp [f6.length_eq, f5.length_eq, f4.length_eq, f3.length_eq,
      f2.length_eq, hu.length_eq, hs]; omega)
    (by simpa [f6.len_eq, f5.len_eq, f4.len_eq, f3.len_eq, f2.len_eq, hu.len_eq,
      (he X.1 hz).1] using hc)).mono ?_ ?_
  · simp only [mul_one]; exact le_sup_of_le_left le_sup_left
  intro t _ ⟨pt, hout⟩ s' _ keep
  have hout' := Store.readBlock_scalar_matrix_column
    (A := mgsArnoldiMatrix A b k *
      (pinv ((mgsArnoldiMatrix A b k)ᴴ * (A * mgsArnoldiMatrix A b k)) *
        ((mgsArnoldiMatrix A b k)ᴴ * D)))
    (s := t.store) (b := X.1) (off := X.2) (by simpa [Stored] using hout) 0
  simp only [Fin.val_zero, zero_mul, add_zero] at hout'
  refine ⟨pt.trans (p6.trans (p5.trans (p4.trans (p3.trans (p2.trans pu))))),
    [List.ofFn (cgIterate A b 0 k)],
    Mem.readBlocks_of_cons ?_ rfl, rfl⟩
  rw [fom_eq]
  exact keep.readBlock_of hz hout'

end NLAlib.Krylov.OracleSolvers
