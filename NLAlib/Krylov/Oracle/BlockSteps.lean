/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.Loop

/-!
# Local matrix operations on the block solver workspace

BLAS treats a block as a single column-major list. Matrix products,
transposes, pseudoinverses and oracle calls use its two dimensions.

## Main results

* `NLAlib.Krylov.OracleSolvers.Registers.blockAxpy` verifies a flattened block update.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers.Registers

open Ops Ops.RealKernels SpectralKernels
open scoped Matrix

variable {L : Layout} {d : List ℕ} {f : File} {m n l : ℕ}
  {I : Interp DenseSpectralOracleOp CmpTst ℝ} {ρ : Env}
  {ins outs : List Operand} {ds : List IExp}
  {U V : Matrix (Fin m) (Fin n) ℝ} {a : ℝ}

local notation "C" => EntryCodec.scalar ℝ

private theorem packedEntry (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    ((C).packFinMatrix X).getD (j.val * m + i.val) 0 = X i j := by
  have hv := (C).vec_packFinMatrix X i j ⟨0, Nat.zero_lt_one⟩
  simpa [EntryCodec.scalar, vec, List.getD_eq_getElem?_getD,
    Idx.add_lt_mul j.isLt i.isLt] using hv

/-- A flattened BLAS update gives the matrix linear combination. -/
theorem blockAxpy (h : RCLikeBlas.IsExact I) (x y z : ℕ)
    (hx : lookup f x = some (.scalar a)) (hy : lookup f y = some (.mat U))
    (hz : lookup f z = some (.mat V)) (dx : d[x]? = some 1)
    (dy : d[y]? = some (m * n)) (dz : d[z]? = some (m * n))
    (nz : z ≠ 0) (nx : x ≠ z) (ny : y ≠ z) (hd : IExp.evalList ρ.idx ds = some [m * n])
    (hi : Operand.evalList ρ ins = some [L.ptr x, L.ptr y, L.ptr z])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj Blas1Op.axpy) ds ins outs) f
      ((z, .mat (V + a • U)) :: f) := by
  intro τ s H
  refine (RCLikeBlas.writes_axpy h (alpha := a) hd hi ho
    (by simp [H.live dx, H.live dy, H.live dz]) (H.read hx dx) (H.read hy dy) (H.read hz dz)
    (Fp.disj_inBlock_of_ne (H.apart nx)) (.inl (Fp.disj_inBlock_of_ne (H.apart ny)))
    (.inr rfl) (H.room dz nz)).mono (H.cover dz nz) ?_
  intro t fr ht
  refine ⟨ht.1, H.put dz fr _ ?_⟩
  change Stored t _ _ (V + a • U)
  apply Stored.of_get
  intro i j
  have hij : j.val * m + i.val < m * n := by rw [mul_comm m n]; exact Idx.add_lt_mul j.isLt i.isLt
  have hu := packedEntry U i j
  have hv := packedEntry V i j
  simp [List.getD_eq_getElem?_getD, EntryCodec.scalar, Idx.add_lt_mul j.isLt i.isLt] at hu hv
  simpa [Value.words, List.getD_eq_getElem?_getD, hij, EntryCodec.scalar, hu, hv,
    Idx.add_lt_mul j.isLt i.isLt] using Store.get_of_readBlock ht.2 hij 0

/-- Copy a complete block. -/
theorem blockCopy (h : RCLikeBlas.IsExact I) (x z : ℕ) (hx : lookup f x = some (.mat U))
    (dx : d[x]? = some (m * n)) (dz : d[z]? = some (m * n)) (nz : z ≠ 0) (ne : x ≠ z)
    (hd : IExp.evalList ρ.idx ds = some [m * n]) (hi : Operand.evalList ρ ins = some [L.ptr x])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj Blas1Op.copy) ds ins outs) f ((z, .mat U) :: f) := by
  intro τ s H
  refine (RCLikeBlas.writes_copy h hd hi ho (by simp [H.live dx, H.live dz])
    (H.read hx dx) (.inl (Fp.disj_inBlock_of_ne (H.apart ne))) (H.room dz nz)).mono
    (H.cover dz nz) ?_
  exact fun _ fr ht => ⟨ht.1, H.put dz fr _ ht.2⟩

/-- Initialize the solution block. -/
theorem blockClear (h : ExactLocal I) (z m n : ℕ) (dz : d[z]? = some (m * n)) (nz : z ≠ 0) :
    Runs I L d (Env.frame [m * n] [L.ptr z]) clear f
      ((z, .mat (0 : Matrix (Fin m) (Fin n) ℝ)) :: f) := by
  intro τ s H
  refine (fillMap_writes_readBlock (v := ((0 : ℚ) : ℝ)) (h.scalar (.lit 0))
    (y := L.ptr z) (H.room dz nz)).mono (H.cover dz nz) ?_
  intro t fr ht
  refine ⟨ht.2, H.put dz fr _ ?_⟩
  change Stored t _ _ (0 : Matrix (Fin m) (Fin n) ℝ)
  apply Stored.of_get
  intro i j
  have hij : j.val * m + i.val < m * n := by rw [mul_comm m n]; exact Idx.add_lt_mul j.isLt i.isLt
  simpa [List.getD_eq_getElem?_getD, hij] using Store.get_of_readBlock ht.1 hij 0

/-- Transpose a stored block into another slot. -/
theorem blockTranspose (h : ExactLocal I) (x z : ℕ) (hx : lookup f x = some (.mat U))
    (dx : d[x]? = some (m * n)) (dz : d[z]? = some (n * m)) (nz : z ≠ 0) (ne : x ≠ z) :
    Runs I L d (Env.frame [m, n] [L.ptr x, L.ptr z]) transpose.body f
      ((z, .mat Uᴴ) :: f) := by
  intro τ s H
  have hu : Stored s (L.ptr x).1 (L.ptr x).2 U := H.read hx dx
  refine (transpose_writes (w := (L.ptr z).2) h hu (H.apart ne)
    (H.room dz nz)).mono (H.cover dz nz) ?_
  exact fun _ fr ht => ⟨ht.1, H.put dz fr _ ht.2⟩

/-- Compute a local Moore–Penrose inverse on scratch storage. -/
theorem blockInverse (h : ExactLocal I) (x z : ℕ) (hx : lookup f x = some (.mat U))
    (dx : d[x]? = some (m * n)) (dz : d[z]? = some (n * m)) (nz : z ≠ 0)
    (ho : (L.ptr z).2 = 0) :
    Runs I L d (Env.frame [m, n] [L.ptr x, L.ptr z]) pseudoinverse.body f
      ((z, .mat (pinv U)) :: f) := by
  intro τ s H
  have hu : Stored s (L.ptr x).1 (L.ptr x).2 U := H.read hx dx
  have hw := pseudoinverse_writes (τ := τ) h hu (H.live dx) (H.live dz)
    (by simpa [ho] using H.room dz nz)
  rw [← ho] at hw
  refine hw.mono (H.cover dz nz) ?_
  exact fun _ fr ht => ⟨ht.1, H.put dz fr _ ht.2⟩

/-- Multiply two stored blocks. -/
theorem blockProduct (h : ExactLocal I) (x y z : ℕ) {W : Matrix (Fin n) (Fin l) ℝ}
    (hx : lookup f x = some (.mat U)) (hy : lookup f y = some (.mat W))
    (dx : d[x]? = some (m * n)) (dy : d[y]? = some (n * l)) (dz : d[z]? = some (m * l))
    (nz : z ≠ 0) (hd : IExp.evalList ρ.idx ds = some [m, n, l])
    (hi : Operand.evalList ρ ins = some [L.ptr x, L.ptr y])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj ProductOp.mul) ds ins outs) f
      ((z, .mat (U * W)) :: f) := by
  intro τ s H
  have hu : Stored s (L.ptr x).1 (L.ptr x).2 U := H.read hx dx
  have hw : Stored s (L.ptr y).1 (L.ptr y).2 W := H.read hy dy
  refine (product_writes (z := (L.ptr z).1) (w := (L.ptr z).2) h hu hw hd hi ho
    (by simp [H.live dx, H.live dy, H.live dz]) (H.room dz nz)).mono (H.cover dz nz) ?_
  exact fun _ fr ht => ⟨ht.1, H.put dz fr _ ht.2⟩

/-- An entire search block is sent in one oracle call. -/
theorem blockForward (A : Matrix (Fin m) (Fin m) ℝ) [IsBatchedOracle I A]
    (x z : ℕ) (hx : lookup f x = some (.mat U)) (dx : d[x]? = some (m * n))
    (dz : d[z]? = some (m * n)) (nz : z ≠ 0) (hd : IExp.evalList ρ.idx ds = some [n])
    (hi : Operand.evalList ρ ins = some [L.ptr x])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj BatchedOperatorOp.forward) ds ins outs) f
      ((z, .mat (A * U)) :: f) := by
  intro τ s H
  have hu : Stored s (L.ptr x).1 (L.ptr x).2 U := H.read hx dx
  refine (SpectralKernels.forward_writes (A := A) (z := (L.ptr z).1) (w := (L.ptr z).2)
    hu hd hi ho (H.live dx) (H.live dz) (H.room dz nz)).mono (H.cover dz nz) ?_
  exact fun _ fr ht => ⟨ht.1, H.put dz fr _ ht.2⟩

end NLAlib.Krylov.OracleSolvers.Registers
