/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.Registers
public import NLAlib.Matrix.Factorizations.OracleExecution

/-!
# Vector operations on solver buffers

The oracle is applied to one column at a time. The local BLAS operations
use the scalar model and preserve buffers outside their destination.

## Main results

* `NLAlib.Krylov.OracleSolvers.Registers.normalize_run` includes zero vectors.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers.Registers

open Ops Ops.RealKernels SpectralKernels
open scoped Matrix

variable {L : Layout} {d : List ℕ} {f : File} {m n : ℕ}
  {I : Interp DenseSpectralOracleOp CmpTst ℝ} {ρ : Env}
  {ins outs : List Operand} {ds : List IExp}
  {a : ℝ} {u v : Fin n → ℝ}

/-- Vector copy. -/
theorem copy (h : RCLikeBlas.IsExact I) (x z : ℕ) (hx : lookup f x = some (.vec u))
    (dx : d[x]? = some n) (dz : d[z]? = some n) (nz : z ≠ 0) (ne : x ≠ z)
    (hd : IExp.evalList ρ.idx ds = some [n]) (hi : Operand.evalList ρ ins = some [L.ptr x])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj Blas1Op.copy) ds ins outs) f ((z, .vec u) :: f) := by
  intro τ s H
  refine (RCLikeBlas.writes_copy h hd hi ho (by simp [H.live dx, H.live dz])
    (H.read hx dx) (.inl (Fp.disj_inBlock_of_ne (H.apart ne))) (H.room dz nz)).mono
    (H.cover dz nz) ?_
  exact fun _ fr ht => ⟨ht.1, H.put dz fr _ ht.2⟩

/-- Accumulate a scaled vector in place. -/
theorem axpy (h : RCLikeBlas.IsExact I) (x y z : ℕ) (hx : lookup f x = some (.scalar a))
    (hy : lookup f y = some (.vec u)) (hz : lookup f z = some (.vec v))
    (dx : d[x]? = some 1) (dy : d[y]? = some n) (dz : d[z]? = some n)
    (nz : z ≠ 0) (nx : x ≠ z) (ny : y ≠ z) (hd : IExp.evalList ρ.idx ds = some [n])
    (hi : Operand.evalList ρ ins = some [L.ptr x, L.ptr y, L.ptr z])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj Blas1Op.axpy) ds ins outs) f
      ((z, .vec (v + a • u)) :: f) := by
  intro τ s H
  refine (RCLikeBlas.writes_axpy h (alpha := a) hd hi ho
    (by simp [H.live dx, H.live dy, H.live dz]) (H.read hx dx) (H.read hy dy) (H.read hz dz)
    (Fp.disj_inBlock_of_ne (H.apart nx)) (.inl (Fp.disj_inBlock_of_ne (H.apart ny)))
    (.inr rfl) (H.room dz nz)).mono (H.cover dz nz) ?_
  intro t fr ht
  refine ⟨ht.1, H.put dz fr _ ?_⟩
  simpa [Value.words, List.getD_eq_getElem?_getD, Pi.add_def, Pi.smul_def] using ht.2

/-- Subtract a scaled vector in place. -/
theorem subtract (h : RCLikeBlas.IsExact I) (x y z : ℕ) (hx : lookup f x = some (.scalar (-a)))
    (hy : lookup f y = some (.vec u)) (hz : lookup f z = some (.vec v))
    (dx : d[x]? = some 1) (dy : d[y]? = some n) (dz : d[z]? = some n)
    (nz : z ≠ 0) (nx : x ≠ z) (ny : y ≠ z) (hd : IExp.evalList ρ.idx ds = some [n])
    (hi : Operand.evalList ρ ins = some [L.ptr x, L.ptr y, L.ptr z])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj Blas1Op.axpy) ds ins outs) f
      ((z, .vec (v - a • u)) :: f) := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact axpy h x y z hx hy hz dx dy dz nz nx ny hd hi ho

/-- Real scalar product. -/
theorem dot (h : RCLikeBlas.IsExact I) (x y z : ℕ)
    (hx : lookup f x = some (.vec u)) (hy : lookup f y = some (.vec v))
    (dx : d[x]? = some n) (dy : d[y]? = some n) (dz : d[z]? = some 1)
    (nz : z ≠ 0) (nx : z ≠ x) (ny : z ≠ y) (hd : IExp.evalList ρ.idx ds = some [n])
    (hi : Operand.evalList ρ ins = some [L.ptr x, L.ptr y])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj Blas1Op.dot) ds ins outs) f
      ((z, .scalar (u ⬝ᵥ v)) :: f) := by
  intro τ s H
  refine (RCLikeBlas.writes_dot h hd hi ho (by simp [H.live dx, H.live dy, H.live dz])
    (H.read hx dx) (H.read hy dy) (Fp.disj_inBlock_of_ne (H.apart nx))
    (Fp.disj_inBlock_of_ne (H.apart ny)) (H.room dz nz)).mono (H.cover dz nz) ?_
  intro t fr ht
  refine ⟨ht.1, H.put dz fr _ ?_⟩
  simpa [Value.words, RCLikeBlas.dot_ofFn, dotProduct] using ht.2

/-- Zero initialization with the scalar literal loop. -/
theorem clear_run (h : ExactLocal I) (z n : ℕ) (dz : d[z]? = some n) (nz : z ≠ 0) :
    Runs I L d (Env.frame [n] [L.ptr z]) clear f
      ((z, .vec (0 : Fin n → ℝ)) :: f) := by
  intro τ s H
  refine (fillMap_writes_readBlock (v := ((0 : ℚ) : ℝ)) (h.scalar (.lit 0))
    (y := L.ptr z) (H.room dz nz)).mono (H.cover dz nz) ?_
  intro t fr ht
  refine ⟨ht.2, H.put dz fr _ ?_⟩
  simpa [Value.words, Pi.zero_def, List.ofFn_const] using ht.1

/-- Guarded normalization records the original norm, including at breakdown. -/
theorem normalize_run (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) (x z : ℕ)
    (hx : lookup f x = some (.vec u)) (dx : d[x]? = some n) (dz : d[z]? = some 1)
    (nz : z ≠ 0) (nx : x ≠ 0) (ne : z ≠ x) :
    Runs I L d (Env.frame [n] [L.ptr x, L.ptr z]) normalizeVector f
      ((x, .vec (unitVector u)) :: (z, .scalar (magnitude u)) ::
        (z, .scalar (u ⬝ᵥ u)) :: f) := by
  unfold normalizeVector
  refine Runs.seq (dot hB x x z hx hx dx dx dz nz ne ne rfl rfl rfl) ?_
  refine Runs.seq (root h z z (a := u ⬝ᵥ u) (by simp [lookup]) dz dz nz rfl rfl) ?_
  refine branch h z (a := magnitude u) (by simp [lookup, magnitude]) dz rfl ?_ ?_
  · intro _ τ s H
    have hu := H.read (i := x) (v := .vec u) (by simp [lookup, Ne.symm ne, hx]) dx
    have ha := H.read (i := z) (v := .scalar (magnitude u)) (by simp [lookup, magnitude]) dz
    refine (RCLikeBlas.writes_scal hB (alpha := magnitude u) rfl rfl rfl
      (by simp [H.live dx, H.live dz]) ha hu (Fp.disj_inBlock_of_ne (H.apart ne))
      (.inr rfl) (H.room dx nx)).mono (H.cover dx nx) ?_
    intro t fr ht
    refine ⟨ht.1, H.put dx fr _ ?_⟩
    simpa [Value.words, List.getD_eq_getElem?_getD, unitVector, Pi.smul_def,
      div_eq_mul_inv, mul_comm] using ht.2
  · intro hn τ s H
    have he : magnitude u = 0 := le_antisymm (le_of_not_gt hn) (Real.sqrt_nonneg _)
    have hu : u = 0 := by simpa [he] using (magnitude_smul_unitVector u).symm
    refine (Writes.skip ?_).mono bot_le (fun _ _ ht => ht)
    refine ⟨rfl, H.put dx (Store.EqOff.refl _ _) _ ?_⟩
    simpa [Value.words, unitVector, hu] using
      H.read (i := x) (v := .vec u) (by simp [lookup, Ne.symm ne, hx]) dx

/-- Exact single-column forward product. -/
theorem forward (A : Matrix (Fin m) (Fin n) ℝ) [IsBatchedOracle I A]
    (x z : ℕ) {w : Fin n → ℝ} (hx : lookup f x = some (.vec w))
    (dx : d[x]? = some n) (dz : d[z]? = some m) (nz : z ≠ 0)
    (hd : IExp.evalList ρ.idx ds = some [1]) (hi : Operand.evalList ρ ins = some [L.ptr x])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj BatchedOperatorOp.forward) ds ins outs) f
      ((z, .vec (A *ᵥ w)) :: f) := by
  intro τ s H
  have hw := Arnoldi.storedColumn (μ := s) (B := L.ptr x) (b := w) (H.read hx dx)
  refine (SpectralKernels.forward_writes (A := A) (z := (L.ptr z).1) (w := (L.ptr z).2)
    hw hd hi ho (H.live dx) (H.live dz) (by simpa using H.room dz nz)).mono ?_ ?_
  · simpa [Layout.block] using H.cover dz nz
  intro t fr ht
  exact ⟨ht.1, H.put dz (by simpa [Layout.block] using fr) _ (Arnoldi.readColumn ht.2)⟩

/-- Exact single-column adjoint product. -/
theorem adjoint (A : Matrix (Fin m) (Fin n) ℝ) [IsBatchedOracle I A]
    (x z : ℕ) {w : Fin m → ℝ} (hx : lookup f x = some (.vec w))
    (dx : d[x]? = some m) (dz : d[z]? = some n) (nz : z ≠ 0)
    (hd : IExp.evalList ρ.idx ds = some [1]) (hi : Operand.evalList ρ ins = some [L.ptr x])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj BatchedOperatorOp.adjoint) ds ins outs) f
      ((z, .vec (Aᴴ *ᵥ w)) :: f) := by
  intro τ s H
  have hw := Arnoldi.storedColumn (μ := s) (B := L.ptr x) (b := w) (H.read hx dx)
  refine (SpectralKernels.adjoint_writes (A := A) (z := (L.ptr z).1) (w := (L.ptr z).2)
    hw hd hi ho (H.live dx) (H.live dz) (by simpa using H.room dz nz)).mono ?_ ?_
  · simpa [Layout.block] using H.cover dz nz
  intro t fr ht
  exact ⟨ht.1, H.put dz (by simpa [Layout.block] using fr) _ (Arnoldi.readColumn ht.2)⟩

end NLAlib.Krylov.OracleSolvers.Registers
