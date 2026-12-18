/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.SpectralExecution
public import NLAlib.Ops.Profiles.BatchedOracle

/-!
# Batched products on stored real matrices

Krylov and low-rank routines use the same column-major layout for oracle calls
and local spectral operations. The oracle determines the matrix in every product.

## Main results

* `NLAlib.SpectralKernels.forward_writes` applies the operator to a block.
* `NLAlib.SpectralKernels.adjoint_writes` applies its adjoint.
-/

@[expose] public section

namespace NLAlib.SpectralKernels

open Ops Ops.RealKernels
open scoped Matrix

variable {m n l : ℕ} {s : Mem ℝ} {I : Interp DenseSpectralOracleOp CmpTst ℝ} {τ : Tape ℝ}
  {A : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin l) ℝ} {b o z w : ℕ}
  {ρ : Env} {ds : List IExp} {ins outs : List Operand}

/-- One exact forward batch on a stored block. -/
theorem forward_writes [h : IsBatchedOracle I A]
    (hx : Stored s b o X)
    (hd : IExp.evalList ρ.idx ds = some [l])
    (ha : Operand.evalList ρ ins = some [(b, o)])
    (hb : Operand.evalList ρ outs = some [(z, w)])
    (hl : b < s.store.length) (hz : z < s.store.length) (hc : w + m * l ≤ s.store.len z) :
    Writes .total I τ (.call (Has.inj BatchedOperatorOp.forward) ds ins outs) ρ
      (Store.inBlock z w (m * l)) (fun t => t.pos = s.pos ∧ Stored t z w (A * X)) s := by
  unfold Stored at *
  refine writes_call_fn1 (h.exact_call .forward) (z := (z, w))
    hd ha hb rfl rfl trivial ?_ ?_ (BatchedOperatorOp.kernel_forward A X) ?_ hc
  · simp [Mem.Live, hl, hz]
  · simp [BatchedOperatorOp.kernel, Mem.readBlocks, hx]
  · simp [EntryCodec.scalar, mul_comm]

/-- One exact adjoint batch on a stored block. -/
theorem adjoint_writes [h : IsBatchedOracle I A]
    {Y : Matrix (Fin m) (Fin l) ℝ} (hx : Stored s b o Y)
    (hd : IExp.evalList ρ.idx ds = some [l])
    (ha : Operand.evalList ρ ins = some [(b, o)])
    (hb : Operand.evalList ρ outs = some [(z, w)])
    (hl : b < s.store.length) (hz : z < s.store.length) (hc : w + n * l ≤ s.store.len z) :
    Writes .total I τ (.call (Has.inj BatchedOperatorOp.adjoint) ds ins outs) ρ
      (Store.inBlock z w (n * l)) (fun t => t.pos = s.pos ∧ Stored t z w (Aᴴ * Y)) s := by
  unfold Stored at *
  refine writes_call_fn1 (h.exact_call .adjoint) (z := (z, w))
    hd ha hb rfl rfl trivial ?_ ?_ (BatchedOperatorOp.kernel_adjoint A Y) ?_ hc
  · simp [Mem.Live, hl, hz]
  · simp [BatchedOperatorOp.kernel, Mem.readBlocks, hx]
  · simp [EntryCodec.scalar, mul_comm]

end NLAlib.SpectralKernels
