/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Blas.MatrixUpdate

/-!
# Scalar BLAS matrix multiplication for a Schur complement

This specialization of GEMM computes the update with untransposed factors, coefficient
minus one, and destination coefficient one. Each operand has its own base address and
leading dimension. A zero inner or output dimension is an immediate return. The general
case packs the two input views before changing the destination, using
`NLAlib.Ops.ScalarMatrix.update` for all arithmetic and memory accesses.

## Main results

* `run_empty` returns the original memory without reading an operand.
* `run_nonempty` gives the actual computed words and the destination-only memory frame.
-/

@[expose] public section

namespace NLAlib.Blas.Gemm

open Ops

/-- The three potentially shared-buffer column-major views for a Schur update. -/
structure View where
  /-- Rows of the left factor and destination. -/
  rows : ℕ
  /-- Columns of the left factor and rows of the right factor. -/
  inner : ℕ
  /-- Columns of the right factor and destination. -/
  cols : ℕ
  /-- Buffer and base word of the left factor. -/
  a : ℕ × ℕ
  /-- Leading dimension of the left factor. -/
  lda : ℕ
  /-- Buffer and base word of the right factor. -/
  b : ℕ × ℕ
  /-- Leading dimension of the right factor. -/
  ldb : ℕ
  /-- Buffer and base word of the destination. -/
  c : ℕ × ℕ
  /-- Leading dimension of the destination. -/
  ldc : ℕ

/-- The matrix product needs no work with zero dimensions and unit destination coefficient. -/
def View.empty (v : View) : Prop := v.rows = 0 ∨ v.inner = 0 ∨ v.cols = 0

instance (v : View) : Decidable v.empty :=
  inferInstanceAs (Decidable (v.rows = 0 ∨ v.inner = 0 ∨ v.cols = 0))

variable {K Op Tst : Type} [Has ScalarOp Op]

/-- Run the scoped scalar correction with GEMM's unit-coefficient quick return. -/
def run (v : View) (I : Interp Op Tst K) (τ : Tape K) (m : Mem K) : Option (Mem K) :=
  if v.empty then some m else
    eval I τ (ScalarMatrix.update (Op := Op) (Tst := Tst)).body
      (Env.frame [v.rows, v.inner, v.cols, v.lda, v.ldb, v.ldc] [v.a, v.b, v.c, v.c]) m

/-- Empty output and empty reduction both preserve every word and the tape position. -/
theorem run_empty (v : View) (I : Interp Op Tst K) (τ : Tape K) (m : Mem K) (he : v.empty) :
    run v I τ m = some m := by simp [run, he]

/-- The complete physical execution changes only the active destination cells and returns
the word specification of the scalar correction. The three views can use one backing buffer. -/
theorem run_nonempty [Inhabited K] (v : View) {M : Machine K} {I : Interp Op Tst K}
    (hI : IsScalar M I) {τ : Tape K} {m : Mem K} {as bs cs : List K}
    (hp : 0 < v.rows ∧ 0 < v.inner ∧ 0 < v.cols) (hl : m.Live [v.a, v.b, v.c])
    (ha : m.store.readView v.a.1 v.a.2 ⟨v.rows, some (v.inner, v.lda)⟩ = some as)
    (hb : m.store.readView v.b.1 v.b.2 ⟨v.inner, some (v.cols, v.ldb)⟩ = some bs)
    (hc : m.store.readView v.c.1 v.c.2 ⟨v.rows, some (v.cols, v.ldc)⟩ = some cs)
    (hld : v.rows ≤ v.ldc) :
    ∃ μ, run v I τ m = some μ ∧
      m.store.EqOff (Fp.inView v.c.1 v.c.2 ⟨v.rows, some (v.cols, v.ldc)⟩) μ.store ∧
      μ.pos = m.pos ∧ ∃ ts, μ.store.readView v.c.1 v.c.2 ⟨v.rows, some (v.cols, v.ldc)⟩ =
        some ts ∧ (ScalarMatrix.updateSpec M).post
          [v.rows, v.inner, v.cols, v.lda, v.ldb, v.ldc] (τ.shift m.pos) [as, bs, cs] [ts] := by
  have hne : ¬ v.empty := by unfold View.empty; omega
  simpa only [run, if_neg hne] using
    (wp_total_iff.mp (ScalarMatrix.update_writes (τ := τ) hI hl ha hb hc (fun _ => hld)))

end NLAlib.Blas.Gemm
