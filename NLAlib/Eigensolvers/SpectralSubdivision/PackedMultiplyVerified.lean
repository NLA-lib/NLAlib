/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Scalar
public import NLAlib.Matrix.FinitePrecision.StoredProducts
public import NLAlib.Ops.Blas.MatrixCorrect

/-!
# Execution of the alias-safe scalar matrix product

## Main results

* `NLAlib.SpectralSubdivision.linked_isMatrixMul` proves that the scalar program computes
  `NLAlib.SpectralSubdivision.packedProductMap`, including when an output aliases an input.
-/
@[expose] public section
namespace NLAlib.SpectralSubdivision

open Ops
/-- Embed scalar arithmetic in the sampled scalar and index instruction set. -/
local instance packedMultiplyScalarOps : Has ScalarOp ScalarOperation :=
  Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance

/-- The word-level product computed by the linked matrix multiplication call. -/
noncomputable def packedProductMap (M : Machine ℝ) : MatMulMap (ℝ × ℝ) := fun A B =>
  (matMulWord M (decodeMatrix id A) (decodeMatrix id B)).map fun z => (z.re, z.im)

private theorem eval_packedMultiply {M : Machine ℝ}
    {I : Interp ScalarOperation ScalarIndex.Queries ℝ} (hS : IsScalar M I)
    {m p n : ℕ} {x y z : ℕ × ℕ} {τ : Tape ℝ} {s : Mem ℝ}
    {A : Matrix (Fin m) (Fin p) ℂ} {B : Matrix (Fin p) (Fin n) ℂ}
    (live : s.Live [x, y, z]) (hx : HoldsMatrix x A s.store) (hy : HoldsMatrix y B s.store)
    (room : z.2 + 2 * (m * n) ≤ s.store.len z.1) :
    eval I τ packedMultiply (Env.frame [m, p, n] [x, y, z]) s =
      some (s.updBlock z (matrixWords (matMulWord M A B))) := by
  let N := s.store.length
  let t := (N, 0)
  let v : Mem ℝ := ⟨s.store.push (2 * (m * n)), s.pos⟩
  let ρ := (Env.frame [m, p, n] [x, y, z]).pushBuf N
  obtain ⟨xl, yl, zl, _⟩ : x.1 < N ∧ y.1 < N ∧ z.1 < N ∧ True := by
    simpa [Mem.Live, N] using live
  have len : v.store.length = N + 1 := by simp [v, N]
  have below := Store.below_push s.store (2 * (m*n))
  have d {a b : ℕ × ℕ} {i j : ℕ} (ne : a.1 ≠ b.1) :
      Fp.Disj (Store.inBlock a.1 a.2 i) (Store.inBlock b.1 b.2 j) := by
    intro k _ ha hb
    exact ne (ha.1.symm.trans hb.1)
  have lmul : v.Live [x, y, t] := by simp [Mem.Live, t, len]; omega
  have bound : t.2 + 2 * (m*n) ≤ v.store.len t.1 := by simp [v, t, N]
  have mul := matMulOn_writes_word (τ := τ) hS (hx.of_below below xl) (hy.of_below below yl)
    lmul bound (d (show x.1 ≠ N from xl.ne)) (d (show y.1 ≠ N from yl.ne))
  have framed := mul.in_frame (ρ := ρ)
    (ds := [.var 0, .var 1, .var 2, .var 0, .var 1, .var 0, .const 0])
    (args := [⟨0, .var 3⟩, ⟨1, .var 4⟩, ⟨3, .const 0⟩]) rfl rfl lmul
  obtain ⟨v₁, e₁, f₁, pos₁, product⟩ := wp_total_iff.mp framed
  have lcopy : v₁.Live [t, z] := by simp [Mem.Live, t, f₁.length_eq, len]; omega
  have zr : z.2 + 2 * (m*n) ≤ v₁.store.len z.1 := by
    rw [f₁.len_eq, (below z.1 zl).1]
    exact room
  have cp := PairMatrix.copy_writes (τ := τ) hS lcopy (d (show N ≠ z.1 from zl.ne'))
    (by simpa only [HoldsMatrix, Nat.mul_comm n m] using product) zr
  have framedCp := cp.in_frame (ρ := ρ) (ds := [.var 0, .var 2])
    (args := [⟨3, .const 0⟩, ⟨2, .var 5⟩]) rfl rfl lcopy
  obtain ⟨v₂, e₂, f₂, pos₂, written⟩ := wp_total_iff.mp framedCp
  have f : Store.EqOff (Store.inBlock z.1 z.2 (2 * (m*n)) ⊔ Store.inBuf N) v.store v₂.store :=
    (f₁.mono (fun _ _ h => Or.inr h.1)).trans (f₂.mono (fun _ _ h => Or.inl h))
  have final := f.pop.eq_updBlock (by
    rw [(Store.below_pop (f₂.length_eq.trans (f₁.length_eq.trans len))).readBlock zl]
    exact written)
  unfold packedMultiply
  change (eval I τ _ ρ (⟨s.store.push (2*m*n), s.pos⟩ : Mem ℝ)).map _ = _
  rw [Nat.mul_assoc]
  change ((eval I τ _ ρ v).bind (eval I τ _ ρ)).map _ = _
  rw [e₁, Option.bind_some]
  change (eval I τ (.frame [.var 0, .var 2] [⟨3, .const 0⟩, ⟨2, .var 5⟩]
    PairMatrix.copy) ρ v₁).map _ = _
  rw [e₂, Option.map_some]
  change some (Mem.mk v₂.store.pop v₂.pos) = some (Mem.mk _ _)
  rw [final, pos₂, pos₁]

/-- Expanding the supplied product into scalar instructions implements the stored classical
product for every dimension tuple and any admitted aliasing of input and output blocks. -/
theorem linked_isMatrixMul {M : Machine ℝ} {I : Interp ScalarOperation ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) :
    IsMatrixMul (EntryCodec.pair ℝ) (packedProductMap M) (I.link scalarTable) := by
  refine Interp.Satisfies.of_callS ?_
  rintro d ins outs τ μ ⟨hnd, -, hn⟩
  obtain ⟨live, ⟨xs, hxs, ys, hys, hlen⟩, room⟩ := hn rfl
  change d.length = 3 at hnd
  obtain ⟨m, p, n, rfl⟩ := List.length_eq_three.mp hnd
  change μ.readBlocks ins [p*m*2, n*p*2] = some xs at hxs
  obtain ⟨x, y, as, bs, rfl, readA, readB, rfl⟩ := Mem.readBlocks_two hxs
  change μ.Room outs [n*m*2] at room
  have lens := room.length_eq
  rcases outs with _ | ⟨z, _ | ⟨_, _⟩⟩ <;> try (simp at lens; done)
  let C := EntryCodec.pair ℝ
  let A := C.matrix m p as
  let B := C.matrix p n bs
  have input {i j : ℕ} {t : ℕ × ℕ} {ws : List ℝ}
      (h : μ.store.readBlock t.1 t.2 (j*i*2) = some ws) :
      HoldsMatrix t (decodeMatrix id (C.matrix i j ws)) μ.store := by
    have words : matrixWords (decodeMatrix id (C.matrix i j ws)) = ws :=
      C.packFinMatrix_matrix i j ws (Store.length_of_readBlock h)
    rw [HoldsMatrix, words, Nat.mul_comm 2]
    exact h
  have zr : z.2 + 2 * (m*n) ≤ μ.store.len z.1 := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using room.1
  have raw := eval_packedMultiply (τ := τ) hS live (input readA) (input readB) zr
  have call := Interp.link_callS_inl I (T := scalarTable) (o := DenseOp.matrix .mul)
    (E := ⟨3, 2, 1, packedMultiply⟩) rfl [m, p, n] [x, y] [z] τ μ
  simp only [live, if_true] at call
  have words : ys = [matrixWords (matMulWord M (decodeMatrix id A) (decodeMatrix id B))] :=
    (Option.some.inj hys).symm
  subst ys
  refine ⟨_, call.trans raw, [as, bs], hxs, room, _, hlen, hys, ?_⟩
  rfl

end NLAlib.SpectralSubdivision
