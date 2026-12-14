/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.OracleCompression

/-!
# Early truncation of the forward sketch

Truncate before reconstruction. The second RSVD batch uses only the retained columns.

## Main results

* `NLAlib.LowRank.Oracle.earlyRSVDFactors_writes` returns the projected matrix in factors.
* `NLAlib.LowRank.Oracle.earlyGNFactors_writes` retains a single joint batch.
-/

@[expose] public section

namespace NLAlib.LowRank.Oracle

open Ops Ops.RealKernels
open scoped Matrix

local notation "Op" => DenseSpectralOracleOp
local notation "MachineR" => Interp Op CmpTst ℝ
local notation "C" => EntryCodec.scalar ℝ

variable {m n l p : ℕ} {s : Mem ℝ} {I : MachineR} {τ : Tape ℝ}

local notation "ProgramR" => Routine Op CmpTst


variable {A : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin l) ℝ}
  {P : Matrix (Fin m) (Fin p) ℝ} {b o z : ℕ}

/-- Truncate the forward block and retain the full simultaneous adjoint answer. -/
def earlyGNFactors : ProgramR :=
  routine% [m, n, l, p, k] (X : n * l, P : m * p) → (B : m * p + p * n) {
    let Y ← alloc (m * l);
    let Z ← alloc (n * p);
    let E ← alloc (m * l);
    run (batchedGeneralizedNystrom : ProgramR) [m, n, l, p] (X, P, Y, Z);
    run truncate [m, l, k] (Y, E);
    run factor [m, n, l, p] (E, P, Z, B)
  }

/-- Both probes are chosen before reading the answers. -/
theorem earlyGNFactors_oracleCost (m n l p k : ℕ) :
    Count.oracleCost (stmtCost earlyGNFactors.body [m, n, l, p, k, 0, 0, 0]) = (1, l, p) := by
  simp [earlyGNFactors, stmtCost, IExp.evalList, IExp.eval,
    batchedGeneralizedNystrom_oracleCost]

/-- The product is $\mathsf{earlyTruncatedGN}(\mathbf{A},\mathbf{X},\mathbf{P},k)$,
the oblique projection using the truncated range sketch. -/
theorem earlyGNFactors_writes [ha : IsBatchedOracle I A] (h : ExactLocal I) (k : ℕ)
    {u j : ℕ} (hx : Stored s b o X) (hp : Stored s u j P)
    (hb : b < s.store.length) (hu : u < s.store.length)
    (hz : z < s.store.length) (hc : m * p + p * n ≤ s.store.len z) :
    Writes .total I τ earlyGNFactors.body
      (Env.frame [m, n, l, p, k] [(b, o), (u, j), (z, 0)]) (Store.inBlock z 0 (m * p + p * n))
      (fun t => t.pos = s.pos ∧ Factored t z p (earlyTruncatedGeneralizedNystrom A X P k)) s := by
  let a := s.store.length
  allocs_preserving [m * l, n * p, m * l]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, U, R, hU, hR, eq⟩
    exact ⟨pos, U, R, (he.readBlock hz _ _).trans hU, (he.readBlock hz _ _).trans hR, eq⟩
  intro t ht hl he
  change t.length = a + 3 at ht
  have h₀ : t.len a = m * l := hl 0 (by simp)
  have h₁ : t.len (a + 1) = n * p := hl 1 (by simp)
  have h₂ : t.len (a + 2) = m * l := hl 2 (by simp)
  change b < a at hb
  change u < a at hu
  change z < a at hz
  refine Writes.frame_seq_le (body := (batchedGeneralizedNystrom : Routine Op CmpTst).body)
    (d := [m, n, l, p]) (a := [(b, o), (u, j), (a, 0), (a + 1, 0)])
    (F := Store.inBlock a 0 (m * l) ⊔ Store.inBlock (a + 1) 0 (n * p))
    (P := fun v => v.pos = s.pos ∧ Stored v a 0 (A * X) ∧ Stored v (a + 1) 0 (Aᴴ * P))
    ?_ rfl rfl ?_ (sup_le (Fp.inBlock_le_sup_above le_rfl)
      (Fp.inBlock_le_sup_above (by omega))) ?_
  · refine writes_call_fn2 (ha.exact_call .both) (d := [l, p]) (a := [(b, o), (u, j)])
      (z₁ := (a, 0)) (z₂ := (a + 1, 0)) (l₁ := m * l) (l₂ := n * p)
      rfl rfl rfl rfl rfl trivial (Fp.disj_inBlock_of_ne (by omega)) ?_ ?_
      (BatchedOperatorOp.kernel_both A X P) ?_ ?_ ?_ ?_
    · simp [Mem.Live, ht]; omega
    · unfold Stored at hx hp
      simp [BatchedOperatorOp.kernel, Mem.readBlocks, he.readBlock hb, he.readBlock hu, hx, hp]
    · simp [EntryCodec.scalar, mul_comm]
    · simp [EntryCodec.scalar, mul_comm]
    · simp [h₀]
    · simp [h₁]
  · simp [Mem.Live, ht]; omega
  rintro v ev ⟨pos, hy, hv⟩
  have hp' := (hp.extend he hu).keep ev (by
    simp [Store.inBlock, hu.ne, show u ≠ a + 1 by omega])
  refine (truncate_writes (z := a + 2) h k hy ?_ ?_ ?_).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above (by omega)) ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht, ev.len_eq, h₂] <;> omega
  rintro w ew ⟨pw, hE⟩
  have hP := hp'.keep ew (by simp [Store.inBlock, show u ≠ a + 2 by omega])
  have hZ := hv.keep ew (by simp [Store.inBlock])
  refine ((factor_writes (b := z) h hE hP hZ ?_ ?_ ?_ ?_ ?_ (by omega)).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ew.length_eq, ev.length_eq, ht] <;> omega
  · simp [ew.len_eq, ev.len_eq, (he z hz).1, hc]
  · rintro _ _ ⟨pt, hB⟩
    rw [reconstruction, Matrix.conjTranspose_mul Aᴴ, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc _ _ A] at hB
    exact ⟨pt.trans (pw.trans pos), hB⟩

/-- Restricting to weighted leading columns preserves exactly the truncated range. -/
theorem rangeProjector_leading (Y : Matrix (Fin m) (Fin l) ℝ) (k : ℕ) :
    rangeProjector (Y * leadingV Y k) = rangeProjector (truncatedSVD Y k) := by
  have hv : HasOrthonormalCols (leadingV Y k) :=
    (isSVD_svdU_svdV Y).hasOrthonormalCols_right.submatrix (Equiv.refl _)
      (Fin.castLE_injective _)
  rw [← mul_leadingV_mul_conjTranspose]
  apply rangeProjector_inj.mpr
  apply le_antisymm
  · have eq := hv.mul_conjTranspose_mul_cancel_right (Y * leadingV Y k)
    conv_lhs => rw [← eq]
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

/-- The second batch uses weighted columns, so zero singular values add no directions. -/
def earlyRSVDFactors : ProgramR :=
  routine% [m, n, l, k] (X : n * l) →
      (B : m * (k - (k - (m - (m - l)))) + (k - (k - (m - (m - l)))) * n) {
    let Y ← alloc (m * l);
    let U ← alloc (m * (m - (m - l)));
    let S ← alloc (m - (m - l));
    let V ← alloc (l * (m - (m - l)));
    let F ← alloc (m * (k - (k - (m - (m - l)))));
    let Z ← alloc (n * (k - (k - (m - (m - l)))));
    call (Has.inj BatchedOperatorOp.forward) [l] (X) → (Y);
    call (Has.inj SpectralOp.svd) [m, l] (Y) → (U, S, V);
    call (Has.inj ProductOp.mul) [m, l, k - (k - (m - (m - l)))] (Y, V) → (F);
    call (Has.inj BatchedOperatorOp.adjoint) [k - (k - (m - (m - l)))] (F) → (Z);
    run factor [m, n, k - (k - (m - (m - l))), k - (k - (m - (m - l)))] (F, F, Z, B)
  }

/-- Only the clipped width is queried in the adjoint direction. -/
theorem earlyRSVDFactors_oracleCost (m n l k : ℕ) :
    Count.oracleCost (stmtCost earlyRSVDFactors.body [m, n, l, k, 0, 0]) =
      (2, l, retained m l k) := by
  have hsv : Count.oracleCost (Count.one (Has.inj SpectralOp.svd : Op) [m, l]
      (Tst := CmpTst)) = 0 := Count.oracleCost_local _ _ rfl
  have hmul (i : ℕ) : Count.oracleCost (Count.one (Has.inj ProductOp.mul : Op) [m, l, i]
      (Tst := CmpTst)) = 0 := Count.oracleCost_local _ _ rfl
  simp [earlyRSVDFactors, stmtCost, useCost, IExp.evalList, IExp.eval,
    BatchedOperatorOp.cost, clip, retained, thin, hsv, hmul]

/-- The product is $\mathsf{earlyTruncatedRSVD}(\mathbf{A},\mathbf{X},k)$,
the exact projection onto the range of the truncated sketch. -/
theorem earlyRSVDFactors_writes [IsBatchedOracle I A] (h : ExactLocal I) (k : ℕ)
    (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : m * retained m l k + retained m l k * n ≤ s.store.len z) :
    Writes .total I τ earlyRSVDFactors.body (Env.frame [m, n, l, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * retained m l k + retained m l k * n))
      (fun t => t.pos = s.pos ∧ Factored t z (retained m l k) (earlyTruncatedRSVD A X k)) s := by
  let a := s.store.length
  let d := thin m l
  let r := retained m l k
  have hr : k - (k - (m - (m - l))) = r := by simp [r, retained, thin, clip]
  allocs_preserving [m * l, m * d, d, l * d, m * r, n * r]
  · simp [IExp.evalList, IExp.eval, d, r, retained, thin, clip]
  · intro _ _ _ he ht
    rcases ht with ⟨pos, U, R, hU, hR, eq⟩
    exact ⟨pos, U, R, (he.readBlock hz _ _).trans hU, (he.readBlock hz _ _).trans hR, eq⟩
  intro u hu hl he
  change u.length = a + 6 at hu
  have h₀ : u.len a = m * l := hl 0 (by simp)
  have h₁ : u.len (a + 1) = m * d := hl 1 (by simp)
  have h₂ : u.len (a + 2) = d := hl 2 (by simp)
  have h₃ : u.len (a + 3) = l * d := hl 3 (by simp)
  have h₄ : u.len (a + 4) = m * r := hl 4 (by simp)
  have h₅ : u.len (a + 5) = n * r := hl 5 (by simp)
  change b < a at hb
  change z < a at hz
  refine (forward_writes (A := A) (z := a) (w := 0) (hx.extend he hb) rfl rfl rfl
    (by simp [hu]; omega) (by simp [hu]) (by simp [h₀])).seq_le
    (Fp.inBlock_le_sup_above le_rfl) ?_
  rintro v ev ⟨pv, hy⟩
  refine (svd_writes (z := a + 1) h hy rfl rfl rfl ?_ ?_ ?_ ?_ ?_).seq_le
    (le_trans (show Fp.above (a + 1) ≤ Fp.above a from fun _ _ hi => by
      change a + 1 ≤ _ at hi; exact le_trans (Nat.le_succ _) hi) le_sup_right) ?_
  all_goals try solve | simp [ev.length_eq, ev.len_eq, hu, h₁, h₂, h₃, d, thin]
  rintro w ew ⟨pw, _, _, hv⟩
  have hV : Stored w (a + 3) 0 (leadingV (A * X) k) :=
    Stored.of_get fun i j => hv.get i (Fin.castLE (min_le_right k _) j)
  have hy' := hy.keep ew (fun _ hh => (Nat.lt_succ_self a).not_ge hh)
  refine (product_writes (z := a + 4) (w := 0) h hy' hV ?_ rfl rfl ?_ ?_).seq_le
    (Fp.inBlock_le_sup_above (by omega)) ?_
  · exact congrArg (fun i => some [m, l, i]) hr
  · simp [Mem.Live, ew.length_eq, ev.length_eq, hu]
  · simp [ew.len_eq, ev.len_eq, h₄, r]
  rintro y ey ⟨py, hf⟩
  refine (adjoint_writes (A := A) (z := a + 5) (w := 0) hf ?_ rfl rfl ?_ ?_ ?_).seq_le
    (Fp.inBlock_le_sup_above (by omega)) ?_
  · exact congrArg (fun i => some [i]) hr
  · simp [ey.length_eq, ew.length_eq, ev.length_eq, hu]
  · simp [ey.length_eq, ew.length_eq, ev.length_eq, hu]
  · simp [ey.len_eq, ew.len_eq, ev.len_eq, h₅, r]
  rintro f ef ⟨pf, hZ⟩
  have hf' := hf.keep ef (by simp [Store.inBlock])
  refine ((factor_writes (b := z) h hf' hf' hZ ?_ ?_ ?_ ?_ ?_ (by omega)).in_frame
    ?_ rfl ?_).mono le_sup_left ?_
  all_goals try solve |
    simp [Mem.Live, ef.length_eq, ey.length_eq, ew.length_eq, ev.length_eq, hu] <;> omega
  · simpa [ef.len_eq, ey.len_eq, ew.len_eq, ev.len_eq, (he z hz).1, retained, thin] using hc
  · rintro _ _ ⟨pg, hB⟩
    rw [reconstruction, Matrix.conjTranspose_mul Aᴴ, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc _ _ A, mul_pinv_conjTranspose_mul_self_mul_conjTranspose,
      rangeProjector_leading] at hB
    exact ⟨pg.trans (pf.trans (py.trans (pw.trans pv))), hB⟩

end NLAlib.LowRank.Oracle
