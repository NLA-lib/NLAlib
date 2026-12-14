/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.OracleKrylov

/-!
# Late rank truncation after an oracle approximation

Each routine stores the completed approximation in a scratch buffer before
taking its thin SVD. The final step reads no entries of the hidden matrix.

## Main results

* `NLAlib.LowRank.Oracle.truncatedRSVD_writes` covers `rsvd`.
* `NLAlib.LowRank.Oracle.truncatedRSI_writes` covers `rsi`.
* `NLAlib.LowRank.Oracle.truncatedRBKI_writes` covers `rbki`.
* `NLAlib.LowRank.Oracle.truncatedNystromSI_writes` covers `nystromSI`.
* `NLAlib.LowRank.Oracle.truncatedNystromBKI_writes` covers `nystromBKI`.
-/

@[expose] public section

namespace NLAlib.LowRank.Oracle

open Ops Ops.RealKernels
open scoped Matrix

local notation "Op" => DenseSpectralOracleOp
local notation "MachineR" => Interp Op CmpTst ℝ

variable {m n l p : ℕ} {s : Mem ℝ} {I : MachineR} {τ : Tape ℝ}
open scoped MatrixOrder

variable {X : Matrix (Fin n) (Fin l) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {H : Matrix (Fin n) (Fin n) ℝ} {b o z : ℕ}

/-- Complete randomized SVD and truncate the resulting matrix. -/
def truncatedRSVD : Routine Op CmpTst :=
  routine% [m, n, l, k] (X : n * l) → (B : m * n) {
    let F ← alloc (m * n);
    run rsvd [m, n, l] (X, F);
    run truncate [m, n, k] (F, B)
  }

/-- Oracle budget including the final rank truncation. -/
theorem truncatedRSVD_oracleCost (m n l k : ℕ) :
    Count.oracleCost (stmtCost truncatedRSVD.body [m, n, l, k, 0, 0]) =
      (2, l, l) := by
  simp [truncatedRSVD, stmtCost, IExp.evalList, IExp.eval, rsvd_oracleCost]

/-- Apply the local rank cap after the approximation is complete.
The output buffer holds $[\mathsf{rsvd}(\mathbf{A},\mathbf{X})]_k$. -/
theorem truncatedRSVD_writes [IsBatchedOracle I A] (h : ExactLocal I)
    (k : ℕ) (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : m * n ≤ s.store.len z) :
    Writes .total I τ truncatedRSVD.body (Env.frame [m, n, l, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0
        (truncatedSVD (NLAlib.rsvd A X) k)) s := by
  allocs_preserving [m * n]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz _ _).trans ht.2⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = m * n := hl 0 (by simp)
  refine (rsvd_writes (A := A) (z := s.store.length) h
    (hx.extend he hb) ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((truncate_writes (z := z) h k hB ?_ ?_ ?_).in_frame rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp [ev.len_eq, (he z hz).1, hc]
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Complete subspace iteration and truncate the resulting matrix. -/
def truncatedRSI : Routine Op CmpTst :=
  routine% [m, n, l, q, k] (X : n * l) → (B : m * n) {
    let F ← alloc (m * n);
    run rsi [m, n, l, q] (X, F);
    run truncate [m, n, k] (F, B)
  }

/-- Oracle budget including the final rank truncation. -/
theorem truncatedRSI_oracleCost (m n l q k : ℕ) :
    Count.oracleCost (stmtCost truncatedRSI.body [m, n, l, q, k, 0, 0]) =
      (2 * (q + 1), (q + 1) * l, (q + 1) * l) := by
  simp [truncatedRSI, stmtCost, IExp.evalList, IExp.eval, rsi_oracleCost]

/-- Apply the local rank cap after the approximation is complete.
Output $[\mathsf{rsvd}(\mathbf{A},(\mathbf{A}^{\mathsf{T}}\mathbf{A})^q\mathbf{X})]_k$. -/
theorem truncatedRSI_writes [IsBatchedOracle I A] (h : ExactLocal I)
    (q k : ℕ) (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : m * n ≤ s.store.len z) :
    Writes .total I τ truncatedRSI.body (Env.frame [m, n, l, q, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0
        (truncatedSVD (NLAlib.rsvd A ((Aᴴ * A) ^ q * X)) k)) s := by
  allocs_preserving [m * n]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz _ _).trans ht.2⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = m * n := hl 0 (by simp)
  refine (rsi_writes (A := A) (z := s.store.length) h q
    (hx.extend he hb) ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((truncate_writes (z := z) h k hB ?_ ?_ ?_).in_frame rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp [ev.len_eq, (he z hz).1, hc]
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Complete block Krylov iteration and truncate the resulting matrix. -/
def truncatedRBKI : Routine Op CmpTst :=
  routine% [m, n, l, q, k] (X : n * l) → (B : m * n) {
    let F ← alloc (m * n);
    run rbki [m, n, l, q] (X, F);
    run truncate [m, n, k] (F, B)
  }

/-- Oracle budget including the final rank truncation. -/
theorem truncatedRBKI_oracleCost (m n l q k : ℕ) :
    Count.oracleCost (stmtCost truncatedRBKI.body [m, n, l, q, k, 0, 0]) =
      (2 * q, q * l, q * l) := by
  simp [truncatedRBKI, stmtCost, IExp.evalList, IExp.eval, rbki_oracleCost]

/-- Apply the local rank cap after the approximation is complete.
The output buffer holds $[\mathsf{rbki}(\mathbf{A},\mathbf{X},q)]_k$. -/
theorem truncatedRBKI_writes [IsBatchedOracle I A] (h : ExactLocal I)
    (q k : ℕ) (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : m * n ≤ s.store.len z) :
    Writes .total I τ truncatedRBKI.body (Env.frame [m, n, l, q, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0
        (truncatedSVD (NLAlib.rbki A X q) k)) s := by
  allocs_preserving [m * n]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz _ _).trans ht.2⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = m * n := hl 0 (by simp)
  refine (rbki_writes (A := A) (z := s.store.length) h q
    (hx.extend he hb) ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((truncate_writes (z := z) h k hB ?_ ?_ ?_).in_frame rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp [ev.len_eq, (he z hz).1, hc]
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Complete Nyström subspace iteration and truncate the resulting matrix. -/
def truncatedNystromSI : Routine Op CmpTst :=
  routine% [n, l, q, k] (X : n * l) → (B : n * n) {
    let F ← alloc (n * n);
    run nystromSI [n, l, q] (X, F);
    run truncate [n, n, k] (F, B)
  }

/-- Oracle budget including the final rank truncation. -/
theorem truncatedNystromSI_oracleCost (n l q k : ℕ) :
    Count.oracleCost (stmtCost truncatedNystromSI.body [n, l, q, k, 0, 0]) =
      (q + 1, (q + 1) * l, 0) := by
  simp [truncatedNystromSI, stmtCost, IExp.evalList, IExp.eval, nystromSI_oracleCost]

/-- Apply the local rank cap after the approximation is complete.
The output buffer holds $[\mathsf{nystrom}(\mathbf{H},\mathbf{H}^q\mathbf{X})]_k$. -/
theorem truncatedNystromSI_writes [IsBatchedOracle I H] (h : ExactLocal I)
    (hH : H.IsHermitian) (q k : ℕ) (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : n * n ≤ s.store.len z) :
    Writes .total I τ truncatedNystromSI.body (Env.frame [n, l, q, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (n * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0
        (truncatedSVD (NLAlib.nystrom H (H ^ q * X)) k)) s := by
  allocs_preserving [n * n]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz _ _).trans ht.2⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = n * n := hl 0 (by simp)
  refine (nystromSI_writes (z := s.store.length) h hH q
    (hx.extend he hb) ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((truncate_writes (z := z) h k hB ?_ ?_ ?_).in_frame rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp [ev.len_eq, (he z hz).1, hc]
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Complete Nyström block Krylov iteration and truncate the resulting matrix. -/
def truncatedNystromBKI : Routine Op CmpTst :=
  routine% [n, l, q, k] (X : n * l) → (B : n * n) {
    let F ← alloc (n * n);
    run nystromBKI [n, l, q] (X, F);
    run truncate [n, n, k] (F, B)
  }

/-- Oracle budget including the final rank truncation. -/
theorem truncatedNystromBKI_oracleCost (n l q k : ℕ) :
    Count.oracleCost (stmtCost truncatedNystromBKI.body [n, l, q, k, 0, 0]) =
      (q, q * l, 0) := by
  simp [truncatedNystromBKI, stmtCost, IExp.evalList, IExp.eval, nystromBKI_oracleCost]

/-- Apply the local rank cap after the approximation is complete.
The output buffer holds $[\mathsf{nystromBKI}(\mathbf{H},\mathbf{X},q)]_k$. -/
theorem truncatedNystromBKI_writes [IsBatchedOracle I H] (h : ExactLocal I)
    (hH : H.PosSemidef) (q k : ℕ) (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : n * n ≤ s.store.len z) :
    Writes .total I τ truncatedNystromBKI.body (Env.frame [n, l, q, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (n * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0
        (truncatedSVD (NLAlib.nystromBKI H X q) k)) s := by
  allocs_preserving [n * n]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz _ _).trans ht.2⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = n * n := hl 0 (by simp)
  refine (nystromBKI_writes (z := s.store.length) h hH q
    (hx.extend he hb) ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((truncate_writes (z := z) h k hB ?_ ?_ ?_).in_frame rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp [ev.len_eq, (he z hz).1, hc]
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

end NLAlib.LowRank.Oracle
