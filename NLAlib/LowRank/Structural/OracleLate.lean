/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.OracleEarly
public import NLAlib.LowRank.Structural.OracleKrylov

/-!
# Late truncation of factored oracle outputs

Compress only after completing the approximation. The local computation leaves the
pass count and both directional query counts unchanged.

## Main results

* `NLAlib.LowRank.Oracle.lateGNFactors_writes` gives a one-pass best approximation.
* `NLAlib.LowRank.Oracle.earlyLateRSVDFactors_writes` allows two distinct rank caps.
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


open scoped MatrixOrder

variable {X : Matrix (Fin n) (Fin l) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {Z : Matrix (Fin n) (Fin p) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
  {P : Matrix (Fin m) (Fin p) ℝ} {b o z : ℕ}

/-- No batched calls occur during compression. -/
@[simp] theorem compress_oracleCost (idx : List ℕ) :
    Count.oracleCost (stmtCost compress.body idx) = 0 :=
  local_zero _ (by rfl) idx

/-- Compress the factors from `generalizedNystromFactors` using a thin frame. -/
def lateGNFactors : ProgramR :=
  routine% [m, n, l, p, k] (X : n * l, P : m * p) →
      (B : m * (k - (k - ((m - (m - p)) - ((m - (m - p)) - n)))) +
        (k - (k - ((m - (m - p)) - ((m - (m - p)) - n)))) * n) {
    let F ← alloc (m * p + p * n);
    run generalizedNystromFactors [m, n, l, p] (X, P, F);
    run compress [m, n, p, k] (F, B)
  }

/-- Directional query counts include both stages. -/
theorem lateGNFactors_oracleCost (m n l p k : ℕ) :
    Count.oracleCost (stmtCost lateGNFactors.body [m, n, l, p, k, 0, 0, 0]) =
      (1, l, p) := by
  simp [lateGNFactors, stmtCost, IExp.evalList, IExp.eval, generalizedNystromFactors_oracleCost]

/-- The factor product is a best approximation of rank at most $k$ to
$\mathsf{gn}(\mathbf{A},\mathbf{X},\mathbf{P})$. -/
theorem lateGNFactors_writes [IsBatchedOracle I A] (h : ExactLocal I)
    (k : ℕ) {c i : ℕ}
    (hx : Stored s b o X) (hp : Stored s c i P)
    (hb : b < s.store.length) (hp₀ : c < s.store.length)
    (hz : z < s.store.length)
    (hc : m * capped m n p k + capped m n p k * n ≤ s.store.len z) :
    Writes .total I τ lateGNFactors.body
      (Env.frame [m, n, l, p, k] [(b, o), (c, i), (z, 0)])
      (Store.inBlock z 0 (m * capped m n p k + capped m n p k * n))
      (fun t => t.pos = s.pos ∧ BestFactors t z (capped m n p k) k
        (NLAlib.generalizedNystrom A X P)) s := by
  allocs_preserving [m * p + p * n]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, Y, hY, L, W, hL, hW, eq⟩
    exact ⟨pos, Y, hY, L, W, (he.readBlock hz _ _).trans hL, (he.readBlock hz _ _).trans hW, eq⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = m * p + p * n := hl 0 (by simp)
  refine (generalizedNystromFactors_writes (A := A) (z := s.store.length) h
    (hx.extend he hb) (hp.extend he hp₀) ?_ ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((compress_writes (z := z) h k hB ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp only [ev.len_eq, (he z hz).1]; exact hc
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Compress the factors from `rsvdFactors` using a thin frame. -/
def lateRSVDFactors : ProgramR :=
  routine% [m, n, l, k] (X : n * l) →
      (B : m * (k - (k - ((m - (m - l)) - ((m - (m - l)) - n)))) +
        (k - (k - ((m - (m - l)) - ((m - (m - l)) - n)))) * n) {
    let F ← alloc (m * l + l * n);
    run rsvdFactors [m, n, l] (X, F);
    run compress [m, n, l, k] (F, B)
  }

/-- Directional query counts include both stages. -/
theorem lateRSVDFactors_oracleCost (m n l k : ℕ) :
    Count.oracleCost (stmtCost lateRSVDFactors.body [m, n, l, k, 0, 0]) =
      (2, l, l) := by
  simp [lateRSVDFactors, stmtCost, IExp.evalList, IExp.eval, rsvdFactors_oracleCost]

/-- The factor product is a best approximation of rank at most $k$ to
$\mathsf{rsvd}(\mathbf{A},\mathbf{X})$. -/
theorem lateRSVDFactors_writes [IsBatchedOracle I A] (h : ExactLocal I)
    (k : ℕ)
    (hx : Stored s b o X)
    (hb : b < s.store.length)
    (hz : z < s.store.length)
    (hc : m * capped m n l k + capped m n l k * n ≤ s.store.len z) :
    Writes .total I τ lateRSVDFactors.body
      (Env.frame [m, n, l, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * capped m n l k + capped m n l k * n))
      (fun t => t.pos = s.pos ∧ BestFactors t z (capped m n l k) k
        (NLAlib.rsvd A X)) s := by
  allocs_preserving [m * l + l * n]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, Y, hY, L, W, hL, hW, eq⟩
    exact ⟨pos, Y, hY, L, W, (he.readBlock hz _ _).trans hL, (he.readBlock hz _ _).trans hW, eq⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = m * l + l * n := hl 0 (by simp)
  refine (rsvdFactors_writes (A := A) (z := s.store.length) h
    (hx.extend he hb) ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((compress_writes (z := z) h k hB ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp only [ev.len_eq, (he z hz).1]; exact hc
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Compress the factors from `nystromFactors` using a thin frame. -/
def lateNystromFactors : ProgramR :=
  routine% [n, l, k] (X : n * l) →
      (B : n * (k - (k - ((n - (n - l)) - ((n - (n - l)) - n)))) +
        (k - (k - ((n - (n - l)) - ((n - (n - l)) - n)))) * n) {
    let F ← alloc (n * l + l * n);
    run nystromFactors [n, l] (X, F);
    run compress [n, n, l, k] (F, B)
  }

/-- Directional query counts include both stages. -/
theorem lateNystromFactors_oracleCost (n l k : ℕ) :
    Count.oracleCost (stmtCost lateNystromFactors.body [n, l, k, 0, 0]) =
      (1, l, 0) := by
  simp [lateNystromFactors, stmtCost, IExp.evalList, IExp.eval, nystromFactors_oracleCost]

/-- The factor product is a best approximation of rank at most $k$ to
$\mathsf{nystrom}(\mathbf{H},\mathbf{X})$. -/
theorem lateNystromFactors_writes [IsBatchedOracle I H] (h : ExactLocal I) (hH : H.IsHermitian)
    (k : ℕ)
    (hx : Stored s b o X)
    (hb : b < s.store.length)
    (hz : z < s.store.length)
    (hc : n * capped n n l k + capped n n l k * n ≤ s.store.len z) :
    Writes .total I τ lateNystromFactors.body
      (Env.frame [n, l, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (n * capped n n l k + capped n n l k * n))
      (fun t => t.pos = s.pos ∧ BestFactors t z (capped n n l k) k
        (NLAlib.nystrom H X)) s := by
  allocs_preserving [n * l + l * n]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, Y, hY, L, W, hL, hW, eq⟩
    exact ⟨pos, Y, hY, L, W, (he.readBlock hz _ _).trans hL, (he.readBlock hz _ _).trans hW, eq⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = n * l + l * n := hl 0 (by simp)
  refine (nystromFactors_writes (H := H) (z := s.store.length) h hH
    (hx.extend he hb) ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((compress_writes (z := z) h k hB ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp only [ev.len_eq, (he z hz).1]; exact hc
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Compress the factors from `rsiFactors` using a thin frame. -/
def lateRSIFactors : ProgramR :=
  routine% [m, n, l, q, k] (X : n * l) →
      (B : m * (k - (k - ((m - (m - l)) - ((m - (m - l)) - n)))) +
        (k - (k - ((m - (m - l)) - ((m - (m - l)) - n)))) * n) {
    let F ← alloc (m * l + l * n);
    run rsiFactors [m, n, l, q] (X, F);
    run compress [m, n, l, k] (F, B)
  }

/-- Directional query counts include both stages. -/
theorem lateRSIFactors_oracleCost (m n l q k : ℕ) :
    Count.oracleCost (stmtCost lateRSIFactors.body [m, n, l, q, k, 0, 0]) =
      (2 * (q + 1), (q + 1) * l, (q + 1) * l) := by
  simp [lateRSIFactors, stmtCost, IExp.evalList, IExp.eval, rsiFactors_oracleCost]

/-- The factor product is a best approximation of rank at most $k$ to
$\mathsf{rsvd}(\mathbf{A},(\mathbf{A}^{\mathsf{T}}\mathbf{A})^q\mathbf{X})$. -/
theorem lateRSIFactors_writes [IsBatchedOracle I A] (h : ExactLocal I)
    (q k : ℕ)
    (hx : Stored s b o X)
    (hb : b < s.store.length)
    (hz : z < s.store.length)
    (hc : m * capped m n l k + capped m n l k * n ≤ s.store.len z) :
    Writes .total I τ lateRSIFactors.body
      (Env.frame [m, n, l, q, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * capped m n l k + capped m n l k * n))
      (fun t => t.pos = s.pos ∧ BestFactors t z (capped m n l k) k
        (NLAlib.rsvd A ((Aᴴ * A) ^ q * X))) s := by
  allocs_preserving [m * l + l * n]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, Y, hY, L, W, hL, hW, eq⟩
    exact ⟨pos, Y, hY, L, W, (he.readBlock hz _ _).trans hL, (he.readBlock hz _ _).trans hW, eq⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = m * l + l * n := hl 0 (by simp)
  refine (rsiFactors_writes (A := A) (z := s.store.length) h q
    (hx.extend he hb) ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((compress_writes (z := z) h k hB ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp only [ev.len_eq, (he z hz).1]; exact hc
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Compress the factors from `nystromSIFactors` using a thin frame. -/
def lateNystromSIFactors : ProgramR :=
  routine% [n, l, q, k] (X : n * l) →
      (B : n * (k - (k - ((n - (n - l)) - ((n - (n - l)) - n)))) +
        (k - (k - ((n - (n - l)) - ((n - (n - l)) - n)))) * n) {
    let F ← alloc (n * l + l * n);
    run nystromSIFactors [n, l, q] (X, F);
    run compress [n, n, l, k] (F, B)
  }

/-- Directional query counts include both stages. -/
theorem lateNystromSIFactors_oracleCost (n l q k : ℕ) :
    Count.oracleCost (stmtCost lateNystromSIFactors.body [n, l, q, k, 0, 0]) =
      (q + 1, (q + 1) * l, 0) := by
  simp [lateNystromSIFactors, stmtCost, IExp.evalList, IExp.eval, nystromSIFactors_oracleCost]

/-- The factor product is a best approximation of rank at most $k$ to
$\mathsf{nystrom}(\mathbf{H},\mathbf{H}^q\mathbf{X})$. -/
theorem lateNystromSIFactors_writes [IsBatchedOracle I H] (h : ExactLocal I) (hH : H.IsHermitian)
    (q k : ℕ)
    (hx : Stored s b o X)
    (hb : b < s.store.length)
    (hz : z < s.store.length)
    (hc : n * capped n n l k + capped n n l k * n ≤ s.store.len z) :
    Writes .total I τ lateNystromSIFactors.body
      (Env.frame [n, l, q, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (n * capped n n l k + capped n n l k * n))
      (fun t => t.pos = s.pos ∧ BestFactors t z (capped n n l k) k
        (NLAlib.nystrom H (H ^ q * X))) s := by
  allocs_preserving [n * l + l * n]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, Y, hY, L, W, hL, hW, eq⟩
    exact ⟨pos, Y, hY, L, W, (he.readBlock hz _ _).trans hL, (he.readBlock hz _ _).trans hW, eq⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = n * l + l * n := hl 0 (by simp)
  refine (nystromSIFactors_writes (H := H) (z := s.store.length) h hH q
    (hx.extend he hb) ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((compress_writes (z := z) h k hB ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp only [ev.len_eq, (he z hz).1]; exact hc
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Compress the factors from `nystromBKIFactors` using a thin frame. -/
def lateNystromBKIFactors : ProgramR :=
  routine% [n, l, q, k] (X : n * l) →
      (B : n * (k - (k - ((n - (n - (q * l))) - ((n - (n - (q * l))) - n)))) +
        (k - (k - ((n - (n - (q * l))) - ((n - (n - (q * l))) - n)))) * n) {
    let F ← alloc (n * (q * l) + (q * l) * n);
    run nystromBKIFactors [n, l, q] (X, F);
    run compress [n, n, (q * l), k] (F, B)
  }

/-- Directional query counts include both stages. -/
theorem lateNystromBKIFactors_oracleCost (n l q k : ℕ) :
    Count.oracleCost (stmtCost lateNystromBKIFactors.body [n, l, q, k, 0, 0]) =
      (q, q * l, 0) := by
  simp [lateNystromBKIFactors, stmtCost, IExp.evalList, IExp.eval, nystromBKIFactors_oracleCost]

/-- The factor product is a best approximation of rank at most $k$ to
$\mathsf{nystromBKI}(\mathbf{H},\mathbf{X},q)$. -/
theorem lateNystromBKIFactors_writes [IsBatchedOracle I H] (h : ExactLocal I) (hH : H.PosSemidef)
    (q k : ℕ)
    (hx : Stored s b o X)
    (hb : b < s.store.length)
    (hz : z < s.store.length)
    (hc : n * capped n n (q * l) k + capped n n (q * l) k * n ≤ s.store.len z) :
    Writes .total I τ lateNystromBKIFactors.body
      (Env.frame [n, l, q, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (n * capped n n (q * l) k + capped n n (q * l) k * n))
      (fun t => t.pos = s.pos ∧ BestFactors t z (capped n n (q * l) k) k
        (NLAlib.nystromBKI H X q)) s := by
  allocs_preserving [n * (q * l) + (q * l) * n]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, Y, hY, L, W, hL, hW, eq⟩
    exact ⟨pos, Y, hY, L, W, (he.readBlock hz _ _).trans hL, (he.readBlock hz _ _).trans hW, eq⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = n * (q * l) + (q * l) * n := hl 0 (by simp)
  refine (nystromBKIFactors_writes (H := H) (z := s.store.length) h hH q
    (hx.extend he hb) ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((compress_writes (z := z) h k hB ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp only [ev.len_eq, (he z hz).1]; exact hc
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Compress the factors from `rbkiFactors` using a thin frame. -/
def lateRBKIFactors : ProgramR :=
  routine% [m, n, l, q, k] (X : n * l) →
      (B : m * (k - (k - ((m - (m - (q * l))) - ((m - (m - (q * l))) - n)))) +
        (k - (k - ((m - (m - (q * l))) - ((m - (m - (q * l))) - n)))) * n) {
    let F ← alloc (m * (q * l) + (q * l) * n);
    run rbkiFactors [m, n, l, q] (X, F);
    run compress [m, n, (q * l), k] (F, B)
  }

/-- Directional query counts include both stages. -/
theorem lateRBKIFactors_oracleCost (m n l q k : ℕ) :
    Count.oracleCost (stmtCost lateRBKIFactors.body [m, n, l, q, k, 0, 0]) =
      (2 * q, q * l, q * l) := by
  simp [lateRBKIFactors, stmtCost, IExp.evalList, IExp.eval, rbkiFactors_oracleCost]

/-- The factor product is a best approximation of rank at most $k$ to
$\mathsf{rbki}(\mathbf{A},\mathbf{X},q)$. -/
theorem lateRBKIFactors_writes [IsBatchedOracle I A] (h : ExactLocal I)
    (q k : ℕ)
    (hx : Stored s b o X)
    (hb : b < s.store.length)
    (hz : z < s.store.length)
    (hc : m * capped m n (q * l) k + capped m n (q * l) k * n ≤ s.store.len z) :
    Writes .total I τ lateRBKIFactors.body
      (Env.frame [m, n, l, q, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * capped m n (q * l) k + capped m n (q * l) k * n))
      (fun t => t.pos = s.pos ∧ BestFactors t z (capped m n (q * l) k) k
        (NLAlib.rbki A X q)) s := by
  allocs_preserving [m * (q * l) + (q * l) * n]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, Y, hY, L, W, hL, hW, eq⟩
    exact ⟨pos, Y, hY, L, W, (he.readBlock hz _ _).trans hL, (he.readBlock hz _ _).trans hW, eq⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = m * (q * l) + (q * l) * n := hl 0 (by simp)
  refine (rbkiFactors_writes (A := A) (z := s.store.length) h q
    (hx.extend he hb) ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((compress_writes (z := z) h k hB ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp only [ev.len_eq, (he z hz).1]; exact hc
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Compress the factors from `rbkiSumFactors` using a thin frame. -/
def lateRBKISumFactors : ProgramR :=
  routine% [m, n, l, p, r, d, k] (X : n * l, Z : n * p) →
      (B : m * (k - (k -
          ((m - (m - (r * (p + l) + d * l))) - ((m - (m - (r * (p + l) + d * l))) - n)))) +
        (k - (k -
          ((m - (m - (r * (p + l) + d * l))) - ((m - (m - (r * (p + l) + d * l))) - n)))) * n) {
    let F ← alloc (m * (r * (p + l) + d * l) + (r * (p + l) + d * l) * n);
    run rbkiSumFactors [m, n, l, p, r, d] (X, Z, F);
    run compress [m, n, (r * (p + l) + d * l), k] (F, B)
  }

/-- Directional query counts include both stages. -/
theorem lateRBKISumFactors_oracleCost (m n l p r d k : ℕ) :
    Count.oracleCost (stmtCost lateRBKISumFactors.body [m, n, l, p, r, d, k, 0, 0, 0]) =
      (2 * (r + d), (r + d) * l + r * p, (r + d) * l + r * p) := by
  simp [lateRBKISumFactors, stmtCost, IExp.evalList, IExp.eval, rbkiSumFactors_oracleCost]

/-- The factor product is a best approximation of rank at most $k$ to
$\mathsf{rbkiSum}(\mathbf{A},\mathbf{X},\mathbf{Z},r+d,r)$. -/
theorem lateRBKISumFactors_writes [IsBatchedOracle I A] (h : ExactLocal I)
    (r d k : ℕ) {c i : ℕ}
    (hx : Stored s b o X) (hp : Stored s c i Z)
    (hb : b < s.store.length) (hp₀ : c < s.store.length)
    (hz : z < s.store.length)
    (hc : m * capped m n (r * (p + l) + d * l) k +
        capped m n (r * (p + l) + d * l) k * n ≤ s.store.len z) :
    Writes .total I τ lateRBKISumFactors.body
      (Env.frame [m, n, l, p, r, d, k] [(b, o), (c, i), (z, 0)])
      (Store.inBlock z 0 (m * capped m n (r * (p + l) + d * l) k +
        capped m n (r * (p + l) + d * l) k * n))
      (fun t => t.pos = s.pos ∧ BestFactors t z (capped m n (r * (p + l) + d * l) k) k
        (NLAlib.rbkiSum A X Z (r + d) r)) s := by
  allocs_preserving [m * (r * (p + l) + d * l) + (r * (p + l) + d * l) * n]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, Y, hY, L, W, hL, hW, eq⟩
    exact ⟨pos, Y, hY, L, W, (he.readBlock hz _ _).trans hL, (he.readBlock hz _ _).trans hW, eq⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = m * (r * (p + l) + d * l) + (r * (p + l) + d * l) * n :=
    hl 0 (by simp)
  refine (rbkiSumFactors_writes (A := A) (z := s.store.length) h r d
    (hx.extend he hb) (hp.extend he hp₀) ?_ ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((compress_writes (z := z) h k hB ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp only [ev.len_eq, (he z hz).1]; exact hc
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Compress the factors from `earlyRSVDFactors` using a thin frame. -/
def earlyLateRSVDFactors : ProgramR :=
  routine% [m, n, l, j, k] (X : n * l) →
      (B : m * (k - (k -
          ((m - (m - (j - (j - (m - (m - l)))))) - ((m - (m - (j - (j - (m - (m - l)))))) - n)))) +
        (k - (k -
          ((m - (m - (j - (j - (m - (m - l)))))) - ((m - (m - (j - (j - (m - (m - l)))))) - n))))
        * n) {
    let F ← alloc (m * (j - (j - (m - (m - l)))) + (j - (j - (m - (m - l)))) * n);
    run earlyRSVDFactors [m, n, l, j] (X, F);
    run compress [m, n, (j - (j - (m - (m - l)))), k] (F, B)
  }

/-- Directional query counts include both stages. -/
theorem earlyLateRSVDFactors_oracleCost (m n l j k : ℕ) :
    Count.oracleCost (stmtCost earlyLateRSVDFactors.body [m, n, l, j, k, 0, 0]) =
      (2, l, retained m l j) := by
  simp [earlyLateRSVDFactors, stmtCost, IExp.evalList, IExp.eval, earlyRSVDFactors_oracleCost]

/-- The factor product is a best approximation of rank at most $k$ to
$\mathsf{earlyTruncatedRSVD}(\mathbf{A},\mathbf{X},j)$. -/
theorem earlyLateRSVDFactors_writes [IsBatchedOracle I A] (h : ExactLocal I)
    (j k : ℕ)
    (hx : Stored s b o X)
    (hb : b < s.store.length)
    (hz : z < s.store.length)
    (hc : m * capped m n (retained m l j) k +
        capped m n (retained m l j) k * n ≤ s.store.len z) :
    Writes .total I τ earlyLateRSVDFactors.body
      (Env.frame [m, n, l, j, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * capped m n (retained m l j) k +
        capped m n (retained m l j) k * n))
      (fun t => t.pos = s.pos ∧ BestFactors t z (capped m n (retained m l j) k) k
        (earlyTruncatedRSVD A X j)) s := by
  allocs_preserving [m * (retained m l j) + (retained m l j) * n]
  · simp [IExp.evalList, IExp.eval, clip, retained, thin]
  · intro _ _ _ he ht
    rcases ht with ⟨pos, Y, hY, L, W, hL, hW, eq⟩
    exact ⟨pos, Y, hY, L, W, (he.readBlock hz _ _).trans hL, (he.readBlock hz _ _).trans hW, eq⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = m * (retained m l j) + (retained m l j) * n := hl 0 (by simp)
  refine (earlyRSVDFactors_writes (A := A) (z := s.store.length) h j
    (hx.extend he hb) ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((compress_writes (z := z) h k hB ?_ ?_ ?_).in_frame
    (by simp [IExp.evalList, IExp.eval, clip, retained, thin]) rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp only [ev.len_eq, (he z hz).1]; exact hc
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩


end NLAlib.LowRank.Oracle
