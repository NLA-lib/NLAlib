/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.OracleExecution

/-!
# Factored low-rank oracle algorithms

The caller receives two consecutive column-major blocks, the left factor and the
transpose of the right factor. Their product is a specification, never a scratch matrix.

## Main results

* `NLAlib.LowRank.Oracle.factor_writes` proves the shared reconstruction step.
* `NLAlib.LowRank.Oracle.rsvdFactors_writes` covers a two-pass range projection.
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


/-- Two packed factors of inner dimension `p` whose product is the specified matrix. -/
def Factored (s : Mem ℝ) (b p : ℕ) (B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (U : Matrix (Fin m) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ),
    Stored s b 0 U ∧ Stored s b (m * p) R ∧ U * R = B

/-- Optional dense conversion of a packed factor pair. -/
def materializeFactors : ProgramR :=
  routine% [m, n, p] (F : m * p + p * n) → (B : m * n) {
    call (Has.inj ProductOp.mul) [m, p, n] (F, F[m * p]) → (B)
  }

/-- Dense conversion reads only the two factors, never the hidden matrix. -/
theorem materializeFactors_oracleCost (idx : List ℕ) :
    Count.oracleCost (stmtCost materializeFactors.body idx) = 0 :=
  local_zero _ (by rfl) idx

/-- Materialization writes the matrix represented by the supplied factors. -/
theorem materializeFactors_writes (h : ExactLocal I) {b z : ℕ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hf : Factored s b p B)
    (hb : b < s.store.length) (hz : z < s.store.length) (hc : m * n ≤ s.store.len z) :
    Writes .total I τ materializeFactors.body (Env.frame [m, n, p] [(b, 0), (z, 0)])
      (Store.inBlock z 0 (m * n)) (fun t => t.pos = s.pos ∧ Stored t z 0 B) s := by
  rcases hf with ⟨U, R, hu, hr, rfl⟩
  refine product_writes h hu hr rfl ?_ rfl ?_ ?_
  · simp [Operand.evalList, Operand.eval, Env.frame, IExp.eval]
  · simp [Mem.Live, hb, hz]
  · simpa using hc

/-- Assemble the factors directly in the output buffer. -/
def factor : ProgramR :=
  routine% [m, n, l, p] (Y : m * l, P : m * p, Z : n * p) → (B : m * p + p * n) {
    let T ← alloc (m * p);
    let G ← alloc (p * l);
    let H ← alloc (l * p);
    run transpose [m, p] (P, T);
    call (Has.inj ProductOp.mul) [p, m, l] (T, Y) → (G);
    run pseudoinverse [p, l] (G, H);
    call (Has.inj ProductOp.mul) [m, l, p] (Y, H) → (B);
    run transpose [n, p] (Z, B[m * p])
  }

/-- Generalized Nyström with both sketches submitted together. -/
def generalizedNystromFactors : ProgramR :=
  routine% [m, n, l, p] (X : n * l, P : m * p) → (B : m * p + p * n) {
    let Y ← alloc (m * l);
    let Z ← alloc (n * p);
    run (batchedGeneralizedNystrom : ProgramR) [m, n, l, p] (X, P, Y, Z);
    run factor [m, n, l, p] (Y, P, Z, B)
  }

/-- Randomized SVD with a second pass on the forward block. -/
def rsvdFactors : ProgramR :=
  routine% [m, n, l] (X : n * l) → (B : m * l + l * n) {
    let Y ← alloc (m * l);
    let Z ← alloc (n * l);
    run (batchedRSVD : ProgramR) [m, n, l] (X, Y, Z);
    run factor [m, n, l, l] (Y, Y, Z, B)
  }

/-- Two block Krylov runs with `r` shared levels and `d` extra levels for X.
Pack Z before X so that after the last shared level, its trailing X columns
and all subsequent X answers form one contiguous run. -/
def rbkiSumFactors : ProgramR :=
  routine% [m, n, l, p, r, d] (X : n * l, Z : n * p) →
      (B : m * (r * (p + l) + d * l) + (r * (p + l) + d * l) * n) {
    let G ← alloc (n * ((r + 1) * (p + l) + d * l));
    let Y ← alloc (m * (r * (p + l) + d * l));
    for i < n * p { call (Has.inj ScalarOp.copy) [] (Z[i]) → (G[i]) };
    for i < n * l { call (Has.inj ScalarOp.copy) [] (X[i]) → (G[n * p + i]) };
    for j < r {
      call (Has.inj BatchedOperatorOp.forward) [p + l]
        (G[j * (p + l) * n]) → (Y[j * (p + l) * m]);
      call (Has.inj BatchedOperatorOp.adjoint) [p + l]
        (Y[j * (p + l) * m]) → (G[(j + 1) * (p + l) * n])
    };
    for j < d {
      call (Has.inj BatchedOperatorOp.forward) [l]
        (G[(r * (p + l) + p + j * l) * n]) → (Y[(r * (p + l) + j * l) * m]);
      call (Has.inj BatchedOperatorOp.adjoint) [l]
        (Y[(r * (p + l) + j * l) * m]) → (G[((r + 1) * (p + l) + j * l) * n])
    };
    run factor [m, n, r * (p + l) + d * l, r * (p + l) + d * l]
      (Y, Y, G[(p + l) * n], B)
  }

/-- One Krylov run with `q` forward blocks and their adjoint images. -/
def rbkiFactors : ProgramR :=
  routine% [m, n, l, q] (X : n * l) → (B : m * (q * l) + (q * l) * n) {
    run rbkiSumFactors [m, n, l, 0, 0, q] (X, X, B)
  }

/-- Subspace iteration with `q` power steps followed by randomized SVD. -/
def rsiFactors : ProgramR :=
  routine% [m, n, l, q] (X : n * l) → (B : m * l + l * n) {
    let G ← alloc (n * l);
    let Y ← alloc (m * l);
    for i < n * l { call (Has.inj ScalarOp.copy) [] (X[i]) → (G[i]) };
    for j < q {
      call (Has.inj BatchedOperatorOp.forward) [l] (G) → (Y);
      call (Has.inj BatchedOperatorOp.adjoint) [l] (Y) → (G)
    };
    run rsvdFactors [m, n, l] (G, B)
  }

/-- Nyström on a symmetric input. The forward sketch also supplies the adjoint sketch. -/
def nystromFactors : ProgramR :=
  routine% [n, l] (X : n * l) → (B : n * l + l * n) {
    let Y ← alloc (n * l);
    call (Has.inj BatchedOperatorOp.forward) [l] (X) → (Y);
    run factor [n, n, l, l] (Y, X, Y, B)
  }

/-- Block Krylov Nyström on a symmetric input. The consecutive powers in G
give the probes and, shifted by one block, their forward images. -/
def nystromBKIFactors : ProgramR :=
  routine% [n, l, q] (X : n * l) → (B : n * (q * l) + (q * l) * n) {
    let G ← alloc ((q + 1) * n * l);
    for i < n * l { call (Has.inj ScalarOp.copy) [] (X[i]) → (G[i]) };
    for j < q {
      call (Has.inj BatchedOperatorOp.forward) [l] (G[j * n * l]) → (G[(j + 1) * n * l])
    };
    run factor [n, n, q * l, q * l] (G[n * l], G, G[n * l], B)
  }

/-- Nyström subspace iteration on a symmetric input with `q` power steps. -/
def nystromSIFactors : ProgramR :=
  routine% [n, l, q] (X : n * l) → (B : n * l + l * n) {
    let G ← alloc (n * l);
    for i < n * l { call (Has.inj ScalarOp.copy) [] (X[i]) → (G[i]) };
    for j < q {
      call (Has.inj BatchedOperatorOp.forward) [l] (G) → (G)
    };
    run nystromFactors [n, l] (G, B)
  }

/-- Forming the factors makes no further queries. -/
@[simp] theorem factor_oracleCost (idx : List ℕ) :
    Count.oracleCost (stmtCost factor.body idx) = 0 :=
  local_zero _ (by rfl) idx

/-- A single joint pass suffices for generalized Nyström including reconstruction. -/
theorem generalizedNystromFactors_oracleCost (m n l p : ℕ) :
    Count.oracleCost (stmtCost generalizedNystromFactors.body [m, n, l, p, 0, 0, 0]) =
      (1, l, p) := by
  simp [generalizedNystromFactors, stmtCost, IExp.evalList, IExp.eval,
    batchedGeneralizedNystrom_oracleCost]

/-- Two passes of width `l` suffice for randomized SVD including reconstruction. -/
theorem rsvdFactors_oracleCost (m n l : ℕ) :
    Count.oracleCost (stmtCost rsvdFactors.body [m, n, l, 0, 0]) = (2, l, l) := by
  simp [rsvdFactors, stmtCost, IExp.evalList, IExp.eval, batchedRSVD_oracleCost]

private theorem factorCopy_cost (idx : List ℕ) :
    Count.oracleCost (Count.one (Has.inj ScalarOp.copy : DenseSpectralOracleOp)
      idx (Tst := CmpTst)) = 0 := Count.oracleCost_local _ _ rfl

/-- Shared levels cost two passes each, regardless of their combined width. -/
theorem rbkiSumFactors_oracleCost (m n l p r d : ℕ) :
    Count.oracleCost (stmtCost rbkiSumFactors.body [m, n, l, p, r, d, 0, 0, 0]) =
      (2 * (r + d), (r + d) * l + r * p, (r + d) * l + r * p) := by
  simp [rbkiSumFactors, stmtCost, useCost, IExp.evalList, IExp.eval, factorCopy_cost,
    BatchedOperatorOp.cost, Finset.sum_const]
  constructor <;> ring

/-- A single block Krylov run costs one forward and one adjoint pass per level. -/
theorem rbkiFactors_oracleCost (m n l q : ℕ) :
    Count.oracleCost (stmtCost rbkiFactors.body [m, n, l, q, 0, 0]) = (2 * q, q * l, q * l) := by
  simp [rbkiFactors, stmtCost, IExp.evalList, IExp.eval, rbkiSumFactors_oracleCost]

/-- Each power step adds two passes to randomized SVD. -/
theorem rsiFactors_oracleCost (m n l q : ℕ) :
    Count.oracleCost (stmtCost rsiFactors.body [m, n, l, q, 0, 0]) =
      (2 * (q + 1), (q + 1) * l, (q + 1) * l) := by
  simp [rsiFactors, stmtCost, useCost, IExp.evalList, IExp.eval, factorCopy_cost,
    BatchedOperatorOp.cost, Finset.sum_const, rsvdFactors_oracleCost]
  constructor <;> ring

/-- The symmetric Nyström sketch needs only a forward pass. -/
theorem nystromFactors_oracleCost (n l : ℕ) :
    Count.oracleCost (stmtCost nystromFactors.body [n, l, 0, 0]) = (1, l, 0) := by
  simp [nystromFactors, stmtCost, useCost, IExp.evalList, IExp.eval, BatchedOperatorOp.cost]

/-- Block Krylov Nyström uses one pass per level. -/
theorem nystromBKIFactors_oracleCost (n l q : ℕ) :
    Count.oracleCost (stmtCost nystromBKIFactors.body [n, l, q, 0, 0]) = (q, q * l, 0) := by
  simp [nystromBKIFactors, stmtCost, useCost, IExp.evalList, IExp.eval, factorCopy_cost,
    BatchedOperatorOp.cost, Finset.sum_const]

/-- Each power step adds one pass to symmetric Nyström. -/
theorem nystromSIFactors_oracleCost (n l q : ℕ) :
    Count.oracleCost (stmtCost nystromSIFactors.body [n, l, q, 0, 0]) =
      (q + 1, (q + 1) * l, 0) := by
  simp [nystromSIFactors, stmtCost, useCost, IExp.evalList, IExp.eval, factorCopy_cost,
    BatchedOperatorOp.cost, Finset.sum_const, nystromFactors_oracleCost, add_mul]

/-- The two output blocks multiply to the exact reconstruction, even at rank deficiency. -/
theorem factor_writes (h : ExactLocal I)
    {Y : Matrix (Fin m) (Fin l) ℝ} {P : Matrix (Fin m) (Fin p) ℝ}
    {Z : Matrix (Fin n) (Fin p) ℝ} {y u v b i j k : ℕ}
    (hy : Stored s y i Y) (hu : Stored s u j P) (hv : Stored s v k Z)
    (ly : y < s.store.length) (lu : u < s.store.length) (lv : v < s.store.length)
    (lb : b < s.store.length) (hc : m * p + p * n ≤ s.store.len b) (hne : v ≠ b) :
    Writes .total I τ factor.body (Env.frame [m, n, l, p] [(y, i), (u, j), (v, k), (b, 0)])
      (Store.inBlock b 0 (m * p + p * n))
      (fun t => t.pos = s.pos ∧ Factored t b p (reconstruction Y P Z)) s := by
  let a := s.store.length
  allocs_preserving [m * p, p * l, l * p]
  · rfl
  · intro _ _ _ he hp
    rcases hp with ⟨pos, U, R, hU, hR, eq⟩
    exact ⟨pos, U, R, (he.readBlock lb _ _).trans hU, (he.readBlock lb _ _).trans hR, eq⟩
  intro t ht hl he
  change t.length = a + 3 at ht
  have h₀ : t.len a = m * p := hl 0 (by simp)
  have h₁ : t.len (a + 1) = p * l := hl 1 (by simp)
  have h₂ : t.len (a + 2) = l * p := hl 2 (by simp)
  change y < a at ly
  change u < a at lu
  change v < a at lv
  change b < a at lb
  refine (transpose_writes (z := a) (w := 0) h (hu.extend he lu) (by omega)
    (by simp [h₀, mul_comm])).frame_seq_le rfl rfl ?_ (Fp.inBlock_le_sup_above le_rfl) ?_
  · simp [Mem.Live, ht]; omega
  rintro s₁ e₁ ⟨p₁, hT⟩
  have y₁ := (hy.extend he ly).keep e₁ (by simp [Store.inBlock, ly.ne])
  have z₁ := (hv.extend he lv).keep e₁ (by simp [Store.inBlock, lv.ne])
  refine (product_writes (z := a + 1) (w := 0) h hT y₁ rfl rfl rfl ?_ ?_).seq_le
    (Fp.inBlock_le_sup_above (by omega)) ?_
  · simp [Mem.Live, e₁.length_eq, ht]; omega
  · simp [e₁.len_eq, h₁]
  rintro s₂ e₂ ⟨p₂, hG⟩
  refine (pseudoinverse_writes (z := a + 2) h hG ?_ ?_ ?_).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above (by omega)) ?_
  · simp [e₂.length_eq, e₁.length_eq, ht]
  · simp [e₂.length_eq, e₁.length_eq, ht]
  · simp [e₂.len_eq, e₁.len_eq, h₂]
  · simp [Mem.Live, e₂.length_eq, e₁.length_eq, ht]
  rintro s₃ e₃ ⟨p₃, hH⟩
  have y₂ := y₁.keep e₂ (by simp [Store.inBlock, show y ≠ a + 1 by omega])
  have y₃ := y₂.keep e₃ (by simp [Store.inBlock, show y ≠ a + 2 by omega])
  refine (product_writes (z := b) (w := 0) h y₃ hH rfl rfl rfl ?_ ?_).seq_le
    (le_trans (Fp.inBlock_le_inBlock le_rfl (by simp)) le_sup_left) ?_
  · simp [Mem.Live, e₃.length_eq, e₂.length_eq, e₁.length_eq, ht]; omega
  · simp [e₃.len_eq, e₂.len_eq, e₁.len_eq, (he b lb).1]; omega
  rintro s₄ e₄ ⟨p₄, hW⟩
  have z₂ := z₁.keep e₂ (by simp [Store.inBlock, show v ≠ a + 1 by omega])
  have z₃ := z₂.keep e₃ (by simp [Store.inBlock, show v ≠ a + 2 by omega])
  have z₄ := z₃.keep e₄ (by simp [Store.inBlock, hne])
  refine ((transpose_writes (z := b) (w := 0 + m * p) h z₄ hne ?_).in_frame
    rfl rfl ?_).mono (le_trans (Fp.inBlock_le_inBlock (Nat.zero_le _) (by simp)) le_sup_left) ?_
  · simp [e₄.len_eq, e₃.len_eq, e₂.len_eq, e₁.len_eq, (he b lb).1, hc]
  · simp [Mem.Live, e₄.length_eq, e₃.length_eq, e₂.length_eq, e₁.length_eq, ht]; omega
  · rintro _ e₅ ⟨pt, hR⟩
    rw [zero_add] at hR e₅
    refine ⟨pt.trans (p₄.trans (p₃.trans (p₂.trans p₁))), _, _, ?_, hR, rfl⟩
    exact e₅.keep (Store.readsOnly_readBlock _ _ _ _)
      (Fp.disj_inBlock_of_le (by simp)).symm hW

variable {A : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin l) ℝ}
  {P : Matrix (Fin m) (Fin p) ℝ} {b o z w : ℕ}
  {ρ : Env} {ds : List IExp} {ins outs : List Operand}

/-- A joint batch followed by local reconstruction returns generalized Nyström.
The factor product equals $\mathsf{gn}(\mathbf{A},\mathbf{X},\mathbf{P})$. -/
theorem generalizedNystromFactors_writes [ha : IsBatchedOracle I A] (h : ExactLocal I)
    {u j : ℕ} (hx : Stored s b o X) (hp : Stored s u j P)
    (hb : b < s.store.length) (hu : u < s.store.length)
    (hz : z < s.store.length) (hc : m * p + p * n ≤ s.store.len z) :
    Writes .total I τ generalizedNystromFactors.body
      (Env.frame [m, n, l, p] [(b, o), (u, j), (z, 0)]) (Store.inBlock z 0 (m * p + p * n))
      (fun t => t.pos = s.pos ∧ Factored t z p (NLAlib.generalizedNystrom A X P)) s := by
  let a := s.store.length
  allocs_preserving [m * l, n * p]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, U, R, hU, hR, eq⟩
    exact ⟨pos, U, R, (he.readBlock hz _ _).trans hU, (he.readBlock hz _ _).trans hR, eq⟩
  intro t ht hl he
  change t.length = a + 2 at ht
  have h₀ : t.len a = m * l := hl 0 (by simp)
  have h₁ : t.len (a + 1) = n * p := hl 1 (by simp)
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
  refine ((factor_writes (b := z) h hy hp' hv ?_ ?_ ?_ ?_ ?_ (by omega)).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp [ev.len_eq, (he z hz).1, hc]
  · rintro _ _ ⟨htp, hB⟩
    rw [reconstruction_eq_generalizedNystrom] at hB
    exact ⟨htp.trans pos, hB⟩

/-- Two dependent batches return the projection onto the sketched range.
The factor product equals $\mathsf{rsvd}(\mathbf{A},\mathbf{X})$. -/
theorem rsvdFactors_writes [IsBatchedOracle I A] (h : ExactLocal I)
    (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : m * l + l * n ≤ s.store.len z) :
    Writes .total I τ rsvdFactors.body (Env.frame [m, n, l] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * l + l * n))
      (fun t => t.pos = s.pos ∧ Factored t z l (NLAlib.rsvd A X)) s := by
  let a := s.store.length
  allocs_preserving [m * l, n * l]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, U, R, hU, hR, eq⟩
    exact ⟨pos, U, R, (he.readBlock hz _ _).trans hU, (he.readBlock hz _ _).trans hR, eq⟩
  intro t ht hl he
  change t.length = a + 2 at ht
  have h₀ : t.len a = m * l := hl 0 (by simp)
  have h₁ : t.len (a + 1) = n * l := hl 1 (by simp)
  change b < a at hb
  change z < a at hz
  refine Writes.frame_seq_le (body := (batchedRSVD : Routine Op CmpTst).body)
    (d := [m, n, l]) (a := [(b, o), (a, 0), (a + 1, 0)])
    (F := Store.inBlock a 0 (m * l) ⊔ Store.inBlock (a + 1) 0 (n * l))
    (P := fun v => v.pos = s.pos ∧ Stored v a 0 (A * X) ∧ Stored v (a + 1) 0 (Aᴴ * (A * X)))
    ?_ rfl rfl ?_ (sup_le (Fp.inBlock_le_sup_above le_rfl)
      (Fp.inBlock_le_sup_above (by omega))) ?_
  · refine (forward_writes (A := A) (z := a) (w := 0) (hx.extend he hb) rfl rfl rfl
      (by simp [ht]; omega) (by simp [ht]) (by simp [h₀])).seq ?_
    rintro u eu ⟨pu, hy⟩
    refine (adjoint_writes (A := A) (z := a + 1) (w := 0) hy rfl rfl rfl
      (by simp [eu.length_eq, ht]) (by simp [eu.length_eq, ht])
      (by simp [eu.len_eq, h₁])).mono le_rfl ?_
    rintro v ev ⟨pv, hZ⟩
    exact ⟨pv.trans pu, hy.keep ev (by simp [Store.inBlock]), hZ⟩
  · simp [Mem.Live, ht]; omega
  rintro v ev ⟨pos, hy, hv⟩
  refine ((factor_writes (b := z) h hy hy hv ?_ ?_ ?_ ?_ ?_ (by omega)).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp [ev.len_eq, (he z hz).1, hc]
  · rintro _ _ ⟨htp, hB⟩
    rw [reconstruction_eq_rsvd] at hB
    exact ⟨htp.trans pos, hB⟩

variable {H : Matrix (Fin n) (Fin n) ℝ}

/-- Symmetry allows the same stored sketch to serve as both outer factors.
The factor product equals $\mathsf{nystrom}(\mathbf{H},\mathbf{X})$. -/
theorem nystromFactors_writes [IsBatchedOracle I H] (h : ExactLocal I) (hH : H.IsHermitian)
    (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : n * l + l * n ≤ s.store.len z) :
    Writes .total I τ nystromFactors.body (Env.frame [n, l] [(b, o), (z, 0)])
      (Store.inBlock z 0 (n * l + l * n))
      (fun t => t.pos = s.pos ∧ Factored t z l (NLAlib.nystrom H X)) s := by
  let a := s.store.length
  allocs_preserving [n * l]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, U, R, hU, hR, eq⟩
    exact ⟨pos, U, R, (he.readBlock hz _ _).trans hU, (he.readBlock hz _ _).trans hR, eq⟩
  intro t ht hl he
  change t.length = a + 1 at ht
  have h₀ : t.len a = n * l := hl 0 (by simp)
  change b < a at hb
  change z < a at hz
  refine (forward_writes (A := H) (z := a) (w := 0) (hx.extend he hb) rfl rfl rfl
    (by simp [ht]; omega) (by simp [ht]) (by simp [h₀])).seq_le
    (Fp.inBlock_le_sup_above le_rfl) ?_
  rintro v ev ⟨pos, hy⟩
  have hx' := (hx.extend he hb).keep ev (by simp [Store.inBlock, hb.ne])
  refine ((factor_writes (b := z) h hy hx' hy ?_ ?_ ?_ ?_ ?_ (by omega)).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp [ev.len_eq, (he z hz).1, hc]
  · rintro _ _ ⟨htp, hB⟩
    rw [reconstruction_eq_nystrom hH] at hB
    exact ⟨htp.trans pos, hB⟩

/-- Exact subspace iteration followed by the final range projection.
Factor product $\mathsf{rsvd}(\mathbf{A},(\mathbf{A}^{\mathsf{T}}\mathbf{A})^q\mathbf{X})$. -/
theorem rsiFactors_writes [IsBatchedOracle I A] (h : ExactLocal I) (q : ℕ)
    (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : m * l + l * n ≤ s.store.len z) :
    Writes .total I τ rsiFactors.body (Env.frame [m, n, l, q] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * l + l * n))
      (fun t => t.pos = s.pos ∧ Factored t z l (NLAlib.rsvd A ((Aᴴ * A) ^ q * X))) s := by
  let a := s.store.length
  allocs_preserving [n * l, m * l]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, U, R, hU, hR, eq⟩
    exact ⟨pos, U, R, (he.readBlock hz _ _).trans hU, (he.readBlock hz _ _).trans hR, eq⟩
  intro t ht hl he
  change t.length = a + 2 at ht
  have h₀ : t.len a = n * l := hl 0 (by simp)
  have h₁ : t.len (a + 1) = m * l := hl 1 (by simp)
  change b < a at hb
  change z < a at hz
  refine (copy_writes (w := 0) (z := a) h (hx.extend he hb) rfl (fun _ => rfl)
    (fun i => by simp [Operand.evalList, Operand.eval, Env.pushIdx, IExp.eval, a])
    hb.ne (by simp [h₀])).seq_le (Fp.inBlock_le_sup_above le_rfl) ?_
  rintro v ev ⟨pv, hX⟩
  refine (writes_loop (m := v) (N := q) rfl (fun _ => Fp.above a) (fun _ _ => le_rfl)
    (fun j w => w.pos = v.pos ∧ Stored w a 0 ((Aᴴ * A) ^ j * X))
    ⟨rfl, by simpa using hX⟩ ?_).seq_le le_sup_right ?_
  · rintro i _ w ew ⟨pw, hG⟩
    rw [pow_succ', Matrix.mul_assoc]
    rw [Matrix.mul_assoc]
    refine (forward_writes (A := A) (z := a + 1) (w := 0) hG rfl rfl rfl
      (by simp [ew.length_eq, ev.length_eq, ht]) (by simp [ew.length_eq, ev.length_eq, ht])
      (by simp [ew.len_eq, ev.len_eq, h₁])).seq_le ?_ ?_
    · rintro _ _ ⟨rfl, _⟩
      exact Nat.le_succ _
    rintro u eu ⟨pu, hY⟩
    refine (adjoint_writes (A := A) (z := a) (w := 0) hY rfl rfl rfl
      (by simp [eu.length_eq, ew.length_eq, ev.length_eq, ht])
      (by simp [eu.length_eq, ew.length_eq, ev.length_eq, ht])
      (by simp [eu.len_eq, ew.len_eq, ev.len_eq, h₀])).mono ?_
      (fun _ _ hp => ⟨hp.1.trans (pu.trans pw), hp.2⟩)
    exact fun _ _ h => h.1.ge
  rintro u eu ⟨pu, hG⟩
  refine ((rsvdFactors_writes (z := z) (A := A) h hG ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, eu.length_eq, ev.length_eq, ht] <;> omega
  · simp [eu.len_eq, ev.len_eq, (he z hz).1, hc]
  · exact fun _ _ ht => ⟨ht.1.trans (pu.trans pv), ht.2⟩

/-- Exact subspace iteration followed by the final Nyström approximation.
The factor product equals $\mathsf{nystrom}(\mathbf{H},\mathbf{H}^q\mathbf{X})$. -/
theorem nystromSIFactors_writes [IsBatchedOracle I H] (h : ExactLocal I) (hH : H.IsHermitian)
    (q : ℕ)
    (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : n * l + l * n ≤ s.store.len z) :
    Writes .total I τ nystromSIFactors.body (Env.frame [n, l, q] [(b, o), (z, 0)])
      (Store.inBlock z 0 (n * l + l * n))
      (fun t => t.pos = s.pos ∧ Factored t z l (NLAlib.nystrom H (H ^ q * X))) s := by
  let a := s.store.length
  allocs_preserving [n * l]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, U, R, hU, hR, eq⟩
    exact ⟨pos, U, R, (he.readBlock hz _ _).trans hU, (he.readBlock hz _ _).trans hR, eq⟩
  intro t ht hl he
  change t.length = a + 1 at ht
  have h₀ : t.len a = n * l := hl 0 (by simp)
  change b < a at hb
  change z < a at hz
  refine (copy_writes (w := 0) (z := a) h (hx.extend he hb) rfl (fun _ => rfl)
    (fun i => by simp [Operand.evalList, Operand.eval, Env.pushIdx, IExp.eval, a])
    hb.ne (by simp [h₀])).seq_le (Fp.inBlock_le_sup_above le_rfl) ?_
  rintro v ev ⟨pv, hX⟩
  refine (writes_loop (m := v) (N := q) rfl (fun _ => Fp.above a) (fun _ _ => le_rfl)
    (fun j w => w.pos = v.pos ∧ Stored w a 0 (H ^ j * X))
    ⟨rfl, by simpa using hX⟩ ?_).seq_le le_sup_right ?_
  · rintro i _ w ew ⟨pw, hG⟩
    rw [pow_succ', Matrix.mul_assoc]
    refine (forward_writes (A := H) (z := a) (w := 0) hG rfl rfl rfl
      (by simp [ew.length_eq, ev.length_eq, ht]) (by simp [ew.length_eq, ev.length_eq, ht])
      (by simp [ew.len_eq, ev.len_eq, h₀])).mono ?_ (fun _ _ hp => ⟨hp.1.trans pw, hp.2⟩)
    exact fun _ _ h => h.1.ge
  rintro u eu ⟨pu, hG⟩
  refine ((nystromFactors_writes (z := z) h hH hG ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, eu.length_eq, ev.length_eq, ht] <;> omega
  · simp [eu.len_eq, ev.len_eq, (he z hz).1, hc]
  · exact fun _ _ ht => ⟨ht.1.trans (pu.trans pv), ht.2⟩


end NLAlib.LowRank.Oracle
