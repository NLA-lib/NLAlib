/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.OracleKernels

/-!
# Exact execution of low-rank approximations

The caller supplies the starting matrices. Only the batched calls may read
the hidden matrix. Local computation is on stored blocks, including the
guarded Moore–Penrose inverse of a possibly rank-deficient cross sketch.

## Main results

* `NLAlib.LowRank.Oracle.reconstruct_writes` implements the common reconstruction formula.
* `NLAlib.LowRank.Oracle.truncatedGeneralizedNystrom_writes` covers rank truncation.
* `NLAlib.LowRank.Oracle.rsvd_writes` returns the sketched-range projection.
-/

@[expose] public section

namespace NLAlib.LowRank.Oracle

open Ops Ops.RealKernels
open scoped Matrix

local notation "Op" => DenseSpectralOracleOp
local notation "MachineR" => Interp Op CmpTst ℝ
local notation "C" => EntryCodec.scalar ℝ

variable {m n l p : ℕ} {s : Mem ℝ} {I : MachineR} {τ : Tape ℝ}

/-- Exact reconstruction from three sketches, allowing coincident inputs. -/
theorem reconstruct_writes (h : ExactLocal I)
    {Y : Matrix (Fin m) (Fin l) ℝ} {P : Matrix (Fin m) (Fin p) ℝ}
    {Z : Matrix (Fin n) (Fin p) ℝ} {y u v b i j k : ℕ}
    (hy : Stored s y i Y) (hu : Stored s u j P) (hv : Stored s v k Z)
    (ly : y < s.store.length) (lu : u < s.store.length) (lv : v < s.store.length)
    (lb : b < s.store.length) (hc : m * n ≤ s.store.len b) :
    Writes .total I τ reconstruct.body (Env.frame [m, n, l, p] [(y, i), (u, j), (v, k), (b, 0)])
      (Store.inBlock b 0 (m * n))
      (fun t => t.pos = s.pos ∧ Stored t b 0 (reconstruction Y P Z)) s := by
  let a := s.store.length
  allocs_preserving [m * p, p * l, l * p, m * p, p * n]
  · rfl
  · intro _ _ _ he hp
    exact ⟨hp.1, (he.readBlock lb _ _).trans hp.2⟩
  intro t ht hl he
  change t.length = a + 5 at ht
  have h₀ : t.len a = m * p := hl 0 (by simp)
  have h₁ : t.len (a + 1) = p * l := hl 1 (by simp)
  have h₂ : t.len (a + 2) = l * p := hl 2 (by simp)
  have h₃ : t.len (a + 3) = m * p := hl 3 (by simp)
  have h₄ : t.len (a + 4) = p * n := hl 4 (by simp)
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
  refine (product_writes (z := a + 3) (w := 0) h y₃ hH rfl rfl rfl ?_ ?_).seq_le
    (Fp.inBlock_le_sup_above (by omega)) ?_
  · simp [Mem.Live, e₃.length_eq, e₂.length_eq, e₁.length_eq, ht]; omega
  · simp [e₃.len_eq, e₂.len_eq, e₁.len_eq, h₃]
  rintro s₄ e₄ ⟨p₄, hW⟩
  have z₂ := z₁.keep e₂ (by simp [Store.inBlock, show v ≠ a + 1 by omega])
  have z₃ := z₂.keep e₃ (by simp [Store.inBlock, show v ≠ a + 2 by omega])
  have z₄ := z₃.keep e₄ (by simp [Store.inBlock, show v ≠ a + 3 by omega])
  refine (transpose_writes (z := a + 4) (w := 0) h z₄ (by omega) ?_).frame_seq_le
    rfl rfl ?_ (Fp.inBlock_le_sup_above (by omega)) ?_
  · simp [e₄.len_eq, e₃.len_eq, e₂.len_eq, e₁.len_eq, h₄]
  · simp [Mem.Live, e₄.length_eq, e₃.length_eq, e₂.length_eq, e₁.length_eq, ht]; omega
  rintro s₅ e₅ ⟨p₅, hR⟩
  refine (product_writes (z := b) (w := 0) h (hW.keep e₅ (by simp [Store.inBlock]))
    hR rfl rfl rfl ?_ ?_).mono le_sup_left ?_
  · simp [Mem.Live, e₅.length_eq, e₄.length_eq, e₃.length_eq, e₂.length_eq, e₁.length_eq, ht]
    omega
  · simp [e₅.len_eq, e₄.len_eq, e₃.len_eq, e₂.len_eq, e₁.len_eq, (he b lb).1, hc]
  · rintro _ _ ⟨pt, hB⟩
    exact ⟨pt.trans (p₅.trans (p₄.trans (p₃.trans (p₂.trans p₁)))), hB⟩
variable {A : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin l) ℝ}
  {P : Matrix (Fin m) (Fin p) ℝ} {b o z w : ℕ}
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

/-- A joint batch followed by local reconstruction returns generalized Nyström.
The output buffer holds $\mathsf{gn}(\mathbf{A},\mathbf{X},\mathbf{P})$. -/
theorem generalizedNystrom_writes [ha : IsBatchedOracle I A] (h : ExactLocal I)
    {u j : ℕ} (hx : Stored s b o X) (hp : Stored s u j P)
    (hb : b < s.store.length) (hu : u < s.store.length)
    (hz : z < s.store.length) (hc : m * n ≤ s.store.len z) :
    Writes .total I τ generalizedNystrom.body
      (Env.frame [m, n, l, p] [(b, o), (u, j), (z, 0)]) (Store.inBlock z 0 (m * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0 (NLAlib.generalizedNystrom A X P)) s := by
  let a := s.store.length
  allocs_preserving [m * l, n * p]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz _ _).trans ht.2⟩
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
  refine ((reconstruct_writes (b := z) h hy hp' hv ?_ ?_ ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp [ev.len_eq, (he z hz).1, hc]
  · rintro _ _ ⟨htp, hB⟩
    rw [reconstruction_eq_generalizedNystrom] at hB
    exact ⟨htp.trans pos, hB⟩

/-- Two dependent batches return the projection onto the sketched range.
The output buffer holds $\mathsf{rsvd}(\mathbf{A},\mathbf{X})$. -/
theorem rsvd_writes [IsBatchedOracle I A] (h : ExactLocal I)
    (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : m * n ≤ s.store.len z) :
    Writes .total I τ rsvd.body (Env.frame [m, n, l] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * n)) (fun t => t.pos = s.pos ∧ Stored t z 0 (NLAlib.rsvd A X)) s := by
  let a := s.store.length
  allocs_preserving [m * l, n * l]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz _ _).trans ht.2⟩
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
  refine ((reconstruct_writes (b := z) h hy hy hv ?_ ?_ ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp [ev.len_eq, (he z hz).1, hc]
  · rintro _ _ ⟨htp, hB⟩
    rw [reconstruction_eq_rsvd] at hB
    exact ⟨htp.trans pos, hB⟩

variable {H : Matrix (Fin n) (Fin n) ℝ}

/-- Symmetry allows the same stored sketch to serve as both outer factors.
The output buffer holds $\mathsf{nystrom}(\mathbf{H},\mathbf{X})$. -/
theorem nystrom_writes [IsBatchedOracle I H] (h : ExactLocal I) (hH : H.IsHermitian)
    (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : n * n ≤ s.store.len z) :
    Writes .total I τ nystrom.body (Env.frame [n, l] [(b, o), (z, 0)])
      (Store.inBlock z 0 (n * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0 (NLAlib.nystrom H X)) s := by
  let a := s.store.length
  allocs_preserving [n * l]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz _ _).trans ht.2⟩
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
  refine ((reconstruct_writes (b := z) h hy hx' hy ?_ ?_ ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp [ev.len_eq, (he z hz).1, hc]
  · rintro _ _ ⟨htp, hB⟩
    rw [reconstruction_eq_nystrom hH] at hB
    exact ⟨htp.trans pos, hB⟩

/-- A scalar copy loop transfers a packed matrix into a disjoint scratch block. -/
theorem copy_writes (h : ExactLocal I) (hx : Stored s b o X)
    {len : IExp} (hn : len.eval ρ.idx = some (n * l))
    (ha : ∀ i, Operand.evalList (ρ.pushIdx i) ins = some [(b, o + i)])
    (hb : ∀ i, Operand.evalList (ρ.pushIdx i) outs = some [(z, w + i)])
    (hne : b ≠ z) (hc : w + n * l ≤ s.store.len z) :
    Writes .total I τ (.loop len (.call (Has.inj ScalarOp.copy) [] ins outs)) ρ
      (Store.inBlock z w (n * l)) (fun t => t.pos = s.pos ∧ Stored t z w X) s := by
  have hr := Store.readBlock_eq_some_iff.mp hx
  refine (writes_loop hn (fun _ => Store.inBlock z w (n * l)) (fun _ _ => le_rfl)
    (fun k t => t.pos = s.pos ∧ ∀ j < k, t.store.get z (w + j) =
      ((C).packFinMatrix X)[j]?) ⟨rfl, by simp⟩ ?_).mono le_rfl
        (fun _ _ ht => ⟨ht.1, Store.readBlock_eq_some_iff.mpr ⟨hr.1, ht.2⟩⟩)
  intro i hi t ht hp
  have hi' : i < ((C).packFinMatrix X).length := hr.1.symm ▸ hi
  have hg := (ht.get_eq (by simp [Store.inBlock, hne] :
    ¬Store.inBlock z w (n * l) b (o + i))).trans (hr.2 i hi)
  rw [List.getElem?_eq_getElem hi'] at hg
  refine (writes_call_un (md := .total) (g := fun a => some a) (h.scalar .copy)
    (x := (b, o + i)) (z := (z, w + i)) (ha i) (hb i) trivial hg rfl ?_).mono ?_ ?_
  · simp only [ht.len_eq]; omega
  · rintro _ _ ⟨rfl, hu, hv⟩
    exact ⟨rfl, by omega, by omega⟩
  · rintro u hu ⟨pos, ho⟩
    refine ⟨pos.trans hp.1, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact (hu.get_eq (by simp [Store.inBlock]; omega)).trans (hp.2 j hj)
    · rwa [List.getElem?_eq_getElem hi']

/-- Generalized Nyström with a local rank cap applied after reconstruction. -/
def truncatedGeneralizedNystrom : Routine Op CmpTst :=
  routine% [m, n, l, p, k] (X : n * l, P : m * p) → (B : m * n) {
    let F ← alloc (m * n);
    run generalizedNystrom [m, n, l, p] (X, P, F);
    run truncate [m, n, k] (F, B)
  }

/-- Rank truncation leaves the joint batch unchanged. -/
theorem truncatedGeneralizedNystrom_oracleCost (m n l p k : ℕ) :
    Count.oracleCost (stmtCost truncatedGeneralizedNystrom.body [m, n, l, p, k, 0, 0, 0]) =
      (1, l, p) := by
  simp [truncatedGeneralizedNystrom, stmtCost, IExp.evalList, IExp.eval,
    generalizedNystrom_oracleCost]

/-- Apply the local rank cap after the approximation is complete.
The output buffer holds $[\mathsf{gn}(\mathbf{A},\mathbf{X},\mathbf{P})]_k$. -/
theorem truncatedGeneralizedNystrom_writes [IsBatchedOracle I A] (h : ExactLocal I)
    (k : ℕ) {u j : ℕ} (hx : Stored s b o X) (hp : Stored s u j P)
    (hb : b < s.store.length) (hu : u < s.store.length)
    (hz : z < s.store.length) (hc : m * n ≤ s.store.len z) :
    Writes .total I τ truncatedGeneralizedNystrom.body
      (Env.frame [m, n, l, p, k] [(b, o), (u, j), (z, 0)]) (Store.inBlock z 0 (m * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0 (truncatedSVD (NLAlib.generalizedNystrom A X P) k))
      s := by
  allocs_preserving [m * n]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz _ _).trans ht.2⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = m * n := hl 0 (by simp)
  refine (generalizedNystrom_writes (A := A) (z := s.store.length) h
    (hx.extend he hb) (hp.extend he hu) ?_ ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((truncate_writes (z := z) h k hB ?_ ?_ ?_).in_frame rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp [ev.len_eq, (he z hz).1, hc]
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Exact subspace iteration followed by the final range projection.
Output $\mathsf{rsvd}(\mathbf{A},(\mathbf{A}^{\mathsf{T}}\mathbf{A})^q\mathbf{X})$. -/
theorem rsi_writes [IsBatchedOracle I A] (h : ExactLocal I) (q : ℕ)
    (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : m * n ≤ s.store.len z) :
    Writes .total I τ rsi.body (Env.frame [m, n, l, q] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0 (NLAlib.rsvd A ((Aᴴ * A) ^ q * X))) s := by
  let a := s.store.length
  allocs_preserving [n * l, m * l]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz _ _).trans ht.2⟩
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
  refine ((rsvd_writes (z := z) (A := A) h hG ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, eu.length_eq, ev.length_eq, ht] <;> omega
  · simp [eu.len_eq, ev.len_eq, (he z hz).1, hc]
  · exact fun _ _ ht => ⟨ht.1.trans (pu.trans pv), ht.2⟩

/-- Exact subspace iteration followed by the final Nyström approximation.
The output buffer holds $\mathsf{nystrom}(\mathbf{H},\mathbf{H}^q\mathbf{X})$. -/
theorem nystromSI_writes [IsBatchedOracle I H] (h : ExactLocal I) (hH : H.IsHermitian) (q : ℕ)
    (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : n * n ≤ s.store.len z) :
    Writes .total I τ nystromSI.body (Env.frame [n, l, q] [(b, o), (z, 0)])
      (Store.inBlock z 0 (n * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0 (NLAlib.nystrom H (H ^ q * X))) s := by
  let a := s.store.length
  allocs_preserving [n * l]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz _ _).trans ht.2⟩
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
  refine ((nystrom_writes (z := z) h hH hG ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, eu.length_eq, ev.length_eq, ht] <;> omega
  · simp [eu.len_eq, ev.len_eq, (he z hz).1, hc]
  · exact fun _ _ ht => ⟨ht.1.trans (pu.trans pv), ht.2⟩

end NLAlib.LowRank.Oracle
