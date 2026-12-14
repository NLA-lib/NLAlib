/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Processes.ArnoldiRecurrence
public import NLAlib.Matrix.Factorizations.MGS.Factor
public import NLAlib.Ops.Profiles.SingletonOracle
public import NLAlib.Ops.Logic.RoutineIntro

/-!
# Arnoldi by individual matrix queries

Retain the queried images alongside the basis. The projected Hessenberg matrix
can then be formed by local multiplication without another pass over the operator.
The loop has a fixed horizon. After breakdown the remaining columns are zero.

## Main results

* `NLAlib.Krylov.Arnoldi.basis` computes the basis and the queried images.
* `NLAlib.Krylov.Arnoldi.basis_oracleCost` counts the forward passes.
-/

@[expose] public section

namespace NLAlib.Krylov.Arnoldi

open Ops
open scoped Matrix

variable {Op : Type} [Has ScalarOp Op] [Has Blas1Op Op] [Has BatchedOperatorOp Op]

/-- One column of the image is retained before orthogonalizing its copy. -/
def advance : Stmt Op CmpTst := ops% [n, j] (V, Y, t) → () {
  run BatchedOperatorOp.matvec [n, n] (V[n * j], Y[n * j]);
  call (Has.inj Blas1Op.copy) [n] (Y[n * j]) → (V[n * (j + 1)]);
  run MGS.factorColumn [n, j + 1] (V, t)
}

/-- The first column is the normalized start. Each subsequent column uses one query. -/
def basis : Routine Op CmpTst :=
  routine% [n, k] (B : n) → (V : (k + 1) * n, Y : k * n) {
    let t ← alloc 2;
    call (Has.inj Blas1Op.copy) [n] (B) → (V);
    run MGS.factorColumn [n, 0] (V, t);
    for j < k {
      run advance [n, j] (V, Y, t)
    }
  }

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {I : Interp Op CmpTst ℝ}
  {τ : Tape ℝ} {μ : Mem ℝ}

private theorem norm_eq (w : Fin n → ℝ) :
    (if RCLike.re (star w ⬝ᵥ w) = 0 then List.ofFn w else
      List.ofFn fun i : Fin n => w i / RCLike.ofReal (Real.sqrt (RCLike.re (star w ⬝ᵥ w)))) =
    List.ofFn ((‖WithLp.toLp 2 w‖⁻¹ : ℝ) • w) := by
  rw [EuclideanSpace.star_dotProduct_self_eq_coe_norm_sq]
  by_cases hw : w = 0
  · simp [hw]
  · have h : ‖WithLp.toLp 2 w‖ ≠ 0 := by simpa using hw
    simp [h, Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv, mul_comm, Pi.smul_def]

omit [Has BatchedOperatorOp Op] in
private theorem column_writes (hS : IsScalar RCLikeBlas.machine I)
    (hB : RCLikeBlas.IsExact I) (hC : IsCmp RCLike.re I)
    {j : ℕ} {v t : ℕ × ℕ} (Q : ℕ → Fin n → ℝ) (w : Fin n → ℝ)
    (hl : μ.Live [v, t]) (hne : t.1 ≠ v.1)
    (hq : ∀ i < j, μ.store.readBlock v.1 (v.2 + n * i) n = some (List.ofFn (Q i)))
    (hw : μ.store.readBlock v.1 (v.2 + n * j) n = some (List.ofFn w))
    (ht : t.2 + 2 ≤ μ.store.len t.1) (hz : v.2 + n * j + n ≤ μ.store.len v.1) :
    Writes .total I τ MGS.factorColumn (Env.frame [n, j] [v, t])
      (Store.inBlock v.1 (v.2 + n * j) n ⊔ Store.inBlock t.1 t.2 2)
      (fun ν => ν.pos = μ.pos ∧ ν.store.readBlock v.1 (v.2 + n * j) n =
        some (List.ofFn ((‖WithLp.toLp 2 (mgsSweep Q w j)‖⁻¹ : ℝ) • mgsSweep Q w j))) μ := by
  let z := (v.1, v.2 + n * j)
  have hl' : μ.Live [v, z, t] := by simp [z] at hl ⊢; tauto
  have hdis : ∀ i < j, Fp.Disj (Store.inBlock t.1 t.2 1 ⊔ Store.inBlock z.1 z.2 n)
      (Store.inBlock v.1 (v.2 + n * i) n) := by
    intro i hi
    have h := Nat.mul_le_mul_left n hi
    rw [Nat.mul_succ] at h
    exact Fp.disj_sup_left.mpr ⟨Fp.disj_inBlock_of_ne hne,
      (Fp.disj_inBlock_of_le (by dsimp [z]; omega)).symm⟩
  unfold MGS.factorColumn
  refine Writes.seq_le ((MGS.sweep_writes hS hB Q w hl' hq hw hdis
    (Fp.disj_inBlock_of_ne hne) (by omega) hz).in_frame rfl rfl hl') ?_ ?_
  · exact sup_le ((Fp.inBlock_le_inBlock le_rfl (by omega)).trans le_sup_right) le_sup_left
  intro ν hf hp
  have hl'' : ν.Live [z, t] := by simpa [z] using hl.congr hf.length_eq
  refine ((MGS.normalize_writes hS hB hC (mgsSweep Q w j) hl'' hp.2
    (Fp.disj_inBlock_of_ne hne) (by rwa [hf.len_eq]) (by rwa [hf.len_eq])).in_frame
    rfl rfl hl'').mono (sup_le le_sup_right le_sup_left) ?_
  intro ξ _ hn
  exact ⟨hn.1.trans hp.1, by rw [← norm_eq]; exact hn.2⟩

private def region (v y t : ℕ × ℕ) (n j : ℕ) : Fp :=
  Store.inBlock y.1 (y.2 + n * j) n ⊔
    (Store.inBlock v.1 (v.2 + n * (j + 1)) n ⊔ Store.inBlock t.1 t.2 2)

private def Prefix (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (v y : ℕ × ℕ) (j : ℕ) (s : Store ℝ) : Prop :=
  (∀ i ≤ j, s.readBlock v.1 (v.2 + n * i) n = some (List.ofFn (arnoldiState A b i i))) ∧
  ∀ i < j, s.readBlock y.1 (y.2 + n * i) n = some (List.ofFn (A *ᵥ arnoldiState A b i i))

variable [ha : IsBatchedOracle I A]

private theorem advance_writes (hS : IsScalar RCLikeBlas.machine I)
    (hB : RCLikeBlas.IsExact I) (hC : IsCmp RCLike.re I)
    {b : Fin n → ℝ} {j : ℕ} {v y t : ℕ × ℕ}
    (hl : μ.Live [v, y, t]) (hvy : v.1 ≠ y.1) (htv : t.1 ≠ v.1) (hty : t.1 ≠ y.1)
    (hv : v.2 + n * (j + 1) + n ≤ μ.store.len v.1)
    (hy : y.2 + n * j + n ≤ μ.store.len y.1) (ht : t.2 + 2 ≤ μ.store.len t.1)
    (h : Prefix A b v y j μ.store) :
    Writes .total I τ advance (Env.frame [n, j] [v, y, t]) (region v y t n j)
      (fun ξ => ξ.pos = μ.pos ∧ Prefix A b v y (j + 1) ξ.store) μ := by
  let x := (v.1, v.2 + n * j)
  let z := (y.1, y.2 + n * j)
  let u := (v.1, v.2 + n * (j + 1))
  have hl₁ : μ.Live [x, z] := by simp [x, z] at hl ⊢; tauto
  unfold advance
  refine Writes.seq_le ((SingletonOracle.column_writes (A := A) (ha.exact_call .forward)
    hl₁ (h.1 j le_rfl) hy).in_frame rfl rfl hl₁) le_sup_left ?_
  intro ν hf ⟨hp, hz⟩
  have hl₂ : ν.Live [z, u] := by simp [z, u, hf.length_eq] at hl ⊢; tauto
  refine Writes.seq_le (RCLikeBlas.writes_copy hB rfl rfl rfl hl₂ hz
    (.inl (Fp.disj_inBlock_of_ne hvy.symm)) (by rw [hf.len_eq]; exact hv))
    (le_sup_of_le_right le_sup_left) ?_
  intro ξ hg ⟨hp', hu⟩
  have hl₃ : ξ.Live [v, t] := by simp [hg.length_eq, hf.length_eq] at hl ⊢; tauto
  have hq : ∀ i < j + 1, ξ.store.readBlock v.1 (v.2 + n * i) n =
      some (List.ofFn (arnoldiState A b j i)) := by
    intro i hi
    have hi' := Nat.mul_le_mul_left n hi
    rw [Nat.mul_succ] at hi'
    rw [arnoldiState_apply_of_le A b (Nat.le_of_lt_succ hi)]
    refine hg.readBlock_of (hf.readBlock_of (h.1 i (by omega)) ?_) ?_ <;>
      intro a ha hb <;> simp only [z, fpNF] at hb <;> omega
  refine ((column_writes hS hB hC (arnoldiState A b j) (A *ᵥ arnoldiState A b j j)
    hl₃ htv hq hu (by rw [hg.len_eq, hf.len_eq]; exact ht)
    (by rw [hg.len_eq, hf.len_eq]; exact hv)).in_frame rfl rfl hl₃).mono le_sup_right ?_
  intro ω hk ⟨hp'', hw⟩
  refine ⟨hp''.trans (hp'.trans hp), ?_, ?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · simpa [arnoldiState, arnoldiStep] using hw
    · have hi' := Nat.mul_le_mul_left n hi
      rw [Nat.mul_succ] at hi'
      rw [← arnoldiState_apply_of_le A b (Nat.le_of_lt_succ hi)]
      exact hk.readBlock_of (hq i hi) (by intro a ha hb; simp only [fpNF] at hb; omega)
  · intro i hi
    have hread : ν.store.readBlock y.1 (y.2 + n * i) n =
        some (List.ofFn (A *ᵥ arnoldiState A b i i)) := by
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi
      · exact hz
      · have hi' := Nat.mul_le_mul_left n hi
        rw [Nat.mul_succ] at hi'
        exact hf.readBlock_of (h.2 i hi) (by intro a ha hb; simp only [z, fpNF] at hb; omega)
    refine hk.readBlock_of (hg.readBlock_of hread ?_) ?_ <;>
      intro a ha hb <;> simp only [fpNF] at hb <;> omega

local notation "codec" => EntryCodec.scalar ℝ

/-- The two packed outputs are the computed basis and the images of its first k columns. -/
theorem basis_writes (hS : IsScalar RCLikeBlas.machine I)
    (hB : RCLikeBlas.IsExact I) (hC : IsCmp RCLike.re I)
    (b : Fin n → ℝ) (k : ℕ) {x v y : ℕ × ℕ}
    (hl : μ.Live [x, v, y]) (hxv : x.1 ≠ v.1) (hvy : v.1 ≠ y.1)
    (hx : μ.store.readBlock x.1 x.2 n = some (List.ofFn b))
    (hv : v.2 + (k + 1) * n ≤ μ.store.len v.1)
    (hy : y.2 + k * n ≤ μ.store.len y.1) :
    Writes .total I τ (basis (Op := Op)).body (Env.frame [n, k] [x, v, y])
      (Fp.blocks [v, y] [(k + 1) * n, k * n])
      (fun ξ => ξ.pos = μ.pos ∧ ξ.readBlocks [v, y] [(k + 1) * n, k * n] =
        some [(codec).packFinMatrix (mgsArnoldiMatrix A b (k + 1)),
          (codec).packFinMatrix (A * mgsArnoldiMatrix A b k)]) μ := by
  obtain ⟨hxL, hvL, hyL⟩ : x.1 < μ.store.length ∧ v.1 < μ.store.length ∧
      y.1 < μ.store.length := by simpa using hl
  refine writes_allocs_readBlocks (lens := [.const 2]) (ns := [2]) rfl
    (by simp; omega) fun s hs hlen hbelow => ?_
  let t := (μ.store.length, 0)
  have ht : t.2 + 2 ≤ s.len t.1 := by simp [t, show s.len μ.store.length = 2 from
    by simpa using hlen 0 (by simp)]
  have hv' : v.2 + (k + 1) * n ≤ s.len v.1 := by rwa [hbelow.len_of _ hvL]
  have hy' : y.2 + k * n ≤ s.len y.1 := by rwa [hbelow.len_of _ hyL]
  have hsize : s.length = μ.store.length + 1 := hs
  have hv0 : v.2 + n ≤ s.len v.1 := by rw [Nat.succ_mul] at hv'; omega
  have hl₀ : (⟨s, μ.pos⟩ : Mem ℝ).Live [x, v] := by simp; omega
  let F := Fp.blocks [v, y] [(k + 1) * n, k * n] ⊔ Fp.above μ.store.length
  have hV (i : ℕ) (hi : i ≤ k) : Store.inBlock v.1 (v.2 + n * i) n ≤ F := by
    have h := Nat.mul_le_mul_right n (Nat.succ_le_succ hi)
    change (i + 1) * n ≤ (k + 1) * n at h
    rw [Nat.succ_mul, Nat.mul_comm i] at h
    exact le_sup_of_le_left (le_sup_of_le_left (Fp.inBlock_le_inBlock (by omega) (by omega)))
  have hT : Store.inBlock t.1 t.2 2 ≤ F := Fp.inBlock_le_sup_above le_rfl
  refine Writes.seq_le (RCLikeBlas.writes_copy hB rfl rfl rfl hl₀
    (hbelow.readBlock_of hxL hx) (.inl (Fp.disj_inBlock_of_ne hxv)) hv0)
    (by simpa [F] using hV 0 (Nat.zero_le k)) ?_
  intro ν hf ⟨hp, hb⟩
  have hl₁ : ν.Live [v, t] := by simp [t, hf.length_eq]; omega
  refine Writes.seq_le ((column_writes hS hB hC (j := 0) (fun _ => 0) b hl₁
    (by dsimp [t]; omega) (by simp) (by simpa using hb)
    (by rw [hf.len_eq]; exact ht) (by simpa [hf.len_eq] using hv0)).in_frame rfl rfl hl₁)
    (sup_le (hV 0 (Nat.zero_le k)) hT) ?_
  intro ξ hg ⟨hp', hv₁⟩
  let P := fun i (m : Mem ℝ) => m.pos = μ.pos ∧ Prefix A b v y i m.store
  have h0 : P 0 ξ := by
    refine ⟨hp'.trans hp, ?_, by simp⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simpa [arnoldiState, mgsSweep] using hv₁
  refine (writes_loop (N := k) rfl (fun _ => F) (fun _ _ => le_rfl) P h0 ?_).mono le_rfl ?_
  · intro j hj η hh hη
    have hsize' : η.store.length = μ.store.length + 1 := by
      rw [hh.length_eq, hg.length_eq, hf.length_eq]; exact hsize
    have hl₂ : η.Live [v, y, t] := by simp [t]; omega
    have h₁ := Nat.mul_le_mul_right n (Nat.succ_le_succ hj)
    have h₂ := Nat.mul_le_mul_right n hj
    change (j + 1) * n ≤ k * n at h₂
    change (j + 1 + 1) * n ≤ (k + 1) * n at h₁
    rw [Nat.succ_mul, Nat.mul_comm (j + 1)] at h₁
    rw [Nat.succ_mul, Nat.mul_comm j] at h₂
    have hY : Store.inBlock y.1 (y.2 + n * j) n ≤ F :=
      le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_left
        (Fp.inBlock_le_inBlock (by omega) (by omega))))
    refine ((advance_writes hS hB hC hl₂ hvy (by dsimp [t]; omega) (by dsimp [t]; omega)
      (by
          rw [hh.len_eq, hg.len_eq, hf.len_eq]
          have hz : v.2 + n * (j + 1) + n ≤ s.len v.1 := by omega
          exact hz)
      (by
          rw [hh.len_eq, hg.len_eq, hf.len_eq]
          have hz : y.2 + n * j + n ≤ s.len y.1 := by omega
          exact hz)
      (by rw [hh.len_eq, hg.len_eq, hf.len_eq]; exact ht)
      hη.2).in_frame rfl rfl hl₂).mono (sup_le hY (sup_le (hV _ hj) hT)) ?_
    intro ω _ hw
    exact ⟨hw.1.trans hη.1, hw.2⟩
  · intro ω _ hw
    refine ⟨hw.1, Mem.readBlocks_of_cons (Store.readBlock_scalar_matrix_of_columns _ ?_)
      (Mem.readBlocks_of_cons (Store.readBlock_scalar_matrix_of_columns _ ?_) rfl)⟩
    · intro i
      rw [Nat.mul_comm i.val]
      exact hw.2.1 i (Nat.le_of_lt_succ i.isLt)
    · intro i
      rw [Nat.mul_comm i.val]
      exact hw.2.2 i i.isLt

/-- Column-major basis and image arrays at the requested horizon. -/
noncomputable def basisSpec (A : Matrix (Fin n) (Fin n) ℝ) : Routine.Spec ℝ :=
  spec% [m, k] (bs) → (vs, ys) requires m = n ensures
    vs = (codec).packFinMatrix (mgsArnoldiMatrix A (decv id n bs) (k + 1)) ∧
    ys = (codec).packFinMatrix (A * mgsArnoldiMatrix A (decv id n bs) k)

/-- The exact program agrees with the zero-safe recurrence even after breakdown. -/
theorem basis_meets (hS : IsScalar RCLikeBlas.machine I)
    (hB : RCLikeBlas.IsExact I) (hC : IsCmp RCLike.re I) :
    basis.Meets I (basisSpec A) := by
  routine_intro [m, k] (B, V, Y) reads (bs) memory μ
  obtain rfl : n = m := Eq.symm hpre
  have hx : μ.store.readBlock B.1 B.2 n = some (List.ofFn (decv id n bs)) := by
    rwa [ofFn_decv (Store.length_of_readBlock hbs)]
  obtain ⟨hv, hy⟩ : V.2 + (k + 1) * n ≤ μ.store.len V.1 ∧
      Y.2 + k * n ≤ μ.store.len Y.1 := by simpa using hroom
  refine (basis_writes (A := A) hS hB hC _ k (x := B) (v := V) (y := Y)
    (by simpa using hl) hBV hVY hx hv hy).mono le_rfl ?_
  intro ξ _ hp
  exact ⟨hp.1, [_, _], hp.2, rfl, rfl⟩

/-- Multiplication of the retained blocks gives the computed Hessenberg coefficients. -/
theorem projected_eq (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (k : ℕ) :
    (mgsArnoldiMatrix A b (k + 1))ᴴ * (A * mgsArnoldiMatrix A b k) =
      mgsArnoldiHessenberg A b k := by
  rw [mgsArnoldiMatrix_eq_arnoldiMatrix, mgsArnoldiMatrix_eq_arnoldiMatrix,
    mgsArnoldiHessenberg_eq, Matrix.mul_assoc]

section Counts

variable [Apart BatchedOperatorOp ScalarOp Op] [Apart BatchedOperatorOp Blas1Op Op]

omit [Has ScalarOp Op] [Has Blas1Op Op] [Apart BatchedOperatorOp ScalarOp Op]
    [Apart BatchedOperatorOp Blas1Op Op] in
private theorem noTest (q : CmpTst) (d : List ℕ) :
    Count.oracleCost (Count.test q d (Op := Op)) = 0 := by
  simp [Count.oracleCost, Count.test, Count.lift_single]

/-- Each round submits a single forward column, including a zero column after breakdown. -/
theorem basis_oracleCost (n k b v y : ℕ) :
    Count.oracleCost (stmtCost (basis (Op := Op)).body [n, k, b, v, y]) = (k, k, 0) := by
  simp [basis, advance, BatchedOperatorOp.matvec, SingletonOracle.column, MGS.factorColumn,
    MGS.sweepRoutine, MGS.sweep, MGS.reduce, MGS.normalize, MGS.normalizeGuard,
    stmtCost, useCost, testCost, noTest, map_sum, BatchedOperatorOp.cost]

end Counts

end NLAlib.Krylov.Arnoldi
