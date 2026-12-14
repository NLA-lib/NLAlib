/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.OracleFactors

/-!
# Exact execution of packed block Krylov iterations

A Krylov level stores consecutive columns. Reindexing the columns recovers
the mathematical block matrix, including runs of width or depth zero.

## Main results

* `NLAlib.LowRank.Oracle.nystromBKI_writes` uses shifted views of the powers.
* `NLAlib.LowRank.Oracle.rbkiSum_writes` joins the shared and extra levels.
-/

@[expose] public section

namespace NLAlib.LowRank.Oracle

open Ops Ops.RealKernels
open scoped Matrix

local notation "Op" => DenseSpectralOracleOp
local notation "MachineR" => Interp Op CmpTst ℝ
local notation "C" => EntryCodec.scalar ℝ

variable {m n l p : ℕ} {s : Mem ℝ} {I : MachineR} {τ : Tape ℝ}

open scoped MatrixOrder

variable {X : Matrix (Fin n) (Fin l) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {Z : Matrix (Fin n) (Fin p) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
  {b z o w : ℕ}

private def join (X : Matrix (Fin n) (Fin l) ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin (l + p)) ℝ :=
  (Matrix.fromCols X Z).submatrix id finSumFinEquiv.symm

private theorem stored_join (hx : Stored s b o X) (hz : Stored s b (o + l * n) Z) :
    Stored s b o (join X Z) := by
  refine Stored.of_get fun i j => ?_
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j with
  | inl j =>
    rw [join, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    exact hx.get i j
  | inr j =>
    rw [join, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    simpa [Fin.natAdd, add_mul, add_assoc] using hz.get i j

private theorem stored_right (hx : Stored s b o (join X Z)) :
    Stored s b (o + l * n) Z := by
  refine Stored.of_get fun i j => ?_
  have hg := hx.get i (finSumFinEquiv (.inr j))
  rw [join, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hg
  simpa [Fin.natAdd, add_mul, add_assoc] using hg

private noncomputable def stack (G : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin l) ℝ)
    (q : ℕ) : Matrix (Fin n) (Fin (q * l)) ℝ :=
  (blockKrylovMatrix G X q).submatrix id finProdFinEquiv.symm

private theorem stored_stack {q : ℕ}
    (f : ℕ → Matrix (Fin n) (Fin l) ℝ)
    (hf : ∀ j < q, Stored s b (o + j * l * n) (f j))
    (Y : Matrix (Fin n) (Fin (q * l)) ℝ)
    (hy : ∀ (i : Fin n) (j : Fin q) (k : Fin l), Y i (finProdFinEquiv (j, k)) = f j i k) :
    Stored s b o Y := by
  refine Stored.of_get fun i j => ?_
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [hy]
  have e : o + (finProdFinEquiv (j, k) * n + i : ℕ) = o + j * l * n + (k * n + i) := by
    simp [finProdFinEquiv]; ring
  rw [e]
  exact (hf j j.isLt).get i k

private theorem stack_apply (G : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin l) ℝ)
    {q : ℕ} (i : Fin n) (j : Fin q) (k : Fin l) :
    stack G X q i (finProdFinEquiv (j, k)) = (G ^ (j : ℕ) * X) i k := by
  rw [stack, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

private theorem stack_range (G : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin l) ℝ)
    (q : ℕ) : Set.range (stack G X q).col = Set.range (blockKrylovMatrix G X q).col :=
  by
    ext v
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨finProdFinEquiv.symm j, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨k, rfl⟩ := finProdFinEquiv.symm.surjective j
      exact ⟨k, rfl⟩

private theorem stored_keep {t : Mem ℝ} {i k : ℕ} (hx : Stored s b o X)
    (he : s.store.EqOff (Store.inBlock z i k) t.store) (hd : b ≠ z ∨ o + n * l ≤ i ∨ i + k ≤ o) :
    Stored t b o X := by
  exact he.readBlock_of hx (by intro j hj; unfold Store.inBlock; omega)

private theorem index_le {i j a : ℕ} (h : i < j) :
    i * l * a + a * l ≤ j * l * a := by
  convert Nat.mul_le_mul_right a (Nat.mul_le_mul_right l (Nat.succ_le_of_lt h)) using 1
  rw [Nat.succ_eq_add_one]; ring

/-- Exact block Krylov Nyström from two overlapping views of the power sequence.
The output buffer holds $\mathsf{nystromBKI}(\mathbf{H},\mathbf{X},q)$. -/
theorem nystromBKI_writes [IsBatchedOracle I H] (h : ExactLocal I) (hH : H.PosSemidef)
    (q : ℕ) (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : n * n ≤ s.store.len z) :
    Writes .total I τ nystromBKI.body (Env.frame [n, l, q] [(b, o), (z, 0)])
      (Store.inBlock z 0 (n * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0 (NLAlib.nystromBKI H X q)) s := by
  let a := s.store.length
  allocs_preserving [(q + 1) * n * l]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz _ _).trans ht.2⟩
  intro t ht hl he
  change t.length = a + 1 at ht
  have h₀ : t.len a = (q + 1) * n * l := hl 0 (by simp)
  change b < a at hb
  change z < a at hz
  refine (copy_writes (w := 0) (z := a) h (hx.extend he hb) rfl (fun _ => rfl)
    (fun i => by simp [Operand.evalList, Operand.eval, Env.pushIdx, IExp.eval, a])
    hb.ne ?_).seq_le (Fp.inBlock_le_sup_above le_rfl) ?_
  · simp [h₀, add_mul]
  rintro v ev ⟨pv, hX⟩
  refine (writes_loop (m := v) (N := q) rfl (fun _ => Fp.above a) (fun _ _ => le_rfl)
    (fun j w => w.pos = v.pos ∧ ∀ i ≤ j, Stored w a (i * n * l) (H ^ i * X))
    ⟨rfl, by simpa using hX⟩ ?_).seq_le le_sup_right ?_
  · rintro i hi w ew ⟨pw, hG⟩
    refine (forward_writes (A := H) (z := a) (w := (i + 1) * n * l)
      (hG i le_rfl) rfl rfl rfl (by simp [ew.length_eq, ev.length_eq, ht])
      (by simp [ew.length_eq, ev.length_eq, ht]) ?_).mono (fun _ _ g => g.1.ge) ?_
    · simp only [ew.len_eq, ev.len_eq, h₀]
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (index_le (l := l) (a := n) (Nat.succ_lt_succ hi))
    rintro u eu ⟨pu, hY⟩
    refine ⟨pu.trans pw, fun j hj => ?_⟩
    rcases lt_or_eq_of_le hj with hj | rfl
    · refine stored_keep (hG j (by omega)) eu (.inr (.inl ?_))
      simpa [mul_assoc, mul_comm, mul_left_comm] using (index_le (l := l) (a := n) hj)
    · rwa [pow_succ', Matrix.mul_assoc]
  rintro u eu ⟨pu, hG⟩
  have hP : Stored u a 0 (stack H X q) := by
    refine stored_stack (fun i => H ^ i * X) ?_ _ (stack_apply H X)
    intro i hi
    simpa [mul_assoc, mul_comm, mul_left_comm] using hG i hi.le
  have hY : Stored u a (n * l) (H * stack H X q) := by
    refine stored_stack (fun i => H * (H ^ i * X)) ?_ _ ?_
    · intro i hi
      have hstep := hG (i + 1) hi
      rw [pow_succ', Matrix.mul_assoc, show (i + 1) * n * l = n * l + i * l * n by ring] at hstep
      exact hstep
    · intro i j k
      simp only [Matrix.mul_apply, stack_apply]
  refine ((reconstruct_writes (b := z) h hY hP hY ?_ ?_ ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, eu.length_eq, ev.length_eq, ht] <;> omega
  · simp [eu.len_eq, ev.len_eq, (he z hz).1, hc]
  · rintro _ _ ⟨pt, hB⟩
    have eq : NLAlib.nystrom H (stack H X q) = NLAlib.nystromBKI H X q := by
      apply hH.nystrom_eq_of_range_eq
      rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, stack_range]
    rw [reconstruction_eq_nystrom hH.isHermitian, eq] at hB
    exact ⟨pt.trans (pu.trans pv), hB⟩

private def tailRegion (a g y : ℕ) : Fp :=
  fun b i => (b = a ∧ g ≤ i) ∨ (b = a + 1 ∧ y ≤ i)

private theorem keepPrefix {a g y : ℕ} {t : Mem ℝ} (hx : Stored s b o X)
    (he : s.store.EqOff (tailRegion a g y) t.store)
    (hg : b = a → o + l * n ≤ g) (hy : b = a + 1 → o + l * n ≤ y) :
    Stored t b o X := by
  refine he.readBlock_of hx ?_
  intro i hi
  rw [mul_comm] at hi
  unfold tailRegion
  omega

private theorem tail_le {a g y : ℕ} {F : Fp} :
    tailRegion a g y ≤ F ⊔ Fp.above a := by
  rintro b i (⟨rfl, _⟩ | ⟨rfl, _⟩)
  · exact Or.inr le_rfl
  · exact Or.inr (Nat.le_succ _)

private theorem paired [IsBatchedOracle I A] {ρ : Env} {len : IExp}
    {dx dy : List IExp} {src dst arg out : List Operand} {a g y q : ℕ}
    (hx : Stored s a g X) (hl : a + 1 < s.store.length)
    (hg : g + (q + 1) * l * n ≤ s.store.len a)
    (hy : y + q * l * m ≤ s.store.len (a + 1))
    (hn : len.eval ρ.idx = some q)
    (hd : ∀ i, IExp.evalList (ρ.pushIdx i).idx dx = some [l])
    (hd' : ∀ i, IExp.evalList (ρ.pushIdx i).idx dy = some [l])
    (hs : ∀ i, Operand.evalList (ρ.pushIdx i) src = some [(a, g + i * l * n)])
    (ht : ∀ i, Operand.evalList (ρ.pushIdx i) dst = some [(a + 1, y + i * l * m)])
    (hu : ∀ i, Operand.evalList (ρ.pushIdx i) arg = some [(a + 1, y + i * l * m)])
    (hv : ∀ i, Operand.evalList (ρ.pushIdx i) out = some [(a, g + (i + 1) * l * n)]) :
    let G := Aᴴ * A
    let K := stack G X q
    Writes .total I τ (.loop len (.seq (.call (Has.inj BatchedOperatorOp.forward) dx src dst)
      (.call (Has.inj BatchedOperatorOp.adjoint) dy arg out))) ρ (tailRegion a (g + l * n) y)
      (fun t => t.pos = s.pos ∧ Stored t a (g + q * l * n) (G ^ q * X) ∧
        Stored t (a + 1) y (A * K) ∧ Stored t a (g + l * n) (Aᴴ * (A * K))) s := by
  intro G K
  refine (writes_loop hn (fun _ => tailRegion a (g + l * n) y) (fun _ _ => le_rfl)
    (fun j t => t.pos = s.pos ∧
      (∀ i ≤ j, Stored t a (g + i * l * n) (G ^ i * X)) ∧
      ∀ i < j, Stored t (a + 1) (y + i * l * m) (A * (G ^ i * X)))
    ⟨rfl, by simpa using hx, by simp⟩ ?_).mono le_rfl ?_
  · rintro i hi t et ⟨pt, hG, hY⟩
    refine (forward_writes (A := A) (hG i le_rfl) (hd i) (hs i) (ht i)
      (by rw [et.length_eq]; omega) (by rwa [et.length_eq]) ?_).seq_le ?_ ?_
    · rw [et.len_eq, add_assoc]
      exact (Nat.add_le_add_left (index_le hi) y).trans hy
    · rintro _ _ ⟨rfl, he, _⟩
      exact Or.inr ⟨rfl, by omega⟩
    rintro u eu ⟨pu, hF⟩
    refine (adjoint_writes (A := A) hF (hd' i) (hu i) (hv i)
      (by rwa [eu.length_eq, et.length_eq]) (by rw [eu.length_eq, et.length_eq]; omega)
      ?_).mono ?_ ?_
    · rw [eu.len_eq, et.len_eq, add_assoc]
      exact (Nat.add_le_add_left (index_le (Nat.succ_lt_succ hi)) g).trans hg
    · rintro _ _ ⟨rfl, he, _⟩
      exact Or.inl ⟨rfl, le_trans (by simp [add_mul]) he⟩
    rintro v ev ⟨pv, hT⟩
    refine ⟨pv.trans (pu.trans pt), fun j hj => ?_, fun j hj => ?_⟩
    · rcases lt_or_eq_of_le hj with hj | rfl
      · refine stored_keep (stored_keep (hG j (by omega)) eu (.inl (by omega))) ev
          (.inr (.inl ?_))
        rw [add_assoc]
        exact Nat.add_le_add_left (index_le hj) g
      · rw [pow_succ', Matrix.mul_assoc, show G = Aᴴ * A from rfl, Matrix.mul_assoc]
        exact hT
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · refine stored_keep (stored_keep (hY j hj) eu (.inr (.inl ?_))) ev (.inl (by omega))
        rw [add_assoc]
        exact Nat.add_le_add_left (index_le hj) y
      · exact stored_keep hF ev (.inl (by omega))
  · rintro t _ ⟨pt, hG, hY⟩
    refine ⟨pt, hG q le_rfl, stored_stack _ hY _ ?_,
      stored_stack (fun i => G ^ (i + 1) * X) ?_ _ ?_⟩
    · intro i j k
      simp only [K, Matrix.mul_apply, stack_apply]
    · intro i hi
      rw [show g + l * n + i * l * n = g + (i + 1) * l * n by ring]
      exact hG _ hi
    · intro i j k
      rw [pow_succ', Matrix.mul_assoc, show G = Aᴴ * A from rfl, Matrix.mul_assoc]
      simp only [K, G, Matrix.mul_apply, stack_apply]

private theorem mul_join (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin l) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) : A * join X Z = join (A * X) (A * Z) := by
  ext i j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j <;> simp only [join, Matrix.mul_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, id_eq, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

private theorem range_cols {α β : Type} (U : Matrix (Fin n) α ℝ) (V : Matrix (Fin n) β ℝ) :
    Set.range (Matrix.fromCols U V).col = Set.range U.col ∪ Set.range V.col := by
  ext x
  constructor
  · rintro ⟨i | j, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr j, rfl⟩

private theorem join_range (X : Matrix (Fin n) (Fin l) ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    Set.range (join X Z).col = Set.range X.col ∪ Set.range Z.col := by
  rw [← range_cols]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨finSumFinEquiv.symm i, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := finSumFinEquiv.symm.surjective i
    exact ⟨j, rfl⟩

private theorem joined_powers (G : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin l) ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) (r : ℕ) :
    Set.range (blockKrylovMatrix G (join Z X) r).col =
      Set.range (blockKrylovMatrix G (Matrix.fromCols Z X) r).col := by
  ext v
  have eq (i : Fin r) (j : Fin (p + l)) :
      (blockKrylovMatrix G (join Z X) r).col (i, j) =
        (blockKrylovMatrix G (Matrix.fromCols Z X) r).col (i, finSumFinEquiv.symm j) := by
    funext k
    simp [Matrix.col, blockKrylovMatrix, join,
      Matrix.mul_apply]
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨_, (eq i j).symm⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    obtain ⟨k, rfl⟩ := finSumFinEquiv.symm.surjective j
    exact ⟨_, eq i k⟩

private theorem packed_eq (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin l) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (r d : ℕ) :
    let G := Aᴴ * A
    let K := join (stack G (join Z X) r) (stack G (G ^ r * X) d)
    reconstruction (A * K) (A * K) (Aᴴ * (A * K)) = NLAlib.rbkiSum A X Z (r + d) r := by
  dsimp only
  rw [← reconstruction_eq_rbkiSum, reconstruction_eq_rsvd, reconstruction_eq_rsvd,
    NLAlib.rsvd, NLAlib.rsvd]
  congr 1
  apply rangeProjector_inj.mpr
  apply range_mul_eq_of_range_eq
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, join_range, stack_range,
    stack_range, range_cols, joined_powers]

/-- Both starts share the first levels. The remaining levels continue the first start.
The output buffer holds $\mathsf{rbkiSum}(\mathbf{A},\mathbf{X},\mathbf{Z},r+d,r)$. -/
theorem rbkiSum_writes [IsBatchedOracle I A] (h : ExactLocal I) (r d : ℕ)
    {c j : ℕ} (hx : Stored s b o X) (hz : Stored s c j Z)
    (hb : b < s.store.length) (hc : c < s.store.length)
    (hz' : z < s.store.length) (hout : m * n ≤ s.store.len z) :
    Writes .total I τ rbkiSum.body
      (Env.frame [m, n, l, p, r, d] [(b, o), (c, j), (z, 0)])
      (Store.inBlock z 0 (m * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0 (NLAlib.rbkiSum A X Z (r + d) r)) s := by
  let a := s.store.length
  let G := Aᴴ * A
  let L := p + l
  allocs_preserving [n * ((r + 1) * L + d * l), m * (r * L + d * l)]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz' _ _).trans ht.2⟩
  intro t ht hl he
  change t.length = a + 2 at ht
  have h₀ : t.len a = n * ((r + 1) * L + d * l) := hl 0 (by simp)
  have h₁ : t.len (a + 1) = m * (r * L + d * l) := hl 1 (by simp)
  change b < a at hb
  change c < a at hc
  change z < a at hz'
  have hroom : n * p + n * l ≤ t.len a := by
    rw [h₀, ← mul_add]
    exact Nat.mul_le_mul_left n (by dsimp [L]; rw [add_mul, one_mul]; omega)
  refine (copy_writes (z := a) (w := 0) h (hz.extend he hc) rfl (fun _ => rfl)
    (fun i => by simp [Operand.evalList, Operand.eval, Env.pushIdx, IExp.eval, a])
    hc.ne (by simp only; omega)).seq_le (Fp.inBlock_le_sup_above le_rfl) ?_
  rintro u eu ⟨pu, hZ⟩
  have hx' := (hx.extend he hb).keep eu (by simp [Store.inBlock, hb.ne])
  refine (copy_writes (z := a) (w := n * p) h hx' rfl (fun _ => rfl) (fun _ => rfl)
    hb.ne (by rwa [eu.len_eq])).seq_le (Fp.inBlock_le_sup_above le_rfl) ?_
  rintro v ev ⟨pv, hX⟩
  have hZ' := stored_keep hZ ev (.inr (.inl (by simp)))
  have hJ := stored_join hZ' (Z := X) (by simpa [mul_comm] using hX)
  refine (paired (A := A) (y := 0) (q := r) hJ ?_ ?_ ?_ rfl (fun _ => rfl)
    (fun _ => rfl) ?_ ?_ ?_ ?_).seq_le tail_le ?_
  · simp [ev.length_eq, eu.length_eq, ht]
  · rw [ev.len_eq, eu.len_eq, h₀, zero_add, mul_comm _ n, mul_add n]
    exact Nat.le_add_right _ _
  · rw [ev.len_eq, eu.len_eq, h₁, zero_add, mul_comm _ m, mul_add m]
    exact Nat.le_add_right _ _
  all_goals try solve | intro i; simp [Operand.evalList, Operand.eval, IExp.eval, Env.pushIdx, a]
  rintro w ew ⟨pw, hLast, hY, hT⟩
  rw [mul_join] at hLast
  have hNext := stored_right hLast
  let g := 0 + r * L * n + p * n
  let y := r * L * m
  refine (paired (A := A) (g := g) (y := y) (q := d) hNext ?_ ?_ ?_ rfl
    (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_).seq_le tail_le ?_
  · simp [ew.length_eq, ev.length_eq, eu.length_eq, ht]
  · rw [ew.len_eq, ev.len_eq, eu.len_eq, h₀]
    exact le_of_eq (by dsimp [g, L]; ring)
  · rw [ew.len_eq, ev.len_eq, eu.len_eq, h₁]
    exact le_of_eq (by dsimp [y]; ring)
  all_goals try solve |
    intro i
    simp [Operand.evalList, Operand.eval, IExp.eval, Env.pushIdx, a, g, y, L]
    ring
  rintro f ef ⟨pf, hEnd, hF, hD⟩
  have hY' := keepPrefix hY ef (by omega) (by simp [y, L])
  have hT' := keepPrefix hT ef (by intro _; dsimp [g, L]; exact le_of_eq (by ring)) (by omega)
  have hAll := stored_join hY' (Z := A * stack G (G ^ r * X) d)
    (by rw [zero_add]; exact hF)
  have hAll' := stored_join hT' (Z := Aᴴ * (A * stack G (G ^ r * X) d)) (by
    rw [show 0 + L * n + r * L * n = g + l * n by dsimp [g, L]; ring]
    exact hD)
  rw [← mul_join] at hAll
  rw [← mul_join, ← mul_join, zero_add] at hAll'
  refine ((reconstruct_writes (b := z) h hAll hAll hAll' ?_ ?_ ?_ ?_ ?_).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve |
    simp [Mem.Live, ef.length_eq, ew.length_eq, ev.length_eq, eu.length_eq, ht] <;> omega
  · simp [ef.len_eq, ew.len_eq, ev.len_eq, eu.len_eq, (he z hz').1, hout]
  · rintro _ _ ⟨pt, hB⟩
    rw [packed_eq] at hB
    exact ⟨pt.trans (pf.trans (pw.trans (pv.trans pu))), hB⟩

/-- The single-run program is the sum program with an empty second start.
The output buffer holds $\mathsf{rbki}(\mathbf{A},\mathbf{X},q)$. -/
theorem rbki_writes [IsBatchedOracle I A] (h : ExactLocal I) (q : ℕ)
    (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : m * n ≤ s.store.len z) :
    Writes .total I τ rbki.body (Env.frame [m, n, l, q] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0 (NLAlib.rbki A X q)) s := by
  let Z : Matrix (Fin n) (Fin 0) ℝ := 0
  have hZ : Stored s b o Z := Stored.of_get fun i j => Fin.elim0 j
  have he : NLAlib.rbkiSum A X Z (0 + q) 0 = NLAlib.rbki A X q := by
    rw [zero_add, NLAlib.rbkiSum, NLAlib.rbki, NLAlib.rsvd, NLAlib.rsvd]
    congr 1
    apply rangeProjector_inj.mpr
    apply range_mul_eq_of_range_eq
    have h0 : Set.range (blockKrylovMatrix (Aᴴ * A) Z 0).col = ∅ := by
      ext x
      exact iff_of_false (fun ⟨i, _⟩ => Fin.elim0 i.1) id
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, range_cols, h0, Set.union_empty]
  rw [← he]
  exact (rbkiSum_writes (A := A) h 0 q hx hZ hb hb hz hc).in_frame rfl rfl
    (by simp [Mem.Live, hb, hz])

/-- Apply the local rank cap after the approximation is complete.
The output buffer holds $[\mathsf{rbkiSum}(\mathbf{A},\mathbf{X},\mathbf{Z},r+d,r)]_k$. -/
theorem truncatedRBKISum_writes [IsBatchedOracle I A] (h : ExactLocal I) (r d k : ℕ)
    {c j : ℕ} (hx : Stored s b o X) (hz : Stored s c j Z)
    (hb : b < s.store.length) (hc : c < s.store.length)
    (hz' : z < s.store.length) (hout : m * n ≤ s.store.len z) :
    Writes .total I τ truncatedRBKISum.body
      (Env.frame [m, n, l, p, r, d, k] [(b, o), (c, j), (z, 0)])
      (Store.inBlock z 0 (m * n))
      (fun t => t.pos = s.pos ∧ Stored t z 0 (truncatedSVD (NLAlib.rbkiSum A X Z (r + d) r) k))
      s := by
  allocs_preserving [m * n]
  · rfl
  · intro _ _ _ he ht
    exact ⟨ht.1, (he.readBlock hz' _ _).trans ht.2⟩
  intro t ht hl he
  change t.length = s.store.length + 1 at ht
  have h₀ : t.len s.store.length = m * n := hl 0 (by simp)
  refine (rbkiSum_writes (A := A) (z := s.store.length) h r d
    (hx.extend he hb) (hz.extend he hc) ?_ ?_ ?_ h₀.ge).frame_seq_le rfl rfl ?_
    (Fp.inBlock_le_sup_above le_rfl) ?_
  all_goals try solve | simp [Mem.Live, ht] <;> omega
  rintro v ev ⟨pos, hB⟩
  refine ((truncate_writes (z := z) h k hB ?_ ?_ ?_).in_frame rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, ev.length_eq, ht] <;> omega
  · simp [ev.len_eq, (he z hz').1, hout]
  · exact fun _ _ ht => ⟨ht.1.trans pos, ht.2⟩

/-- Exact block Krylov Nyström from two overlapping views of the power sequence.
The factor product equals $\mathsf{nystromBKI}(\mathbf{H},\mathbf{X},q)$. -/
theorem nystromBKIFactors_writes [IsBatchedOracle I H] (h : ExactLocal I) (hH : H.PosSemidef)
    (q : ℕ) (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : n * (q * l) + (q * l) * n ≤ s.store.len z) :
    Writes .total I τ nystromBKIFactors.body (Env.frame [n, l, q] [(b, o), (z, 0)])
      (Store.inBlock z 0 (n * (q * l) + (q * l) * n))
      (fun t => t.pos = s.pos ∧ Factored t z (q * l) (NLAlib.nystromBKI H X q)) s := by
  let a := s.store.length
  allocs_preserving [(q + 1) * n * l]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, U, R, hU, hR, eq⟩
    exact ⟨pos, U, R, (he.readBlock hz _ _).trans hU, (he.readBlock hz _ _).trans hR, eq⟩
  intro t ht hl he
  change t.length = a + 1 at ht
  have h₀ : t.len a = (q + 1) * n * l := hl 0 (by simp)
  change b < a at hb
  change z < a at hz
  refine (copy_writes (w := 0) (z := a) h (hx.extend he hb) rfl (fun _ => rfl)
    (fun i => by simp [Operand.evalList, Operand.eval, Env.pushIdx, IExp.eval, a])
    hb.ne ?_).seq_le (Fp.inBlock_le_sup_above le_rfl) ?_
  · simp [h₀, add_mul]
  rintro v ev ⟨pv, hX⟩
  refine (writes_loop (m := v) (N := q) rfl (fun _ => Fp.above a) (fun _ _ => le_rfl)
    (fun j w => w.pos = v.pos ∧ ∀ i ≤ j, Stored w a (i * n * l) (H ^ i * X))
    ⟨rfl, by simpa using hX⟩ ?_).seq_le le_sup_right ?_
  · rintro i hi w ew ⟨pw, hG⟩
    refine (forward_writes (A := H) (z := a) (w := (i + 1) * n * l)
      (hG i le_rfl) rfl rfl rfl (by simp [ew.length_eq, ev.length_eq, ht])
      (by simp [ew.length_eq, ev.length_eq, ht]) ?_).mono (fun _ _ g => g.1.ge) ?_
    · simp only [ew.len_eq, ev.len_eq, h₀]
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (index_le (l := l) (a := n) (Nat.succ_lt_succ hi))
    rintro u eu ⟨pu, hY⟩
    refine ⟨pu.trans pw, fun j hj => ?_⟩
    rcases lt_or_eq_of_le hj with hj | rfl
    · refine stored_keep (hG j (by omega)) eu (.inr (.inl ?_))
      simpa [mul_assoc, mul_comm, mul_left_comm] using (index_le (l := l) (a := n) hj)
    · rwa [pow_succ', Matrix.mul_assoc]
  rintro u eu ⟨pu, hG⟩
  have hP : Stored u a 0 (stack H X q) := by
    refine stored_stack (fun i => H ^ i * X) ?_ _ (stack_apply H X)
    intro i hi
    simpa [mul_assoc, mul_comm, mul_left_comm] using hG i hi.le
  have hY : Stored u a (n * l) (H * stack H X q) := by
    refine stored_stack (fun i => H * (H ^ i * X)) ?_ _ ?_
    · intro i hi
      have hstep := hG (i + 1) hi
      rw [pow_succ', Matrix.mul_assoc, show (i + 1) * n * l = n * l + i * l * n by ring] at hstep
      exact hstep
    · intro i j k
      simp only [Matrix.mul_apply, stack_apply]
  refine ((factor_writes (b := z) h hY hP hY ?_ ?_ ?_ ?_ ?_ (by omega)).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve | simp [Mem.Live, eu.length_eq, ev.length_eq, ht] <;> omega
  · simp [eu.len_eq, ev.len_eq, (he z hz).1, hc]
  · rintro _ _ ⟨pt, hB⟩
    have eq : NLAlib.nystrom H (stack H X q) = NLAlib.nystromBKI H X q := by
      apply hH.nystrom_eq_of_range_eq
      rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, stack_range]
    rw [reconstruction_eq_nystrom hH.isHermitian, eq] at hB
    exact ⟨pt.trans (pu.trans pv), hB⟩

/-- Both starts share the first levels. The remaining levels continue the first start.
The factor product equals $\mathsf{rbkiSum}(\mathbf{A},\mathbf{X},\mathbf{Z},r+d,r)$. -/
theorem rbkiSumFactors_writes [IsBatchedOracle I A] (h : ExactLocal I) (r d : ℕ)
    {c j : ℕ} (hx : Stored s b o X) (hz : Stored s c j Z)
    (hb : b < s.store.length) (hc : c < s.store.length)
    (hz' : z < s.store.length)
    (hout : m * (r * (p + l) + d * l) + (r * (p + l) + d * l) * n ≤ s.store.len z) :
    Writes .total I τ rbkiSumFactors.body
      (Env.frame [m, n, l, p, r, d] [(b, o), (c, j), (z, 0)])
      (Store.inBlock z 0 (m * (r * (p + l) + d * l) + (r * (p + l) + d * l) * n))
      (fun t => t.pos = s.pos ∧ Factored t z (r * (p + l) + d * l)
        (NLAlib.rbkiSum A X Z (r + d) r)) s := by
  let a := s.store.length
  let G := Aᴴ * A
  let L := p + l
  allocs_preserving [n * ((r + 1) * L + d * l), m * (r * L + d * l)]
  · rfl
  · intro _ _ _ he ht
    rcases ht with ⟨pos, U, R, hU, hR, eq⟩
    exact ⟨pos, U, R, (he.readBlock hz' _ _).trans hU, (he.readBlock hz' _ _).trans hR, eq⟩
  intro t ht hl he
  change t.length = a + 2 at ht
  have h₀ : t.len a = n * ((r + 1) * L + d * l) := hl 0 (by simp)
  have h₁ : t.len (a + 1) = m * (r * L + d * l) := hl 1 (by simp)
  change b < a at hb
  change c < a at hc
  change z < a at hz'
  have hroom : n * p + n * l ≤ t.len a := by
    rw [h₀, ← mul_add]
    exact Nat.mul_le_mul_left n (by dsimp [L]; rw [add_mul, one_mul]; omega)
  refine (copy_writes (z := a) (w := 0) h (hz.extend he hc) rfl (fun _ => rfl)
    (fun i => by simp [Operand.evalList, Operand.eval, Env.pushIdx, IExp.eval, a])
    hc.ne (by simp only; omega)).seq_le (Fp.inBlock_le_sup_above le_rfl) ?_
  rintro u eu ⟨pu, hZ⟩
  have hx' := (hx.extend he hb).keep eu (by simp [Store.inBlock, hb.ne])
  refine (copy_writes (z := a) (w := n * p) h hx' rfl (fun _ => rfl) (fun _ => rfl)
    hb.ne (by rwa [eu.len_eq])).seq_le (Fp.inBlock_le_sup_above le_rfl) ?_
  rintro v ev ⟨pv, hX⟩
  have hZ' := stored_keep hZ ev (.inr (.inl (by simp)))
  have hJ := stored_join hZ' (Z := X) (by simpa [mul_comm] using hX)
  refine (paired (A := A) (y := 0) (q := r) hJ ?_ ?_ ?_ rfl (fun _ => rfl)
    (fun _ => rfl) ?_ ?_ ?_ ?_).seq_le tail_le ?_
  · simp [ev.length_eq, eu.length_eq, ht]
  · rw [ev.len_eq, eu.len_eq, h₀, zero_add, mul_comm _ n, mul_add n]
    exact Nat.le_add_right _ _
  · rw [ev.len_eq, eu.len_eq, h₁, zero_add, mul_comm _ m, mul_add m]
    exact Nat.le_add_right _ _
  all_goals try solve | intro i; simp [Operand.evalList, Operand.eval, IExp.eval, Env.pushIdx, a]
  rintro w ew ⟨pw, hLast, hY, hT⟩
  rw [mul_join] at hLast
  have hNext := stored_right hLast
  let g := 0 + r * L * n + p * n
  let y := r * L * m
  refine (paired (A := A) (g := g) (y := y) (q := d) hNext ?_ ?_ ?_ rfl
    (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_).seq_le tail_le ?_
  · simp [ew.length_eq, ev.length_eq, eu.length_eq, ht]
  · rw [ew.len_eq, ev.len_eq, eu.len_eq, h₀]
    exact le_of_eq (by dsimp [g, L]; ring)
  · rw [ew.len_eq, ev.len_eq, eu.len_eq, h₁]
    exact le_of_eq (by dsimp [y]; ring)
  all_goals try solve |
    intro i
    simp [Operand.evalList, Operand.eval, IExp.eval, Env.pushIdx, a, g, y, L]
    ring
  rintro f ef ⟨pf, hEnd, hF, hD⟩
  have hY' := keepPrefix hY ef (by omega) (by simp [y, L])
  have hT' := keepPrefix hT ef (by intro _; dsimp [g, L]; exact le_of_eq (by ring)) (by omega)
  have hAll := stored_join hY' (Z := A * stack G (G ^ r * X) d)
    (by rw [zero_add]; exact hF)
  have hAll' := stored_join hT' (Z := Aᴴ * (A * stack G (G ^ r * X) d)) (by
    rw [show 0 + L * n + r * L * n = g + l * n by dsimp [g, L]; ring]
    exact hD)
  rw [← mul_join] at hAll
  rw [← mul_join, ← mul_join, zero_add] at hAll'
  refine ((factor_writes (b := z) h hAll hAll hAll' ?_ ?_ ?_ ?_ ?_ (by omega)).in_frame
    rfl rfl ?_).mono le_sup_left ?_
  all_goals try solve |
    simp [Mem.Live, ef.length_eq, ew.length_eq, ev.length_eq, eu.length_eq, ht] <;> omega
  · simp [ef.len_eq, ew.len_eq, ev.len_eq, eu.len_eq, (he z hz').1, hout]
  · rintro _ _ ⟨pt, hB⟩
    rw [packed_eq] at hB
    exact ⟨pt.trans (pf.trans (pw.trans (pv.trans pu))), hB⟩

/-- The single-run program is the sum program with an empty second start.
The factor product equals $\mathsf{rbki}(\mathbf{A},\mathbf{X},q)$. -/
theorem rbkiFactors_writes [IsBatchedOracle I A] (h : ExactLocal I) (q : ℕ)
    (hx : Stored s b o X) (hb : b < s.store.length)
    (hz : z < s.store.length) (hc : m * (q * l) + (q * l) * n ≤ s.store.len z) :
    Writes .total I τ rbkiFactors.body (Env.frame [m, n, l, q] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * (q * l) + (q * l) * n))
      (fun t => t.pos = s.pos ∧ Factored t z (q * l) (NLAlib.rbki A X q)) s := by
  let Z : Matrix (Fin n) (Fin 0) ℝ := 0
  have hZ : Stored s b o Z := Stored.of_get fun i j => Fin.elim0 j
  have he : NLAlib.rbkiSum A X Z (0 + q) 0 = NLAlib.rbki A X q := by
    rw [zero_add, NLAlib.rbkiSum, NLAlib.rbki, NLAlib.rsvd, NLAlib.rsvd]
    congr 1
    apply rangeProjector_inj.mpr
    apply range_mul_eq_of_range_eq
    have h0 : Set.range (blockKrylovMatrix (Aᴴ * A) Z 0).col = ∅ := by
      ext x
      exact iff_of_false (fun ⟨i, _⟩ => Fin.elim0 i.1) id
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, range_cols, h0, Set.union_empty]
  rw [← he]
  have hw := rbkiSumFactors_writes (A := A) h 0 q hx hZ hb hb hz (by simpa using hc) (τ := τ)
  rw [show 0 * (0 + l) + q * l = q * l by simp] at hw
  exact hw.in_frame rfl rfl (by simp [Mem.Live, hb, hz])


end NLAlib.LowRank.Oracle
