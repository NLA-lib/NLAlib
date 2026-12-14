/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.BlockKrylovSumRoutine
public import NLAlib.LowRank.Gaussian.BlockKrylovSum
public import NLAlib.LowerBounds.LowRank.TwoSided

/-!
# Adaptive queries for the sum of two block Krylov spaces

Each pair of consecutive slots applies the matrix and then its adjoint. A column
is revisited one block later. The second run starts with a fresh matrix and never
reads the first run. Local reconstruction uses the two blocks of answers, so no
oracle calls are required for compression or rank truncation.

## Main results

* `NLAlib.QueryAlgorithm.run_rbkiSumQueries` gives the exact projection onto the sum.
* `NLAlib.QueryAlgorithm.usesSide_rbkiSumQueries` gives the forward and adjoint schedule.
* `NLAlib.QueryAlgorithm.eval_rbkiSumRoutine_transcript` connects the buffers to the answers.
* `integral_frobNorm_sub_truncatedSVD_run_rbkiSumQueries_sq_le_of_hasLaw_gaussianMatrix`
  transfers the Gaussian relative-error bound to the query algorithm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace NLAlib.QueryAlgorithm

open LowRank

variable {m n l p i : ℕ}

/-- A history of paired matvec responses. -/
abbrev KrylovAnswers (m n i : ℕ) := Fin i → (Fin m → ℝ) × (Fin n → ℝ)

namespace KrylovSum

/-- Read a prior answer, with zero outside the available prefix. -/
def replyAt (τ : KrylovAnswers m n i) (j : ℕ) :=
  if h : j < i then τ ⟨j, h⟩ else 0

/-- Read the start or the previous adjoint answer for the same column. -/
def nextColumn (X : Matrix (Fin n) (Fin l) ℝ) (a j : ℕ) (τ : KrylovAnswers m n i) :=
  if h : j < l then X.col ⟨j, h⟩ else (replyAt τ (2 * (a + (j - l)) + 1)).2

/-- One slot in the two-run schedule. -/
def probe (X : Matrix (Fin n) (Fin l) ℝ) (Z : Matrix (Fin n) (Fin p) ℝ)
    (q i : ℕ) (τ : KrylovAnswers m n i) : (Fin n → ℝ) × (Fin m → ℝ) :=
  if i % 2 = 0 then
    (if i / 2 < q * l then nextColumn X 0 (i / 2) τ
      else nextColumn Z (q * l) (i / 2 - q * l) τ, 0)
  else (0, (replyAt τ (i - 1)).1)

/-- Recover a block matrix from consecutive columns. -/
def block {d : ℕ} (l q a : ℕ) (V : ℕ → Fin d → ℝ) :
    Matrix (Fin d) (Fin q × Fin l) ℝ :=
  Matrix.of fun u j => V (a + (j.1.val * l + j.2.val)) u

/-- Concatenate both runs in Krylov order. -/
def blocks {d : ℕ} (l p q r : ℕ) (V : ℕ → Fin d → ℝ) :=
  Matrix.fromCols (block l q 0 V) (block p r (q * l) V)

/-- Gram formula for projection using only the answers. -/
noncomputable def reconstruct (l p q r : ℕ) (τ : KrylovAnswers m n i) :=
  let Y := blocks l p q r (fun j => (replyAt τ (2 * j)).1)
  let W := blocks l p q r (fun j => (replyAt τ (2 * j + 1)).2)
  Y * pinv (Yᴴ * Y) * Wᴴ

end KrylovSum

open KrylovSum

variable (X : Matrix (Fin n) (Fin l) ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) (q r : ℕ)

/-- The two runs of [BakshiClarksonWoodruff2022, Algorithm 3.2] with the sum-space
output of `rbkiSum`. Both starting matrices are fixed before the first query. -/
noncomputable def rbkiSumQueries (m : ℕ) :
    QueryAlgorithm ((Fin n → ℝ) × (Fin m → ℝ)) ((Fin m → ℝ) × (Fin n → ℝ))
      (2 * (q * l + r * p)) (Matrix (Fin m) (Fin n) ℝ) :=
  ⟨probe X Z q, reconstruct l p q r⟩

/-- Each slot uses a single product, forward at even indices and adjoint at odd ones. -/
theorem usesSide_rbkiSumQueries (d : ℕ) :
    (rbkiSumQueries X Z q r d).UsesSide (fun j => j % 2 == 0) := by
  intro j _ τ
  by_cases h : j % 2 = 0 <;> simp [rbkiSumQueries, probe, h]

/-- At most one forward query per Krylov column for every transcript. -/
theorem rightCount_rbkiSumQueries_le (τ : KrylovAnswers m n (2 * (q * l + r * p))) :
    (rbkiSumQueries X Z q r m).rightCount τ ≤ q * l + r * p := by
  let even : Fin (q * l + r * p) → Fin (2 * (q * l + r * p)) :=
    fun j => ⟨2 * j.val, by omega⟩
  have hi : Function.Injective even := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp [even] at this; omega)
  refine le_trans (Set.ncard_le_ncard (t := Set.range even) ?_)
    (by rw [Set.ncard_range_of_injective hi]; simp)
  intro j hj
  by_cases h : j.val % 2 = 0
  · exact ⟨⟨j.val / 2, by omega⟩, Fin.ext (by dsimp [even]; omega)⟩
  exact False.elim (hj (by simp [queries, rbkiSumQueries, probe, h]))

/-- At most one adjoint query per Krylov column for every transcript. -/
theorem leftCount_rbkiSumQueries_le (τ : KrylovAnswers m n (2 * (q * l + r * p))) :
    (rbkiSumQueries X Z q r m).leftCount τ ≤ q * l + r * p := by
  let odd : Fin (q * l + r * p) → Fin (2 * (q * l + r * p)) :=
    fun j => ⟨2 * j.val + 1, by omega⟩
  have hi : Function.Injective odd := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp [odd] at this; omega)
  refine le_trans (Set.ncard_le_ncard (t := Set.range odd) ?_)
    (by rw [Set.ncard_range_of_injective hi]; simp)
  intro j hj
  by_cases h : j.val % 2 = 0
  · exact False.elim (hj (by simp [queries, rbkiSumQueries, probe, h]))
  exact ⟨⟨j.val / 2, by omega⟩, Fin.ext (by dsimp [odd]; omega)⟩

variable (A : Matrix (Fin m) (Fin n) ℝ)

private theorem read_history (j : ℕ) (hj : j < i) :
    replyAt ((rbkiSumQueries X Z q r m).history (twoSidedMulVec A) i) j =
      twoSidedMulVec A (probe X Z q j
        ((rbkiSumQueries X Z q r m).history (twoSidedMulVec A) j)) := by
  rw [replyAt, dif_pos hj, history_apply]
  rfl

private theorem answers {b a : ℕ} (U : Matrix (Fin n) (Fin b) ℝ) (t : ℕ)
    (he : ∀ j < t * b, ∀ τ : KrylovAnswers m n (2 * (a + j)),
      probe X Z q (2 * (a + j)) τ = (nextColumn U a j τ, 0)) (j : ℕ) (hj : j < t * b)
    (hi : 2 * (a + j) + 1 < i) :
    let τ := (rbkiSumQueries X Z q r m).history (twoSidedMulVec A) i
    (replyAt τ (2 * (a + j))).1 = A *ᵥ krylovColumn A U j ∧
      (replyAt τ (2 * (a + j) + 1)).2 = krylovColumn A U (j + b) := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at hj
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    have hn : nextColumn U a j
        ((rbkiSumQueries X Z q r m).history (twoSidedMulVec A) (2 * (a + j))) =
        krylovColumn A U j := by
      unfold nextColumn
      split_ifs with h
      · exact (krylovColumn_lt _ _ h).symm
      · have ht := (ih (j - b) (by omega) (by omega)
          (show 2 * (a + (j - b)) + 1 < 2 * (a + j) by omega)).2
        rwa [Nat.sub_add_cancel (by omega : b ≤ j)] at ht
    dsimp only
    rw [read_history _ _ _ _ _ _ (by omega), he j hj, hn, read_history _ _ _ _ _ _ hi]
    refine ⟨rfl, ?_⟩
    have ho : (2 * (a + j) + 1) % 2 ≠ 0 := by omega
    simp only [twoSidedMulVec, probe, if_neg ho, Nat.add_sub_cancel]
    rw [read_history _ _ _ _ _ _ (by omega), he j hj, hn, krylovColumn_add]
    rfl

private theorem column_eq {b t : ℕ} (U : Matrix (Fin n) (Fin b) ℝ)
    (j : Fin t) (c : Fin b) :
    krylovColumn A U (j.val * b + c.val) =
      (blockKrylovMatrix (Aᴴ * A) U t).col (j, c) := by
  have hb : 0 < b := c.pos
  rw [krylovColumn, dif_pos hb]
  simp only [Nat.add_comm (j.val * b), Nat.add_mul_div_right _ _ hb,
    Nat.add_mul_mod_self_right, Nat.div_eq_of_lt c.isLt, Nat.mod_eq_of_lt c.isLt, zero_add]
  rfl

private theorem block_answers {b a : ℕ} (U : Matrix (Fin n) (Fin b) ℝ) (t : ℕ)
    (ha : a + t * b ≤ q * l + r * p)
    (he : ∀ j < t * b, ∀ τ : KrylovAnswers m n (2 * (a + j)),
      probe X Z q (2 * (a + j)) τ = (nextColumn U a j τ, 0)) :
    let τ := (rbkiSumQueries X Z q r m).transcript (twoSidedMulVec A)
    let Y := A * blockKrylovMatrix (Aᴴ * A) U t
    block b t a (fun j => (replyAt τ (2 * j)).1) = Y ∧
      block b t a (fun j => (replyAt τ (2 * j + 1)).2) = Aᴴ * Y := by
  have h (j : Fin t) (c : Fin b) := by
    have hl := Nat.mul_le_mul_right b j.isLt
    rw [Nat.succ_mul] at hl
    have ht := answers X Z q r A U t he (j.val * b + c.val) (by omega)
      (show 2 * (a + (j.val * b + c.val)) + 1 < 2 * (q * l + r * p) by omega)
    dsimp only at ht
    rw [krylovColumn_add, column_eq] at ht
    exact ht
  constructor
  · ext u ⟨j, c⟩
    exact congrFun (h j c).1 u
  · ext u ⟨j, c⟩
    exact congrFun (h j c).2 u

/-- Both blocks of the transcript agree with the forward sketch and its adjoint
image, including when either run is empty or the sketches lose rank. -/
theorem blocks_rbkiSumQueries :
    let τ := (rbkiSumQueries X Z q r m).transcript (twoSidedMulVec A)
    let Y := A * Matrix.fromCols (blockKrylovMatrix (Aᴴ * A) X q)
      (blockKrylovMatrix (Aᴴ * A) Z r)
    blocks l p q r (fun j => (replyAt τ (2 * j)).1) = Y ∧
      blocks l p q r (fun j => (replyAt τ (2 * j + 1)).2) = Aᴴ * Y := by
  have hx := block_answers X Z q r A X q (a := 0) (by omega) (by
    intro j hj τ
    simp [probe, hj])
  have hz := block_answers X Z q r A Z r (a := q * l) le_rfl (by
    intro j _ τ
    simp [probe])
  dsimp only at hx hz ⊢
  simp only [blocks, hx.1, hx.2, hz.1, hz.2, Matrix.mul_fromCols, and_self]

/-- The matvec algorithm reconstructs the exact sum-space approximation. -/
theorem run_rbkiSumQueries :
    (rbkiSumQueries X Z q r m).run (twoSidedMulVec A) = rbkiSum A X Z q r := by
  obtain ⟨hy, hw⟩ := blocks_rbkiSumQueries X Z q r A
  unfold run
  change reconstruct l p q r _ = _
  unfold reconstruct
  dsimp only
  rw [hy, hw, Matrix.conjTranspose_mul Aᴴ, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc _ _ A, mul_pinv_conjTranspose_mul_self_mul_conjTranspose]
  rfl

variable {S : Type*} [MeasurableSpace S]

private theorem measurable_replyAt {τ : S → KrylovAnswers m n i} (h : Measurable τ) (j : ℕ) :
    Measurable fun s => replyAt (τ s) j := by
  unfold replyAt
  split_ifs
  · exact (measurable_pi_apply _).comp h
  · exact measurable_const

private theorem measurable_nextColumn {U : S → Matrix (Fin n) (Fin l) ℝ}
    {τ : S → KrylovAnswers m n i} (hu : Measurable U) (h : Measurable τ) (a j : ℕ) :
    Measurable fun s => nextColumn (U s) a j (τ s) := by
  unfold nextColumn
  split_ifs with hj
  · exact measurable_pi_iff.mpr fun r =>
      (measurable_pi_apply (⟨j, hj⟩ : Fin l)).comp ((measurable_pi_apply r).comp hu)
  · exact (measurable_replyAt h _).snd

private theorem measurable_blocks {d : ℕ} {V : S → ℕ → Fin d → ℝ}
    (h : ∀ j, Measurable fun s => V s j) (l p : ℕ) :
    Measurable fun s => blocks l p q r (V s) := by
  refine measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun j => ?_
  cases j with
  | inl j => exact (measurable_pi_apply u).comp (h (0 + (j.1.val * l + j.2.val)))
  | inr j => exact (measurable_pi_apply u).comp (h (q * l + (j.1.val * p + j.2.val)))

/-- Measurable starts yield a jointly measurable adaptive algorithm. -/
theorem isMeasurableFamily_rbkiSumQueries {U : S → Matrix (Fin n) (Fin l) ℝ}
    {V : S → Matrix (Fin n) (Fin p) ℝ} (hu : Measurable U) (hv : Measurable V) (d : ℕ) :
    IsMeasurableFamily fun s => rbkiSumQueries (U s) (V s) q r d := by
  constructor
  · intro j _
    simp only [rbkiSumQueries, probe]
    split_ifs
    · exact (measurable_nextColumn (hu.comp measurable_fst) measurable_snd _ _).prodMk
        measurable_const
    · exact (measurable_nextColumn (hv.comp measurable_fst) measurable_snd _ _).prodMk
        measurable_const
    · exact measurable_const.prodMk (measurable_replyAt measurable_snd _).fst
  · let T := KrylovAnswers d n (2 * (q * l + r * p))
    have hy := measurable_blocks q r (V := fun z : S × T => fun j => (replyAt z.2 (2 * j)).1)
      (fun _ => (measurable_replyAt measurable_snd _).fst) l p
    have hw := measurable_blocks q r (V := fun z : S × T => fun j => (replyAt z.2 (2 * j + 1)).2)
      (fun _ => (measurable_replyAt measurable_snd _).snd) l p
    exact (hy.matrix_mul (measurable_pinv.comp
      ((continuous_id.matrix_conjTranspose.measurable.comp hy).matrix_mul hy))).matrix_mul
        (continuous_id.matrix_conjTranspose.measurable.comp hw)

/-- The paired responses of one run, read from the forward buffer and the updated
starting buffer. The initial block is skipped when reading adjoint answers. -/
def StoresAnswers (s : Ops.Mem ℝ) (x y a l q : ℕ) (τ : KrylovAnswers m n i) : Prop :=
  ∀ j < q * l,
    (∀ u : Fin m, s.store.get y (j * m + u.val) = some ((replyAt τ (2 * (a + j))).1 u)) ∧
    (∀ v : Fin n, s.store.get x ((j + l) * n + v.val) =
      some ((replyAt τ (2 * (a + j) + 1)).2 v))

private theorem stores_answers {b a x y : ℕ} (U : Matrix (Fin n) (Fin b) ℝ) (t : ℕ)
    (ha : a + t * b ≤ q * l + r * p)
    (he : ∀ j < t * b, ∀ τ : KrylovAnswers m n (2 * (a + j)),
      probe X Z q (2 * (a + j)) τ = (nextColumn U a j τ, 0))
    {s : Ops.Mem ℝ} (hs : StoresKrylov s x y A U t) :
    StoresAnswers s x y a b t ((rbkiSumQueries X Z q r m).transcript (twoSidedMulVec A)) := by
  intro j hj
  have ht := answers X Z q r A U t he j hj
    (show 2 * (a + j) + 1 < 2 * (q * l + r * p) by omega)
  unfold transcript
  rw [ht.1, ht.2]
  exact ⟨hs.2 j hj, hs.1 (j + b) (by omega)⟩

open Ops in
/-- The actual oracle routine writes all active answers of the adaptive transcript. -/
theorem eval_rbkiSumRoutine_transcript {I : Interp OperatorPairOp Empty ℝ} (τ : Tape ℝ)
    (h : IsExactMatvecPair id A I) {s : Mem ℝ}
    (hs : 4 ≤ s.store.length) (hx : HasColumns s 0 X l) (hz : HasColumns s 1 Z p)
    (h₀ : (q * l + l) * n ≤ s.store.len 0) (h₁ : (r * p + p) * n ≤ s.store.len 1)
    (h₂ : q * l * m ≤ s.store.len 2) (h₃ : r * p * m ≤ s.store.len 3) :
    let T := (rbkiSumQueries X Z q r m).transcript (twoSidedMulVec A)
    ∃ t, eval I τ rbkiSumRoutine.body
      (Env.frame [m, n, l, p, q, r] (rbkiSumRoutine.env (slots 4))) s = some t ∧
      StoresAnswers t 0 2 0 l q T ∧ StoresAnswers t 1 3 (q * l) p r T := by
  obtain ⟨t, ht, hX, hZ⟩ := eval_rbkiSumRoutine τ h hs hx hz h₀ h₁ h₂ h₃
  exact ⟨t, ht, stores_answers X Z q r A X q (by omega)
    (fun j hj _ => by simp [probe, hj]) hX,
    stores_answers X Z q r A Z r le_rfl (fun _ _ _ => by simp [probe]) hZ⟩

/-- The Gaussian two-run guarantee transferred to the matvec algorithm.
The starts need only have the stated marginal laws. The rank truncation is local. -/
theorem integral_frobNorm_sub_truncatedSVD_run_rbkiSumQueries_sq_le_of_hasLaw_gaussianMatrix
    {μ : Measure S} {k j : ℕ} {U : S → Matrix (Fin n) (Fin (2 * k + 1)) ℝ}
    {V : S → Matrix (Fin n) (Fin (2 * (k + j) + 1)) ℝ}
    (hu : HasLaw U (gaussianMatrix (Fin n) (Fin (2 * k + 1))) μ)
    (hv : HasLaw V (gaussianMatrix (Fin n) (Fin (2 * (k + j) + 1))) μ)
    (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hj : 6 * k / ε ^ (3 : ℝ)⁻¹ ≤ (j : ℝ) + 1)
    (hq : 1 + Real.log (12 * k / ε) / (2 * Real.sqrt 2 * ε ^ (3 : ℝ)⁻¹) ≤ q)
    (hr : 1 + Real.log (12 / ε) / 3 ≤ r) :
    ∫ s, frobNorm (A - truncatedSVD
      ((rbkiSumQueries (U s) (V s) q r m).run (twoSidedMulVec A)) k) ^ 2 ∂μ ≤
      (1 + ε) * frobNorm (A - truncatedSVD A k) ^ 2 := by
  simp only [run_rbkiSumQueries]
  exact integral_frobNorm_sub_truncatedSVD_rbkiSum_sq_le_one_add_mul_of_hasLaw_gaussianMatrix
    A hu hv hk hε hε1 hj hq hr

end NLAlib.QueryAlgorithm
