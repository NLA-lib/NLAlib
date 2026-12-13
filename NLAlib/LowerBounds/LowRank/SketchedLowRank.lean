/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowerBounds.QueryModel.Basic
public import NLAlib.LowRank.Structural.SketchedLowRankRoutine
public import NLAlib.Probability.Measurability.Matrix

/-!
# Two-sided queries for generalized Nyström and randomized SVD

Fix the test matrices before calling the oracle. Generalized Nyström fixes both blocks of
probes in advance. Randomized SVD reuses the first answers as the adjoint probes. Its Gram
formula concerns exact arithmetic, including rank-deficient sketches.

The Ops routines implement the oracle phase on separate column-major buffers. Their
outputs are sufficient for the query algorithm's local reconstruction. Drawing the test
matrices and evaluating the pseudoinverse are outside these routines.

## Main results

* `NLAlib.LowRank.eval_generalizedNystromRoutine` and `NLAlib.LowRank.eval_rsvdRoutine`
  identify both output buffers with blocks of the exact oracle transcript.

* `NLAlib.QueryAlgorithm.run_generalizedNystromQueries` and
  `NLAlib.QueryAlgorithm.run_rsvdQueries` identify the outputs.
* `NLAlib.QueryAlgorithm.isNonAdaptive_generalizedNystromQueries` and
  `NLAlib.QueryAlgorithm.isPassStructured_sketchedLowRank` give the pass guarantees.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib.QueryAlgorithm

variable {m n : Type*} {l p : ℕ}

namespace SketchedLowRank

/-- Forward answers in the first block of a history. -/
def rightBlock {i : ℕ} (h : l ≤ i) (τ : Fin i → (m → ℝ) × (n → ℝ)) :
    Matrix m (Fin l) ℝ :=
  Matrix.of fun r j => (τ (Fin.castLE h j)).1 r

/-- Adjoint answers in the second block of a transcript. -/
def leftBlock (τ : Fin (l + p) → (m → ℝ) × (n → ℝ)) : Matrix n (Fin p) ℝ :=
  Matrix.of fun r j => (τ (Fin.natAdd l j)).2 r

variable (Ω : Matrix n (Fin l) ℝ) (B : Matrix m (Fin l) ℝ → Matrix m (Fin p) ℝ)

/-- Place a column in the active component and zero in the other. -/
def probe (i : ℕ) (τ : Fin i → (m → ℝ) × (n → ℝ)) : (n → ℝ) × (m → ℝ) :=
  if hi : i < l then (fun r => Ω r ⟨i, hi⟩, 0)
  else if hj : i - l < p then
    (0, fun r => B (rightBlock (Nat.le_of_not_gt hi) τ) r ⟨i - l, hj⟩)
  else 0

variable [Fintype m]

/-- Compute the approximation from the responses alone. -/
noncomputable def reconstruct (τ : Fin (l + p) → (m → ℝ) × (n → ℝ)) :=
  let Y := rightBlock (Nat.le_add_right l p) τ
  Y * pinv ((B Y)ᴴ * Y) * (leftBlock τ)ᴴ

end SketchedLowRank

open SketchedLowRank

variable (Ω : Matrix n (Fin l) ℝ) (B : Matrix m (Fin l) ℝ → Matrix m (Fin p) ℝ)
  [Fintype m]

/-- Query the right probes and then the adjoint probes chosen by `B` from the first answers. -/
noncomputable def sketchedLowRank :
    QueryAlgorithm ((n → ℝ) × (m → ℝ)) ((m → ℝ) × (n → ℝ)) (l + p) (Matrix m n ℝ) :=
  ⟨probe Ω B, reconstruct B⟩

/-- Generalized Nyström with fixed right and left test matrices. -/
noncomputable def generalizedNystromQueries (Ψ : Matrix m (Fin p) ℝ) :=
  sketchedLowRank Ω (fun _ => Ψ)

/-- Randomized SVD with the first answer block as the left test matrix. -/
noncomputable def rsvdQueries (m : Type*) [Fintype m] :=
  sketchedLowRank Ω (id : Matrix m (Fin l) ℝ → Matrix m (Fin l) ℝ)

/-- Both sets of probes are independent of every oracle response. -/
theorem isNonAdaptive_generalizedNystromQueries (Ψ : Matrix m (Fin p) ℝ) :
    (generalizedNystromQueries Ω Ψ).IsNonAdaptive := by
  intro i _ τ σ
  by_cases hi : i < l <;> simp [generalizedNystromQueries, sketchedLowRank, probe, hi]

/-- All left probes depend only on the first block, giving at most two passes. -/
theorem isPassStructured_sketchedLowRank :
    (sketchedLowRank Ω B).IsPassStructured (fun i => if i < l then 0 else 1) := by
  constructor
  · intro i j hij
    dsimp only
    split_ifs <;> omega
  intro i _ τ σ h
  by_cases hi : i < l
  · simp [sketchedLowRank, probe, hi]
  have he : rightBlock (Nat.le_of_not_gt hi) τ = rightBlock (Nat.le_of_not_gt hi) σ := by
    apply Matrix.ext
    intro r j
    unfold rightBlock
    rw [Matrix.of_apply, Matrix.of_apply, h _ (by simp [hi, j.isLt])]
  simp [sketchedLowRank, probe, hi, he]

/-- At most one forward product per right probe, for every transcript. -/
theorem rightCount_sketchedLowRank_le (τ : Fin (l + p) → (m → ℝ) × (n → ℝ)) :
    (sketchedLowRank Ω B).rightCount τ ≤ l := by
  refine le_trans (Set.ncard_le_ncard (t := Set.range (Fin.castAdd p : Fin l → _)) ?_)
    (by rw [Set.ncard_range_of_injective (Fin.castAdd_injective ..)]; simp)
  intro j hj
  by_cases h : j.val < l
  · exact ⟨⟨j, h⟩, rfl⟩
  apply False.elim
  apply hj
  simp [queries, sketchedLowRank, probe, h, show j.val - l < p by omega]

/-- At most one adjoint product per left probe, for every transcript. -/
theorem leftCount_sketchedLowRank_le (τ : Fin (l + p) → (m → ℝ) × (n → ℝ)) :
    (sketchedLowRank Ω B).leftCount τ ≤ p := by
  refine le_trans (Set.ncard_le_ncard (t := Set.range (Fin.natAdd l : Fin p → _)) ?_)
    (by rw [Set.ncard_range_of_injective (Fin.natAdd_injective ..)]; simp)
  intro j hj
  by_cases h : j.val < l
  · exact False.elim (hj (by simp [queries, sketchedLowRank, probe, h]))
  exact ⟨⟨j - l, by omega⟩, Fin.ext (Nat.add_sub_of_le (by omega))⟩

/-- With a nonempty response vector and at least one probe, the first adjoint query
distinguishes two histories. This concerns the schedule, even for unrealizable histories. -/
theorem not_isNonAdaptive_rsvdQueries (m : Type*) [Fintype m] [Nonempty m] (hl : 0 < l) :
    ¬ (rsvdQueries Ω m).IsNonAdaptive := by
  intro h
  let r := Classical.choice (inferInstance : Nonempty m)
  have he := h l (by omega) (fun _ => (0, 0)) (fun _ => (fun _ => 1, 0))
  have hv := congrArg (fun v => v.2 r) he
  simp [rsvdQueries, sketchedLowRank, probe, hl, rightBlock] at hv

section Execution

variable [Fintype n] (A : Matrix m n ℝ)

private theorem rightBlock_history {i : ℕ} (h : l ≤ i) :
    rightBlock h ((sketchedLowRank Ω B).history (twoSidedMulVec A) i) = A * Ω := by
  apply Matrix.ext
  intro r j
  unfold rightBlock
  rw [Matrix.of_apply, history_apply]
  simp only [queryAt, sketchedLowRank, probe, Fin.val_castLE, j.isLt, dite_true]
  rfl

private theorem leftBlock_transcript :
    leftBlock ((sketchedLowRank Ω B).transcript (twoSidedMulVec A)) = Aᴴ * B (A * Ω) := by
  apply Matrix.ext
  intro r j
  unfold leftBlock transcript
  rw [Matrix.of_apply, history_apply]
  unfold queryAt
  simp only [show (sketchedLowRank Ω B).query = probe Ω B from rfl, probe, Fin.val_natAdd,
    Nat.not_lt.mpr (Nat.le_add_right l j.val), dite_false, Nat.add_sub_cancel_left,
    j.isLt, dite_true, rightBlock_history]
  rfl

/-- The two blocks reconstruct generalized Nyström with the chosen left probes. -/
theorem run_sketchedLowRank :
    (sketchedLowRank Ω B).run (twoSidedMulVec A) =
      generalizedNystrom A Ω (B (A * Ω)) := by
  have hr := rightBlock_history Ω B A (Nat.le_add_right l p)
  have hl := leftBlock_transcript Ω B A
  unfold transcript at hl
  simp only [run, transcript, show (sketchedLowRank Ω B).output = reconstruct B from rfl,
    reconstruct, hr, hl, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    generalizedNystrom_def, Matrix.mul_assoc]

/-- The non-adaptive algorithm returns generalized Nyström for every matrix. -/
theorem run_generalizedNystromQueries (Ψ : Matrix m (Fin p) ℝ) :
    (generalizedNystromQueries Ω Ψ).run (twoSidedMulVec A) = generalizedNystrom A Ω Ψ :=
  run_sketchedLowRank Ω (fun _ => Ψ) A

/-- Reusing the first responses returns the range projection, even at rank loss. -/
theorem run_rsvdQueries :
    (rsvdQueries Ω m).run (twoSidedMulVec A) = rsvd A Ω := by
  rw [rsvdQueries, run_sketchedLowRank, generalizedNystrom_def, id_eq,
    Matrix.mul_assoc (A * Ω)ᴴ, mul_pinv_conjTranspose_mul_self_mul_conjTranspose, rsvd]

end Execution

section Measurability

variable [Finite n]

variable {S : Type*} [MeasurableSpace S] {X : S → Matrix n (Fin l) ℝ}
  {P : S → Matrix m (Fin l) ℝ → Matrix m (Fin p) ℝ}

/-- Joint measurability in the seed and history follows from measurability of the two
probe selection maps. The seed may contain both test matrices. -/
theorem isMeasurableFamily_sketchedLowRank (hX : Measurable X)
    (hP : Measurable fun z : S × Matrix m (Fin l) ℝ => P z.1 z.2) :
    IsMeasurableFamily (fun s => sketchedLowRank (X s) (P s)) := by
  let := Fintype.ofFinite n
  have hR : ∀ {i : ℕ} (h : l ≤ i),
      Measurable fun z : S × (Fin i → (m → ℝ) × (n → ℝ)) => rightBlock h z.2 := by
    intro i h
    refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun j => ?_
    exact (measurable_pi_apply r).comp (((measurable_pi_apply (Fin.castLE h j)).comp
      measurable_snd).fst)
  constructor
  · intro i hi
    simp only [sketchedLowRank, probe]
    split_ifs with h hj
    · refine Measurable.prodMk (measurable_pi_iff.mpr fun r => ?_) measurable_const
      exact (measurable_pi_apply ⟨i, h⟩).comp
        ((measurable_pi_apply r).comp (hX.comp measurable_fst))
    · refine Measurable.prodMk measurable_const (measurable_pi_iff.mpr fun r => ?_)
      exact (measurable_pi_apply ⟨i - l, hj⟩).comp ((measurable_pi_apply r).comp
        (hP.comp (measurable_fst.prodMk (hR (Nat.le_of_not_gt h)))))
    · exact measurable_const
  · have hY := hR (Nat.le_add_right l p)
    have hZ : Measurable fun z : S × (Fin (l + p) → (m → ℝ) × (n → ℝ)) =>
        leftBlock z.2 := by
      refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun j => ?_
      exact (measurable_pi_apply r).comp (((measurable_pi_apply (Fin.natAdd l j)).comp
        measurable_snd).snd)
    have hB := hP.comp (measurable_fst.prodMk hY)
    exact (hY.matrix_mul (measurable_pinv.comp
      ((continuous_id.matrix_conjTranspose.measurable.comp hB).matrix_mul hY))).matrix_mul
        (continuous_id.matrix_conjTranspose.measurable.comp hZ)

/-- Any jointly sampled measurable pair of fixed test matrices gives a measurable family. -/
theorem isMeasurableFamily_generalizedNystromQueries {Y : S → Matrix m (Fin p) ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    IsMeasurableFamily (fun s => generalizedNystromQueries (X s) (Y s)) :=
  isMeasurableFamily_sketchedLowRank (P := fun s _ => Y s) hX (hY.comp measurable_fst)

/-- A measurable right test matrix gives a measurable randomized SVD family. -/
theorem isMeasurableFamily_rsvdQueries (m : Type*) [Fintype m] (hX : Measurable X) :
    IsMeasurableFamily (fun s => rsvdQueries (X s) m) :=
  isMeasurableFamily_sketchedLowRank (P := fun _ => id) hX measurable_snd

end Measurability

end NLAlib.QueryAlgorithm

namespace NLAlib.LowRank

open Ops QueryAlgorithm QueryAlgorithm.SketchedLowRank

variable {m n l p : ℕ} {I : Interp OperatorPairOp Empty ℝ}
  {A : Matrix (Fin m) (Fin n) ℝ} (τ : Tape ℝ)
variable {s : Mem ℝ} {Ω : Matrix (Fin n) (Fin l) ℝ} {Ψ : Matrix (Fin m) (Fin p) ℝ}

/-- For independent input buffers, both output buffers contain the corresponding blocks
of the generalized Nyström transcript. All buffers start at offset zero. -/
theorem eval_generalizedNystromRoutine (h : IsExactMatvecPair id A I)
    (hs : 4 ≤ s.store.length) (hx : HasColumns s 0 Ω l) (hp : HasColumns s 1 Ψ p)
    (hy : l * m ≤ s.store.len 2) (hz : p * n ≤ s.store.len 3) :
    let T := (generalizedNystromQueries Ω Ψ).transcript (twoSidedMulVec A)
    ∃ t, eval I τ generalizedNystromRoutine.body ⟨[m, n, l, p, 0, 0, 0, 0], [0, 1, 2, 3]⟩ s =
        some t ∧ HasColumns t 2 (rightBlock (Nat.le_add_right l p) T) l ∧
      HasColumns t 3 (leftBlock T) p := by
  simp only [generalizedNystromQueries, leftBlock_transcript]
  unfold transcript
  rw [rightBlock_history]
  exact eval_generalizedNystromRoutine_blocks τ h hs hx hp hy hz

/-- With separate buffers at offset zero, the adjoint loop reads the forward answers and
the two outputs contain the randomized SVD transcript blocks. -/
theorem eval_rsvdRoutine (h : IsExactMatvecPair id A I)
    (hs : 3 ≤ s.store.length) (hx : HasColumns s 0 Ω l)
    (hy : l * m ≤ s.store.len 1) (hz : l * n ≤ s.store.len 2) :
    let T := (rsvdQueries Ω (Fin m)).transcript (twoSidedMulVec A)
    ∃ t, eval I τ rsvdRoutine.body ⟨[m, n, l, 0, 0, 0], [0, 1, 2]⟩ s =
        some t ∧ HasColumns t 1 (rightBlock (Nat.le_add_right l l) T) l ∧
      HasColumns t 2 (leftBlock T) l := by
  simp only [rsvdQueries, leftBlock_transcript]
  unfold transcript
  rw [rightBlock_history]
  exact eval_rsvdRoutine_blocks τ h hs hx hy hz

end NLAlib.LowRank
