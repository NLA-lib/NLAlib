/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.GaussianResources
public import NLAlib.Ops.Catalog.Random
public import NLAlib.RandomMatrix.Gaussian.Tape

/-!
# Gaussian law of a stored low-rank approximation

First decode the actual tape positions. A standard Gaussian law on the designated
stream gives independent Gaussian entries within each block and independence across
successive blocks. Neither the matrix nor the start position depends on the tape.
The decoded product is an observation of the output, not an extra operation.

## Main results

* `NLAlib.LowRank.Gaussian.hasLaw_block` and `NLAlib.LowRank.Gaussian.indepFun_blocks`
  supply the hypotheses of Gaussian approximation bounds.
* `NLAlib.LowRank.Gaussian.result_of_writes` transfers a pointwise execution statement
  to the product of the factors read from memory.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace NLAlib.LowRank.Gaussian

open Ops Oracle

variable {m n l p k z : ℕ}

private theorem entry (τ : Tape ℝ) (b : ℕ) (i : Fin n) (j : Fin l) :
    block τ b n l i j = τ (b + (j * n + i)) Stream.gauss := by
  unfold block EntryCodec.matrix
  rw [EntryCodec.scalar_entry]
  exact vec_window _ _ _ (by rw [Nat.mul_comm n l]; exact Idx.add_lt_mul j.isLt i.isLt)

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {law : ℕ → Measure ℝ} {ξ : Ω → Tape ℝ}

/-- Every fixed starting position gives a standard Gaussian matrix, even at width zero. -/
theorem hasLaw_block (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (b n l : ℕ) :
    HasLaw (fun ω => block (ξ ω) b n l) (gaussianMatrix (Fin n) (Fin l)) μ := by
  refine hasLaw_gaussianMatrix_of_hasLaw_uncurry ?_
  let f := fun ij : Fin n × Fin l => b + (ij.2 * n + ij.1)
  have hf : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨u, v⟩ e
    have h : j.val * n + i.val = v.val * n + u.val := Nat.add_left_cancel e
    apply Prod.ext
    · exact Fin.ext (by simpa only [Idx.mod_add i.isLt, Idx.mod_add u.isLt]
                          using congrArg (· % n) h)
    · exact Fin.ext (by simpa only [Idx.div_add i.isLt, Idx.div_add u.isLt]
                          using congrArg (· / n) h)
  have he : (fun ω => Function.uncurry (block (ξ ω) b n l)) =
      fun ω ij => ξ ω (f ij) Stream.gauss := by
    funext ω ij
    exact entry _ _ _ _
  rw [he]
  simpa only [hg, gaussianVector] using ht.hasLaw_pi_of_injective Stream.gauss hf

private theorem measurable_block {S : Set ℕ} (b n l : ℕ)
    (hs : ∀ i < n * l, b + i ∈ S) :
    Measurable[Tape.sigma ξ S] fun ω => block (ξ ω) b n l := by
  let := Tape.sigma ξ S
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [entry]
  exact Tape.measurable_entry (hs _ (by rw [Nat.mul_comm n l]; exact Idx.add_lt_mul j.isLt i.isLt))
    Stream.gauss

/-- Successive windows are independent. The second start is the first unused position. -/
theorem indepFun_blocks (ht : IsTapeLaw law μ ξ) (b n l m p : ℕ) :
    IndepFun (fun ω => block (ξ ω) b n l)
      (fun ω => block (ξ ω) (b + n * l) m p) μ := by
  apply ht.indepFun_past_future (p := b + n * l)
  · exact measurable_block _ _ _ fun i hi => Set.mem_Iio.mpr (by omega)
  · exact measurable_block _ _ _ fun i _ => Set.mem_Ici.mpr (by omega)

/-- Observe a stored column-major matrix. The fallback is unreachable on certified reads. -/
def readMatrix (s : Mem ℝ) (z b m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (s.store.get z (b + (j * m + i))).getD 0

private theorem readMatrix_eq {s : Mem ℝ} {b : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (h : Stored s z b X) : readMatrix s z b m n = X := by
  ext i j
  simp [readMatrix, h.get i j]

/-- Mathematical observation of the product of the two output blocks on a tape. -/
noncomputable def result (R : Routine Operation CmpTst) (I : Interp Operation CmpTst ℝ)
    (s : Mem ℝ) (z m n k : ℕ) (d : List ℕ) (τ : Tape ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  let t := (eval I τ R.body (Env.frame d [(z, 0)]) s).getD s
  readMatrix t z 0 m k * readMatrix t z (m * k) k n

variable {R : Routine Operation CmpTst} {I : Interp Operation CmpTst ℝ} {s : Mem ℝ}
  {d : List ℕ} {τ : Tape ℝ} {u : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}

/-- Exact reconstruction for every tape, without a measurability assumption on execution. -/
theorem result_of_writes
    (h : Writes .total I τ R.body (Env.frame d [(z, 0)])
      (Store.inBlock z 0 (m * k + k * n))
      (fun t => t.pos = u ∧ Factored t z k B) s) :
    result R I s z m n k d τ = B := by
  obtain ⟨t, ht, _, _, U, V, hU, hV, he⟩ := h
  simpa only [result, ht, Option.getD_some, readMatrix_eq hU, readMatrix_eq hV] using he

/-- A late cut transfers the full best-approximation relation, allowing singular-value ties. -/
theorem best_result_of_writes {j : ℕ}
    (h : Writes .total I τ R.body (Env.frame d [(z, 0)])
      (Store.inBlock z 0 (m * k + k * n))
      (fun t => t.pos = u ∧ BestFactors t z k j B) s) :
    IsBestRankApprox B j (result R I s z m n k d τ) := by
  obtain ⟨t, ht, _, _, Y, hY, U, V, hU, hV, he⟩ := h
  simpa only [result, ht, Option.getD_some, readMatrix_eq hU, readMatrix_eq hV, he] using hY

end NLAlib.LowRank.Gaussian
