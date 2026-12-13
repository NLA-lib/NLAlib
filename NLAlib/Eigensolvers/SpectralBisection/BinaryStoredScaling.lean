/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryComponentExecution
public import NLAlib.Eigensolvers.SpectralBisection.BinaryRescaling
public import NLAlib.Matrix.FinitePrecision.BinaryWordArithmetic

/-!
# Matrix and vector results of stored binary shifts

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.decode_shifted_matrix` identifies a packed
  word-by-word shift with Hermitian-preserving binary normalization.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

/-- The positive packed-component maximum computed by the scan bounds every
stored matrix component and equals the magnitude of one real or imaginary entry. -/
theorem packed_peak {K : Type} [Inhabited K] (F : WordFormat K) {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) (K × K)) {m : ℝ}
    (peak : m = ‖fun q : Fin (2 * (n * n)) =>
      F.decode (vec ((EntryCodec.pair K).packFinMatrix A) q.val)‖) :
    (∀ i j, |(decodeMatrix F.decode A i j).re| ≤ m ∧ |(decodeMatrix F.decode A i j).im| ≤ m) ∧
    ∃ i j, |(decodeMatrix F.decode A i j).re| = m ∨ |(decodeMatrix F.decode A i j).im| = m := by
  let C := EntryCodec.pair K
  let seq (q : Fin (2 * (n * n))) := F.decode (vec (C.packFinMatrix A) q.val)
  have upper (q : Fin (2 * (n * n))) : |seq q| ≤ m := by
    rw [peak]
    exact norm_le_pi_norm seq q
  have bound := (C.forall_vec_packFinMatrix_iff A (fun x => |F.decode x| ≤ m)).1
    (fun q hq => upper ⟨q, by simpa only [Nat.mul_comm 2] using hq⟩)
  refine ⟨fun i j => ⟨bound i j ⟨0, by change 0 < 2; omega⟩,
    bound i j ⟨1, by change 1 < 2; omega⟩⟩, ?_⟩
  have Npos : 0 < 2 * (n * n) := by positivity
  let : Nonempty (Fin (2 * (n * n))) := ⟨⟨0, Npos⟩⟩
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image Finset.univ (fun j => |seq j|) Finset.univ_nonempty
  have equal : |seq q| = m := (upper q).antisymm (by
    rw [peak]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => hq i (Finset.mem_univ i)))
  by_contra! misses
  have neq : ∀ i j (z : Fin C.width), |F.decode (C.words (A i j) z)| ≠ m := by
    intro i j z
    change Fin 2 at z
    fin_cases z
    · exact (misses i j).1
    · exact (misses i j).2
  exact ((C.forall_vec_packFinMatrix_iff A (fun x => |F.decode x| ≠ m)).2 neq q.val
    (by simpa only [Nat.mul_comm 2] using q.isLt)) equal

/-- The decoded output of the component shift on the entire packed matrix equals
sign-preserving normalization at the negative of the stored exponent. The identity
also holds for zero and subnormal components. -/
theorem decode_shifted_matrix {K : Type} [Inhabited K] (F : WordFormat K) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (K × K)) {e : ℤ} {k : K} (hk : F.decode k = -e)
    (out : ∀ q < 2 * (n * n),
      signedScaleWord F (vec ((EntryCodec.pair K).packFinMatrix A) q) k =
        some (vec ((EntryCodec.pair K).packFinMatrix B) q)) :
    decodeMatrix F.decode B = prescaled F (decodeMatrix F.decode A) e := by
  let C := EntryCodec.pair K
  have comp (i j : Fin n) (z : Fin C.width) :
      F.decode (C.words (B i j) z) =
        signedNearest F (F.decode (C.words (A i j) z) / (2 : ℝ) ^ e) := by
    have l := Idx.add_lt_mul (Idx.add_lt_mul j.isLt i.isLt) z.isLt
    have l' : (j * n + i) * C.width + z < 2 * (n * n) := by
      rw [Nat.mul_comm 2]
      exact l
    have h := out _ l'
    rw [C.vec_packFinMatrix A i j z, C.vec_packFinMatrix B i j z] at h
    simpa only [zpow_neg, div_eq_mul_inv] using
      signedScaleWord_decode F (e := -e) (by simpa only [Int.cast_neg] using hk) h
  ext i j : 1
  exact Complex.ext (comp i j ⟨0, by change 0 < 2; omega⟩)
    (comp i j ⟨1, by change 1 < 2; omega⟩)

/-- On every good normalized solve the final checked exponent shift returns all the
physical eigenvalue words and their decoded residual satisfies the relative request. -/
theorem exists_rescaled_words (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits)
    {n : ℕ} {A B Q : Matrix (Fin n) (Fin n) ℂ} (v : Fin n → Computation.BinaryFloat fmt)
    {e : ℤ} {k : Computation.BinaryFloat fmt} (hk : k.val = e) {η κ ε δ : ℝ}
    (h : IsApproxDiagonalization B Q (fun i => (v i).val) η κ)
    (radius : specNorm B ≤ 1) (residual : η ≤ 1) (kpos : 0 ≤ κ) (distortion : κ ≤ 1 / 4)
    (input : specNorm (B - FrobeniusScaling.normalized ((2 : ℝ) ^ e) A) ≤ ε)
    (scale : (2 : ℝ) ^ e ≤ 6 * √(n : ℝ) * specNorm A)
    (range : 4 * (2 : ℝ) ^ e ≤ fmt.maxFinite)
    (budget : let u := (2 : ℝ)⁻¹ ^ fmt.mantissaBits
      let floor := (2 : ℝ) ^ fmt.minExponent / 2
      (6 * √(n : ℝ) * specNorm A) * (ε + η + 8 * u) + 2 * floor ≤ δ * specNorm A) :
    ∃ w : Fin n → Computation.BinaryFloat fmt,
      (∀ i, signedScaleWord (BinaryFinite.wordFormat fmt he) (v i) k = some (w i)) ∧
      IsApproxDiagonalization A Q (fun i => (w i).val) (δ * specNorm A) κ := by
  let F := BinaryFinite.wordFormat fmt he
  have ha : 0 < (2 : ℝ) ^ e := zpow_pos two_pos _
  have existsWord (i : Fin n) : ∃ w, signedScaleWord F (v i) k = some w := by
    apply signedScaleWord_exists F (e := e) hk
    apply BinaryFinite.inRange_of_abs_le he
    change |(v i).val * (2 : ℝ) ^ e| ≤ _
    rw [abs_mul, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_right
      (binary_inner_value_bound h radius residual distortion i) ha.le).trans range
  choose w hw using existsWord
  refine ⟨w, hw, ?_⟩
  have eq : (fun i => (w i).val) = fun i => signedNearest F ((2 : ℝ) ^ e * (v i).val) := by
    funext i
    change F.decode (w i) = signedNearest F ((2 : ℝ) ^ e * F.decode (v i))
    rw [mul_comm]
    exact signedScaleWord_decode F hk (hw i)
  rw [eq]
  exact binaryRescale_relative fmt he ha h radius residual kpos distortion input scale range budget

end NLAlib.SpectralBisection.BinaryPrograms
