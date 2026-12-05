/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Blas.MatrixUpdate
public import NLAlib.Ops.Blas.ScalarProductsRounded

/-!
# Componentwise rounding error of the scalar Schur update

Each entry of the packed update receives a streamed multiply-add accumulation, followed by
one subtraction from the original destination word. A range hypothesis records the separate
roundings of the actual operations in a given update. The global standard model also implies
these local hypotheses.

## Main results

* `updateSpec_roundoff` gives an entrywise residual for the returned matrix words.
* `updateSpec_eq_of_range_zero` recovers the exact matrix identity at zero rounding error.
-/

@[expose] public section

namespace NLAlib.Ops.ScalarMatrix

open scoped Matrix

variable {K : Type} [Inhabited K]

/-- Relative error requirements on the operands of one actual dot loop and final subtraction.
Only scalar operations that enter this returned word occur in the hypothesis. -/
structure EntryRange (M : Machine K) (dec : K → ℝ) (u : ℝ)
    (xs ys : ℕ → K) (r : K) (inner : ℕ) : Prop where
  /-- The accumulator is initialized to zero. -/
  zero : dec (M.lit 0) = 0
  /-- Separate product and sum roundings in the executed accumulation. -/
  step : ∀ l < inner,
    let q := M.mul (xs l) (ys l)
    let s := ScalarProducts.sumWord M xs ys l
    Computation.AbsRelErr u 0 (dec (xs l) * dec (ys l)) (dec q) ∧
      Computation.AbsRelErr u 0 (dec s + dec q) (dec (M.add s q))
  /-- The subtraction from the original destination has the same relative allowance. -/
  sub : let z := ScalarProducts.sumWord M xs ys inner
    Computation.AbsRelErr u 0 (dec r - dec z) (dec (M.sub r z))

/-- Local finite-range model at every visited row and column; the packed lists contain the
logical words that were read from their respective possibly padded views. -/
def UpdateRange (M : Machine K) (dec : K → ℝ) (u : ℝ) (rows inner cols : ℕ)
    (as bs rs : List K) : Prop :=
  ∀ (i : Fin rows) (j : Fin cols),
    EntryRange M dec u (vec (rowWords rows inner as i)) (vec ((bs.drop (j * inner)).take inner))
      (vec rs (j * rows + i)) inner

/-- A machine satisfying its global standard error model meets the local range requirement of
every input view of the Schur update. -/
theorem UpdateRange.of_stdModel {M : Machine K} {dec : K → ℝ} {u : ℝ}
    (hM : StdModel u dec M) (rows inner cols : ℕ) (as bs rs : List K) :
    UpdateRange M dec u rows inner cols as bs rs := by
  intro i j
  constructor
  · exact hM.zero
  · intro l hl
    constructor
    · simpa only [Computation.AbsRelErr, add_zero, abs_sub_comm] using hM.mul _ _
    · simpa only [Computation.AbsRelErr, add_zero, abs_sub_comm] using hM.add _ _
  · simpa only [Computation.AbsRelErr, add_zero, abs_sub_comm] using hM.sub _ _

/-- Exact multiplication, addition, subtraction and literal zero suffice for this kernel.
The machine's unrelated scalar operations, including square root, are unrestricted. -/
theorem UpdateRange.of_exact {M : Machine K} {dec : K → ℝ}
    (hz : dec (M.lit 0) = 0) (hm : ∀ a b, dec (M.mul a b) = dec a * dec b)
    (ha : ∀ a b, dec (M.add a b) = dec a + dec b)
    (hs : ∀ a b, dec (M.sub a b) = dec a - dec b)
    (rows inner cols : ℕ) (as bs rs : List K) : UpdateRange M dec 0 rows inner cols as bs rs := by
  intro i j
  constructor
  · exact hz
  · intro l hl
    simp [Computation.AbsRelErr, hm, ha]
  · simp [Computation.AbsRelErr, hs]

/-- Entrywise forward error with one term for the destination and one for the product.
The empty inner dimension leaves only the rounded subtraction of zero. -/
def UpdateError (dec : K → ℝ) (u : ℝ) (rows inner cols : ℕ) (as bs rs ts : List K) : Prop :=
  let A := decodeMatrix dec rows inner as
  let B := decodeMatrix dec inner cols bs
  let R := decodeMatrix dec rows cols rs
  let T := decodeMatrix dec rows cols ts
  ∀ i j, |T i j - (R - A * B) i j| ≤
    u * |R i j| + ((1 + u) ^ (2 * inner + 1) - 1) * (A.map abs * B.map abs) i j

private theorem subtract_sum_error {u : ℝ} (hu : 0 ≤ u) {p : ℕ} {c s d t H : ℝ}
    (hs : |s| ≤ H) (hD : |s - d| ≤ ((1 + u) ^ (2 * p) - 1) * H)
    (ht : Computation.AbsRelErr u 0 (c - d) t) :
    |t - (c - s)| ≤ u * |c| + ((1 + u) ^ (2 * p + 1) - 1) * H := by
  let e := ((1 + u) ^ (2 * p) - 1) * H
  have hdabs : |d| ≤ H + e := by
    calc |d| = |s - (s - d)| := by congr 1; ring
         _ ≤ |s| + |s - d| := abs_sub _ _
         _ ≤ H + e := add_le_add hs hD
  calc |t - (c - s)| = |(t - (c-d)) + (s-d)| := by congr 1; ring
       _ ≤ |t - (c-d)| + |s-d| := abs_add_le _ _
       _ ≤ u * |c-d| + e :=
         add_le_add (by simpa only [add_zero, abs_sub_comm] using ht.abs_sub_le) hD
       _ ≤ u * (|c| + (H + e)) + e :=
         add_le_add (mul_le_mul_of_nonneg_left ((abs_sub c d).trans
           (add_le_add le_rfl hdabs)) hu) le_rfl
       _ = u * |c| + ((1 + u) ^ (2 * p + 1) - 1) * H := by rw [pow_succ]; dsimp [e]; ring

omit [Inhabited K] in
private theorem entry_error {M : Machine K} {u : ℝ} {dec : K → ℝ} (hu : 0 ≤ u)
    {xs ys : ℕ → K} {r : K} {p : ℕ} (h : EntryRange M dec u xs ys r p) :
    |dec (M.sub r (ScalarProducts.sumWord M xs ys p)) -
      (dec r - ∑ q ∈ Finset.range p, dec (xs q) * dec (ys q))| ≤
      u * |dec r| + ((1 + u) ^ (2 * p + 1) - 1) *
        ∑ q ∈ Finset.range p, |dec (xs q) * dec (ys q)| := by
  have ht : Ops.IsDotTrace (Computation.AbsRelErr u 0) (fun q => dec (xs q))
      (fun q => dec (ys q)) p (fun q => dec (ScalarProducts.sumWord M xs ys q)) :=
    ⟨h.zero, fun q hq => ⟨_, (h.step q hq).1, (h.step q hq).2⟩⟩
  apply subtract_sum_error (p := p) hu (Finset.abs_sum_le_sum_abs _ _) _ h.sub
  simpa only [mul_zero, add_zero] using ht.abs_sum_mul_sub_le_of_absRelErr hu le_rfl

private theorem sum_view {dec : K → ℝ} {rows inner cols : ℕ} (as bs : List K)
    (i : Fin rows) (j : Fin cols) (f : ℝ → ℝ) :
    (∑ q ∈ Finset.range inner, f (dec (vec (rowWords rows inner as i) q) *
      dec (vec ((bs.drop (j * inner)).take inner) q))) =
      ∑ q : Fin inner,
        f (decodeMatrix dec rows inner as i q * decodeMatrix dec inner cols bs q j) := by
  let g := fun q => f (dec (vec as (q * rows + i)) * dec (vec bs (j * inner + q)))
  calc
    _ = ∑ q ∈ Finset.range inner, g q := by
      apply Finset.sum_congr rfl
      intro q hq
      have hqi : q < inner := Finset.mem_range.mp hq
      simp [g, rowWords, vec, hqi, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hqi, List.getElem?_drop, Nat.mul_comm]
    _ = ∑ q : Fin inner, g q := (Fin.sum_univ_eq_sum_range g inner).symm
    _ = _ := by simp only [g, decodeMatrix_apply]

/-- The scalar Schur update's actual returned words approximate $R-AB$ entrywise.
The dot term is weighted by $((1+u)^{2p+1}-1)|A||B|$ for inner dimension $p$.
Only the encountered scalar operations must meet their relative bounds. Empty shapes are
included. [Higham2002, §2.2 and §3.1]. -/
theorem updateSpec_roundoff {M : Machine K} {dec : K → ℝ} {u : ℝ} (hu : 0 ≤ u)
    {rows inner cols lda ldb ldr : ℕ} {as bs rs ts : List K} {τ : Tape K}
    (hr : UpdateRange M dec u rows inner cols as bs rs)
    (hpost : (updateSpec M).post [rows, inner, cols, lda, ldb, ldr] τ [as, bs, rs] [ts]) :
    UpdateError dec u rows inner cols as bs rs ts := by
  intro i j
  have hh := entry_error hu (hr i j)
  have h₁ := sum_view (dec := dec) (inner := inner) as bs i j id
  have h₂ := sum_view (dec := dec) (inner := inner) as bs i j abs
  simp only [id_eq] at h₁
  rw [h₁, h₂] at hh
  have hout : ts = (List.range (cols * rows)).map fun l => M.sub (vec rs l)
      (vec ((EntryCodec.scalar K).packFinMatrix (wordMatrix M rows inner cols as bs)) l) := hpost
  have hp : vec ((EntryCodec.scalar K).packFinMatrix (wordMatrix M rows inner cols as bs))
      (j.val * rows + i.val) = wordMatrix M rows inner cols as bs i j := by
    simpa [EntryCodec.scalar] using (EntryCodec.scalar K).vec_packFinMatrix
      (wordMatrix M rows inner cols as bs) i j ⟨0, Nat.zero_lt_succ 0⟩
  simpa only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, decodeMatrix_apply,
    hout, vec_map_range _ (Idx.add_lt_mul j.isLt i.isLt), hp, wordMatrix, columnEntry,
    abs_mul] using hh

/-- A zero allowance on just the encountered operations gives the exact update. -/
theorem updateSpec_eq_of_range_zero {M : Machine K} {dec : K → ℝ}
    {rows inner cols lda ldb ldr : ℕ} {as bs rs ts : List K} {τ : Tape K}
    (hr : UpdateRange M dec 0 rows inner cols as bs rs)
    (hpost : (updateSpec M).post [rows, inner, cols, lda, ldb, ldr] τ [as, bs, rs] [ts]) :
    decodeMatrix dec rows cols ts = decodeMatrix dec rows cols rs -
      decodeMatrix dec rows inner as * decodeMatrix dec inner cols bs := by
  ext i j
  have hh := updateSpec_roundoff le_rfl hr hpost i j
  simpa only [zero_mul, add_zero, one_pow, sub_self, abs_nonpos_iff, sub_eq_zero] using hh

end NLAlib.Ops.ScalarMatrix
