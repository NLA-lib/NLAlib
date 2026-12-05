/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedMatrix
public import Mathlib.Data.Matrix.Mul

/-!
# Backward error of the packed rectangular DGETF2 loop

The partial product of the already stored factors plus the active Schur rectangle represents
the matrix reconstructed after a given number of stages. A later pivot exchange carries
previous local errors with the same rows as the stored multipliers. Summing those transported
column-division and rank-one update bounds gives an entrywise bound for the complete product.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

variable {m n : Nat}

/-- Unit lower trapezoidal factor read from LAPACK's packed array. -/
def packedLower (a : Rect m n) : Matrix (Fin m) (Fin (min m n)) ℚ := fun i t =>
  if t.val < i.val then a i (stageCol t) else if i.val = t.val then 1 else 0

/-- Upper trapezoidal factor read from LAPACK's packed array. -/
def packedUpper (a : Rect m n) : Matrix (Fin (min m n)) (Fin n) ℚ := fun t j =>
  if t.val ≤ j.val then a (stageRow t) j else 0

/-- Value reconstructed from the completed factors and the active Schur rectangle. -/
def prefixValue (a : Rect m n) (k : Nat) (i : Fin m) (j : Fin n) : ℚ :=
  (∑ t ∈ Finset.univ.filter (fun t : Fin (min m n) => t.val < k),
    packedLower a i t * packedUpper a t j) + if k ≤ i.val ∧ k ≤ j.val then a i j else 0

@[simp] theorem prefixValue_zero (a : Rect m n) (i : Fin m) (j : Fin n) :
    prefixValue a 0 i j = a i j := by simp [prefixValue]

/-- The finished prefix represents precisely the matrix product of the returned factors. -/
theorem prefixValue_full (a : Rect m n) (i : Fin m) (j : Fin n) :
    prefixValue a (min m n) i j = (packedLower a * packedUpper a) i j := by
  classical
  have he : ¬(min m n ≤ i.val ∧ min m n ≤ j.val) := by omega
  have hall : Finset.univ.filter (fun t : Fin (min m n) => t.val < min m n) = Finset.univ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, t.isLt]
  simp only [prefixValue, hall, if_neg he, add_zero, Matrix.mul_apply]

private theorem swap_fixed {k : Fin (min m n)} {p x : Fin m} (hp : k.val ≤ p.val)
    (hx : x.val < k.val) : Equiv.swap (stageRow k) p x = x :=
  Equiv.swap_apply_of_ne_of_ne (fun h => by subst x; exact (Nat.lt_irrefl _ hx))
    (fun h => by subst x; omega)

private theorem swap_suffix {k : Fin (min m n)} {p : Fin m} (hp : k.val ≤ p.val) (i : Fin m) :
    k.val ≤ (Equiv.swap (stageRow k) p i).val ↔ k.val ≤ i.val := by
  by_cases hi : i = stageRow k
  · subst i
    simpa [stageRow] using hp
  by_cases hip : i = p
  · subst i
    simp [hp, stageRow]
  simp [Equiv.swap_apply_of_ne_of_ne hi hip]

private theorem prefixValue_swap (a : Rect m n) (k : Fin (min m n)) (p : Fin m)
    (hp : k.val ≤ p.val) (i : Fin m) (j : Fin n) :
    prefixValue (swapRows a k p) k.val i j =
      prefixValue a k.val (Equiv.swap (stageRow k) p i) j := by
  classical
  simp only [prefixValue, swap_suffix hp, swapRows]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := (Finset.mem_filter.mp ht).2
  have hu : packedUpper (swapRows a k p) t j = packedUpper a t j := by
    simp [packedUpper, swapRows, swap_fixed hp (x := stageRow t) ht']
  rw [hu]
  congr 1
  by_cases hi : i.val < k.val
  · simp [packedLower, swapRows, swap_fixed hp hi]
  · have hil := Nat.le_of_not_lt hi
    have hsi := (swap_suffix hp i).mpr hil
    simp [packedLower, swapRows, lt_of_lt_of_le ht' hil, lt_of_lt_of_le ht' hsi]

private theorem prior_entry (op : RoundedOps) (sf : ℚ) (a : Rect m n)
    (k : Fin (min m n)) (i : Fin m) (j : Fin n) (h : i.val ≤ k.val ∨ j.val < k.val) :
    roundedGer op (roundedColumn op sf a k) k i j = a i j := by
  have hger : ¬(k.val < i.val ∧ k.val < j.val) := by omega
  have hcol : ¬(j = stageCol k ∧ k.val < i.val ∧ a (stageRow k) (stageCol k) ≠ 0) := by
    intro ⟨he, hi, _⟩
    subst j
    rcases h with h | h
    · omega
    · exact Nat.lt_irrefl _ h
  simp [roundedGer, roundedColumn, hger, hcol]

/-- Local range requirements on exactly the column quotients/products and trailing updates
executed after exchanging the pivot rows. Zero pivots require no division. -/
structure StageRange (op : RoundedOps) (u sf : ℚ) (a : Rect m n)
    (k : Fin (min m n)) : Prop where
  /-- Standard-model evaluations on the multiplier path selected by SFMIN. -/
  column : ∀ i : Fin m, k.val < i.val → a (stageRow k) (stageCol k) ≠ 0 →
    op.MultiplierRange u sf (a (stageRow k) (stageCol k)) (a i (stageCol k))
  /-- Componentwise DGER contract on the already stored multipliers and pivot row. -/
  trailing : ∀ i : Fin m, ∀ j : Fin n, k.val < i.val → k.val < j.val →
    op.UpdateRange u (a i j) (roundedColumn op sf a k i (stageCol k)) (a (stageRow k) j)

/-- Componentwise cost in the post-swap row order. Only the eliminated column and the
strict trailing block can gain error. The column coefficient follows the actual SFMIN branch. -/
def stageBudget (op : RoundedOps) (u sf : ℚ) (a : Rect m n) (k : Fin (min m n))
    (i : Fin m) (j : Fin n) : ℚ :=
  if k.val < i.val ∧ j = stageCol k then
    (if sf ≤ |a (stageRow k) (stageCol k)| then 2 * u + u ^ 2 else u) * |a i j|
  else if k.val < i.val ∧ k.val < j.val then
    u * |a i j| + (2 * u + u ^ 2) * |roundedColumn op sf a k i (stageCol k) * a (stageRow k) j|
  else 0

private theorem split_prefix (op : RoundedOps) (sf : ℚ) (a : Rect m n) (k : Fin (min m n))
    (i : Fin m) (j : Fin n) :
    let b := roundedGer op (roundedColumn op sf a k) k
    prefixValue b (k.val + 1) i j - prefixValue a k.val i j =
      packedLower b i k * packedUpper b k j +
        (if k.val < i.val ∧ k.val < j.val then b i j else 0) -
        (if k.val ≤ i.val ∧ k.val ≤ j.val then a i j else 0) := by
  classical
  intro b
  have hfilter : Finset.univ.filter (fun t : Fin (min m n) => t.val < k.val + 1) =
      insert k (Finset.univ.filter (fun t : Fin (min m n) => t.val < k.val)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro ht
      by_cases h : t.val < k.val
      · exact Or.inr h
      · exact Or.inl (Fin.ext (by omega))
    · rintro (rfl | h) <;> omega
  have hnot : k ∉ Finset.univ.filter (fun t : Fin (min m n) => t.val < k.val) := by simp
  have hold (t : Fin (min m n)) (ht : t.val < k.val) :
      packedLower b i t * packedUpper b t j = packedLower a i t * packedUpper a t j := by
    have hl := prior_entry op sf a k i (stageCol t) (Or.inr ht)
    have hu := prior_entry op sf a k (stageRow t) j (Or.inl ht.le)
    simp [packedLower, packedUpper, b, hl, hu]
  simp only [prefixValue, hfilter, Finset.sum_insert hnot]
  rw [Finset.sum_congr rfl (fun t ht => hold t (Finset.mem_filter.mp ht).2)]
  simp only [Nat.succ_le_iff] 
  ring

private theorem abs_step_residual_le (op : RoundedOps) {u sf : ℚ} (hu : 0 ≤ u)
    (a : Rect m n) (k : Fin (min m n))
    (hr : StageRange op u sf a k)
    (hz : a (stageRow k) (stageCol k) = 0 → ∀ i : Fin m,
      k.val ≤ i.val → a i (stageCol k) = 0)
    (i : Fin m) (j : Fin n) :
    |prefixValue (roundedGer op (roundedColumn op sf a k) k) (k.val + 1) i j -
      prefixValue a k.val i j| ≤ stageBudget op u sf a k i j := by
  rw [split_prefix]
  have hrv : (stageRow k).val = k.val := rfl
  have hcv : (stageCol k).val = k.val := rfl
  by_cases hi : k.val < i.val
  · have hir := Nat.le_of_lt hi
    by_cases hj : j = stageCol k
    · subst j
      by_cases hp : a (stageRow k) (stageCol k) = 0
      · have hc := hz hp i hir
        simp [packedLower, packedUpper, stageBudget, hcv, hrv, roundedGer,
          roundedColumn, hp, hc, hi, hir]
      · have h := op.abs_multiplier_residual_le hu hp (hr.column i hi hp)
        simpa [packedLower, packedUpper, stageBudget, roundedGer, roundedColumn, hcv,
          hrv, hi, hir, hp, mul_comm] using h
    · have hjv : j.val ≠ k.val := fun h => hj (Fin.ext h)
      by_cases hkj : k.val < j.val
      · have hjr := Nat.le_of_lt hkj
        have h := hr.trailing i j hi hkj
        have hcol : roundedColumn op sf a k i j = a i j := by simp [roundedColumn, hj]
        have hrow : roundedColumn op sf a k (stageRow k) j = a (stageRow k) j := by
          simp [roundedColumn, hj]
        have he : roundedColumn op sf a k i (stageCol k) * a (stageRow k) j +
            op.update (a i j) (roundedColumn op sf a k i (stageCol k)) (a (stageRow k) j) -
              a i j = op.update (a i j) (roundedColumn op sf a k i (stageCol k))
                (a (stageRow k) j) -
                (a i j - roundedColumn op sf a k i (stageCol k) * a (stageRow k) j) := by ring
        simpa only [packedLower, packedUpper, stageBudget, hi, hj, hkj, hir, hjr, false_and,
          and_false, true_and, ↓reduceIte, roundedGer, hrv, hcv, lt_self_iff_false,
          hcol, hrow, he, RoundedOps.UpdateRange] using h
      · have hnj : ¬k.val ≤ j.val := by omega
        simp [packedLower, packedUpper, stageBudget, hi, hj, hkj, hnj]
  · by_cases he : i = stageRow k
    · subst i
      simp [packedLower, packedUpper, stageBudget, roundedGer, roundedColumn, stageRow]
    · have hni : ¬k.val ≤ i.val := by
        have hn : i.val ≠ k.val := fun h => he (Fin.ext h)
        omega
      have hne : i.val ≠ k.val := fun h => he (Fin.ext h)
      simp [packedLower, packedUpper, stageBudget, hi, hni, hne]

/-- Recorded operands obey the source-faithful rounded step at each generated outer loop
iteration. The numerical assumptions are individual local range and BLAS contracts. -/
structure RoundedTrace (op : RoundedOps) (sf : ℚ) (a : Rect m n)
    (piv : Fin (min m n) → Fin m) where
  /-- Snapshots immediately before stage `k`, and the returned packed matrix at completion. -/
  snap : Nat → Rect m n
  /-- The caller's original matrix at entry. -/
  initial : snap 0 = a
  /-- Actual rounded multiplier and trailing updates at each stage. -/
  next : ∀ k : Fin (min m n), snap (k.val + 1) = roundedStep op sf (snap k.val) k (piv k)

/-- Chronological row permutation from the first `t` entries of the pivot log. -/
def pivotOrder (piv : Fin (min m n) → Fin m) : Nat → Equiv.Perm (Fin m)
  | 0 => 1
  | t + 1 => if h : t < min m n then
      (Equiv.swap (stageRow ⟨t, h⟩) (piv ⟨t, h⟩)).trans (pivotOrder piv t)
    else pivotOrder piv t

/-- Sum of the coordinatewise error charges so far, moving earlier charges through every
subsequent row exchange. This can be evaluated from the stored stage matrices and pivot log. -/
def errorSum (op : RoundedOps) (u sf : ℚ) (snap : Nat → Rect m n)
    (piv : Fin (min m n) → Fin m) : Nat → Rect m n
  | 0 => 0
  | t + 1 => fun i j => if h : t < min m n then
      let k : Fin (min m n) := ⟨t, h⟩
      errorSum op u sf snap piv t (Equiv.swap (stageRow k) (piv k) i) j +
        stageBudget op u sf (swapRows (snap t) k (piv k)) k i j
    else errorSum op u sf snap piv t i j

/-- For every rectangular packed trace, the error of the returned factor product against
the chronologically permuted input is bounded entrywise by the sum of the local error
budgets carried through later row exchanges. Includes zero pivots and empty dimensions. -/
theorem RoundedTrace.abs_factor_residual_le {op : RoundedOps} {u sf : ℚ} (hu : 0 ≤ u)
    {a : Rect m n} {piv : Fin (min m n) → Fin m} (tr : RoundedTrace op sf a piv)
    (hp : ∀ k : Fin (min m n), StagePivot (tr.snap k.val) k (piv k))
    (hr : ∀ k : Fin (min m n), StageRange op u sf (swapRows (tr.snap k.val) k (piv k)) k)
    (i : Fin m) (j : Fin n) :
    let d := min m n
    let out := tr.snap d
    |a (pivotOrder piv d i) j - (packedLower out * packedUpper out) i j| ≤
      errorSum op u sf tr.snap piv d i j := by
  suffices h : ∀ s, s ≤ min m n → ∀ r : Fin m,
      |a (pivotOrder piv s r) j - prefixValue (tr.snap s) s r j| ≤
        errorSum op u sf tr.snap piv s r j by
    simpa only [prefixValue_full] using h (min m n) le_rfl i
  intro s
  induction s with
  | zero =>
    intro _ r
    simp [tr.initial, pivotOrder, errorSum]
  | succ s ih =>
    intro hs r
    have hk : s < min m n := by omega
    let k : Fin (min m n) := ⟨s, hk⟩
    let p := piv k
    let sw := swapRows (tr.snap s) k p
    let row := Equiv.swap (stageRow k) p r
    have hzero : sw (stageRow k) (stageCol k) = 0 →
        ∀ v : Fin m, s ≤ v.val → sw v (stageCol k) = 0 := by
      intro hz
      have hz' : tr.snap s p (stageCol k) = 0 := by simpa [sw, swapRows] using hz
      obtain ⟨hp', hc⟩ := (hp k).zero_column hz'
      simpa [sw, p, hp'] using hc
    have hlocal := abs_step_residual_le op hu sw k (hr k) hzero r j
    have he := prefixValue_swap (tr.snap s) k p (hp k).active r j
    have hnext : tr.snap (s + 1) = roundedGer op (roundedColumn op sf sw k) k := tr.next k
    rw [← hnext] at hlocal
    change |prefixValue (tr.snap (s + 1)) (s + 1) r j - prefixValue sw s r j| ≤ _ at hlocal
    rw [show prefixValue sw s r j = prefixValue (tr.snap s) s row j from he] at hlocal
    simp only [pivotOrder, errorSum, dif_pos hk, Equiv.trans_apply]
    change |a (pivotOrder piv s row) j - prefixValue (tr.snap (s + 1)) (s + 1) r j| ≤
      errorSum op u sf tr.snap piv s row j + stageBudget op u sf sw k r j
    calc _ ≤ |a (pivotOrder piv s row) j - prefixValue (tr.snap s) s row j| +
              |prefixValue (tr.snap (s + 1)) (s + 1) r j - prefixValue (tr.snap s) s row j| :=
                (abs_sub_le _ _ _).trans_eq (by
                  rw [abs_sub_comm (prefixValue (tr.snap s) s row j)])
         _ ≤ _ := add_le_add (ih (by omega) row) hlocal

end NLAlib.Fortran.Lu
