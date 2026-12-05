/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.BlasSubstitution
public import NLAlibTools.Fortran.SolveRealization

/-!
# Standard rounding bounds for the scalar BLAS triangular solve

The arithmetic domain concerns the products, differences, and non-unit quotients actually
encountered by the scalar substitution. Every right-hand side yields a conventional
substitution trace with the direction selected by its triangular flags.

## Main results

* `triangular_contract` gives the componentwise residual of each of the four triangular solves.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve.Simple

open Ops Computation TriangularSolve

variable {n r : Nat}

/-- Standard-model domain for the single substitution row starting in column state `W`.
No division is executed on a unit diagonal. -/
structure RowRange (M : Machine ℚ) (v : ℚ) (unit : Bool) (A : Nat → Nat → ℚ)
    (W : Nat → ℚ) (i : Nat) : Prop where
  /-- The two separate scalar operations in each active multiply-subtract. -/
  step : ∀ j < i,
    let q := M.mul (A i j) (W j)
    let s := mulSubWord M (A i) W (W i) j
    RoundWithin v (A i j * W j) q ∧ RoundWithin v (s - q) (M.sub s q)
  /-- Relative accuracy of the final optional divide. -/
  quotient : unit = false →
    let s := mulSubWord M (A i) W (W i) i
    RoundWithin v (s / A i i) (M.div s (A i i))

/-- Relative error bounds at the actual scalar operands of each executed row and column. -/
def InRange (M : Machine ℚ) (v : ℚ) (k : TriKind) (T : Rect n n) (B : Rect n r) : Prop :=
  ∀ (j : Fin r) (i : Nat), i < n →
    RowRange M v (unitDiag k) (coeff k T) (states M (unitDiag k) (coeff k T) (column k B j) i) i

/-- Exact rational products, differences and quotients belong to the zero-error domain. -/
theorem inRange_exact (M : Machine ℚ) (k : TriKind) (T : Rect n n) (B : Rect n r)
    (hmul : ∀ a b, M.mul a b = a * b) (hsub : ∀ a b, M.sub a b = a - b)
    (hdiv : ∀ a b, M.div a b = a / b) : InRange M 0 k T B := by
  intro j i hi
  constructor
  · intro l hl
    simp [RoundWithin, hmul, hsub]
  · intro hunit
    simp [RoundWithin, hdiv]

private theorem within_rel {v x y : ℚ} (hv : 0 ≤ v) (h : RoundWithin v x y) :
    RelErr (v : ℝ) (x : ℝ) (y : ℝ) := by
  apply Computation.relErr_of_abs_sub_le (by exact_mod_cast hv)
  unfold RoundWithin at h
  exact_mod_cast h

private theorem states_before (M : Machine ℚ) (unit : Bool) (A : Nat → Nat → ℚ) (b : Nat → ℚ)
    (i : Nat) : ∀ s ≤ i, states M unit A b s i = b i := by
  intro s
  induction s with
  | zero => exact fun _ => rfl
  | succ s ih =>
    intro h
    rw [states, Function.update_of_ne (by omega : i ≠ s)]
    exact ih (by omega)

private theorem states_fixed (M : Machine ℚ) (unit : Bool) (A : Nat → Nat → ℚ) (b : Nat → ℚ)
    {i s : Nat} (hi : i < s) : ∀ l, s ≤ l → states M unit A b l i = states M unit A b s i := by
  intro l
  induction l with
  | zero => omega
  | succ l ih =>
    intro hl
    rcases Nat.eq_or_lt_of_le hl with he | he
    · rw [he]
    · rw [states, Function.update_of_ne (by omega : i ≠ l)]
      exact ih (by omega)

private theorem state_trace (M : Machine ℚ) {v : ℚ} (hv : 0 ≤ v) (unit : Bool)
    (A : Nat → Nat → ℚ) (b : Nat → ℚ)
    (hu : unit = true → ∀ i < n, A i i = 1)
    (hr : ∀ i < n, RowRange M v unit A (states M unit A b i) i) :
    IsSubstTrace (fun _ => RelErr (v : ℝ)) (fun i j => (A i j : ℝ)) (fun i => (b i : ℝ))
      n (fun i => (states M unit A b n i : ℝ)) := by
  intro i hi
  let W := states M unit A b i
  let s := mulSubWord M (A i) W (W i)
  have hb : W i = b i := states_before M unit A b i i (le_refl i)
  have hout : states M unit A b n i = rowValue M unit A W i := by
    rw [states_fixed M unit A b (Nat.lt_succ_self i) n hi, states, Function.update_self]
  refine ⟨fun j => (s j : ℝ), ⟨by exact congrArg ((↑) : ℚ → ℝ) hb, ?_⟩, ?_⟩
  · intro j hj
    have hw : states M unit A b n j = W j := states_fixed M unit A b hj n hi.le
    have hm := (hr i hi).step j hj
    refine ⟨(M.mul (A i j) (W j) : ℝ), ?_, ?_⟩
    · dsimp only
      rw [hw, ← Rat.cast_mul]
      exact within_rel hv hm.1
    · rw [← Rat.cast_sub]
      exact within_rel hv hm.2
  · dsimp only
    rw [hout, ← Rat.cast_div]
    cases unit with
    | false => exact within_rel hv ((hr i hi).quotient rfl)
    | true =>
      rw [hu rfl i hi, div_one]
      exact ⟨0, by simpa using (show (0 : ℝ) ≤ v by exact_mod_cast hv), by simp [s, rowValue]⟩

private def entry (T : Rect n n) (i j : Nat) : ℝ :=
  if hi : i < n then if hj : j < n then (T ⟨i,hi⟩ ⟨j,hj⟩ : ℝ) else 0 else 0

private theorem lower_shape (T : Rect n n) (h : ∀ i j, i < j → T i j = 0) :
    lowerOf (entry T) n = T.map ((↑) : ℚ → ℝ) := by
  ext i j
  simp only [lowerOf, Matrix.of_apply, Matrix.map_apply, entry, Fin.isLt, dif_pos, Fin.eta]
  split
  · rfl
  · rename_i hj
    rw [h i j (lt_of_not_ge hj), Rat.cast_zero]

private theorem upper_shape (T : Rect n n) (h : ∀ i j, j < i → T i j = 0) :
    (lowerOf (fun i j => entry T j i) n).transpose = T.map ((↑) : ℚ → ℝ) := by
  ext i j
  simp only [Matrix.transpose_apply, lowerOf, Matrix.of_apply, Matrix.map_apply, entry,
    Fin.isLt, dif_pos, Fin.eta]
  split
  · rfl
  · rename_i hi
    rw [h i j (lt_of_not_ge hi), Rat.cast_zero]

private theorem trace_congr {v : ℝ} {t t' : Nat → Nat → ℝ} {b b' x x' : Nat → ℝ}
    (h : IsSubstTrace (fun _ => RelErr v) t b n x)
    (ht : ∀ i < n, ∀ j < n, t' i j = t i j)
    (hb : ∀ i < n, b' i = b i) (hx : ∀ i < n, x' i = x i) :
    IsSubstTrace (fun _ => RelErr v) t' b' n x' := by
  intro i hi
  obtain ⟨s, ⟨hs, hstep⟩, hd⟩ := h i hi
  refine ⟨s, ⟨hs.trans (hb i hi).symm, ?_⟩, ?_⟩
  · intro j hj
    have hjn := hj.trans hi
    simpa only [ht i hi j hjn, hx j hjn] using hstep j hj
  · simpa only [ht i hi i hi, hx i hi] using hd

private theorem active_trace (M : Machine ℚ) {v : ℚ} (hv : 0 ≤ v) (k : TriKind)
    (T : Rect n n) (B : Rect n r) (j : Fin r)
    (hu : unitDiag k = true → ∀ i < n, coeff k T i i = 1)
    (hr : InRange M v k T B) :
    IsSubstTrace (fun _ => RelErr (v : ℝ)) (fun i l => entry T (row k n i) (row k n l))
      (fun i => decodeColumn B j (row k n i)) n
      (fun i => decodeColumn (action M k T B) j (row k n i)) := by
  refine trace_congr (state_trace M hv (unitDiag k) (coeff k T) (column k B j) hu (hr j)) ?_ ?_ ?_
  · intro i hi l hl
    simp [entry, coeff, hi, hl, row_lt k hi, row_lt k hl]
  · intro i hi
    simp [decodeColumn, column, hi, row_lt k hi]
  · intro i hi
    simp [decodeColumn, action, row_lt k hi, row_row k hi]

private theorem unit_diagonal (k : TriKind) (P : Rect n n) (hk : unitDiag k = true)
    (i : Nat) (hi : i < n) : coeff k (k.factor P) i i = 1 := by
  cases k <;> simp [unitDiag] at hk <;>
    simp [coeff, hi, TriKind.factor, Matrix.transpose_apply, lower]

private theorem entry_diagonal (k : TriKind) (P : Rect n n)
    (hd : unitDiag k = false → ∀ i, P i i ≠ 0)
    (i : Nat) (hi : i < n) : entry (k.factor P) i i ≠ 0 := by
  cases k with
  | lower | lowerTrans => simp [entry, hi, TriKind.factor, lower]
  | upper | upperTrans =>
    simpa [entry, hi, TriKind.factor, upper] using hd rfl ⟨i, hi⟩

/-- The computed columns give substitution traces in the physical row order. Only a
non-unit mode divides by a stored diagonal entry. -/
theorem substitution_columns_of_nonunit (M : Machine ℚ) {v : ℚ} (hv : 0 ≤ v) (k : TriKind)
    (P : Rect n n) (B : Rect n r) (hd : unitDiag k = false → ∀ i, P i i ≠ 0)
    (hr : InRange M v k (k.factor P) B) :
    SubstitutionColumns v (k.factor P) B (action M k (k.factor P) B) := by
  intro j
  have ht := active_trace M hv k (k.factor P) B j (unit_diagonal k P) hr
  have hdiag := entry_diagonal k P hd
  cases k with
  | lower =>
    refine ⟨_, hdiag, Or.inl ⟨lower_shape _ ?_, ht⟩⟩
    intro i l hil
    simp [TriKind.factor, lower, not_lt_of_gt hil, ne_of_lt hil]
  | upperTrans =>
    refine ⟨_, hdiag, Or.inl ⟨lower_shape _ ?_, ht⟩⟩
    intro i l hil
    simp [TriKind.factor, upper, not_le_of_gt hil]
  | upper =>
    refine ⟨fun i l => entry (TriKind.upper.factor P) l i, hdiag, Or.inr ⟨upper_shape _ ?_, ht⟩⟩
    intro i l hli
    simp [TriKind.factor, upper, not_le_of_gt hli]
  | lowerTrans =>
    refine ⟨fun i l => entry (TriKind.lowerTrans.factor P) l i, hdiag,
      Or.inr ⟨upper_shape _ ?_, ht⟩⟩
    intro i l hli
    simp [TriKind.factor, lower, not_lt_of_gt hli, ne_of_lt hli]

/-- A successful factorization with nonzero stored diagonal supplies a substitution trace
for each right-hand side in every triangular solve mode. -/
theorem substitution_columns (M : Machine ℚ) {v : ℚ} (hv : 0 ≤ v) (k : TriKind)
    (P : Rect n n) (B : Rect n r) (hd : ∀ i, P i i ≠ 0) (hr : InRange M v k (k.factor P) B) :
    SubstitutionColumns v (k.factor P) B (action M k (k.factor P) B) :=
  substitution_columns_of_nonunit M hv k P B (fun _ => hd) hr

/-- The scalar backend satisfies the dimension-dependent triangular residual contract on
every initialized right-hand side where the executed operations meet the standard model. -/
theorem triangular_contract (M : Machine ℚ) (P : Rect n n) {v : ℚ} (hv : 0 ≤ v) (hv₁ : v < 1) :
    TriangularContract (r := r) P (fun _ => substitutionAllowance n v)
      (fun k => action M k (k.factor P)) (fun k b => InRange M v k (k.factor P) b) :=
  fun k b hd hr => (substitution_columns M hv k P b hd hr).triangular_error hv hv₁

end NLAlib.Fortran.Lu.Solve.Simple
