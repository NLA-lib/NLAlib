/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.Triangular
public import Mathlib.Data.Complex.Basic

/-!
# Traversal of a rectangular matrix by adjacent Givens eliminations

Columns are visited from left to right and entries below the diagonal from bottom to top.
The induction principle tracks the zero entries in the earlier columns at each pivot.

## Main results

* `NLAlib.GivensQR.traverse_invariant`
  propagates the pivot-clearing invariant through the sweep.
-/
@[expose] public section
namespace NLAlib.GivensQR

/-- Stored full basis and rectangular triangular factor. -/
structure Factors (m n : ℕ) where
  /-- The full square basis. -/
  q : Matrix (Fin m) (Fin m) ℂ
  /-- The current transformed input. -/
  r : Matrix (Fin m) (Fin n) ℂ

/-- A column and two adjacent row indices select one elimination. -/
abbrev Transition (m n : ℕ) := Fin n → Fin m → Fin m → Factors m n → Factors m n

variable {m n : ℕ}

/-- A single round at the natural loop indices. Invalid indices leave the state unchanged. -/
def round (step : Transition m n) (j t : ℕ) (s : Factors m n) : Factors m n :=
  if hj : j < n then
    if ht : t < m - (j + 1) then
      step ⟨j,hj⟩ ⟨m - (t + 2),by omega⟩ ⟨m - (t + 1),by omega⟩ s
    else s
  else s

/-- The first `t` eliminations of one column. -/
def rowPrefix (step : Transition m n) (j : ℕ) (s : Factors m n) : ℕ → Factors m n
  | 0 => s
  | t + 1 => round step j t (rowPrefix step j s t)

/-- The state after processing the first `j` complete columns. -/
def columnPrefix (step : Transition m n) (s : Factors m n) : ℕ → Factors m n
  | 0 => s
  | j + 1 => rowPrefix step j (columnPrefix step s j) (m - (j + 1))

/-- All entries below the diagonal in earlier columns and the already visited bottom
entries in the current column are zero. -/
def Cleared (j t : ℕ) (s : Factors m n) : Prop :=
  ∀ (r : Fin m) (d : Fin n), (d.val < j ∧ d.val < r.val) ∨
    (d.val = j ∧ j < r.val ∧ m ≤ r.val + t) → s.r r d = 0

/-- The exact shape properties of one word-level elimination. -/
structure ClearsPivot (step : Transition m n) : Prop where
  /-- The pivot is explicitly overwritten by zero. -/
  zero (d i k S) : (step d i k S).r k d = 0
  /-- Columns to the left of the pivot are untouched. -/
  earlier (d i k S r c) : c < d → (step d i k S).r r c = S.r r c
  /-- A row outside the selected pair is untouched. -/
  other (d i k S r c) : r ≠ i → r ≠ k → (step d i k S).r r c = S.r r c

private theorem cleared_next {step : Transition m n} (law : ClearsPivot step)
    {j t : ℕ} (hj : j < n) (ht : t < m - (j + 1)) {s : Factors m n} (prior : Cleared j t s) :
    Cleared j (t + 1) (round step j t s) := by
  intro r d hit
  simp only [round,dif_pos hj,dif_pos ht]
  rcases hit with ⟨hd,hr⟩ | ⟨hd,hr,hb⟩
  · rw [law.earlier _ _ _ _ _ _ hd]
    exact prior _ _ (Or.inl ⟨hd,hr⟩)
  · have hd' : d = ⟨j,hj⟩ := Fin.ext hd
    subst d
    by_cases pivot : r.val = m - (t + 1)
    · have hr' : r = ⟨m - (t + 1),by omega⟩ := Fin.ext pivot
      rw [hr']
      exact law.zero ..
    · rw [law.other]
      · exact prior _ _ (Or.inr ⟨rfl,hr,by omega⟩)
      · intro he
        have h := congrArg Fin.val he
        dsimp at h
        omega
      · intro he
        exact pivot (congrArg Fin.val he)

private theorem cleared_column {j : ℕ} {s : Factors m n} (h : Cleared j (m - (j + 1)) s) :
    Cleared (j + 1) 0 s := by
  intro r d hit
  rcases hit with ⟨hd,hr⟩ | ⟨_,_,hb⟩
  · by_cases hj : d.val < j
    · exact h _ _ (Or.inl ⟨hj,hr⟩)
    · exact h _ _ (Or.inr ⟨by omega,by omega,by omega⟩)
  · omega

/-- Induction over the complete sweep. The count is the number of performed rotations.
At a transition the selected rows have zero entries in every earlier column. -/
theorem traverse_invariant (step : Transition m n) (law : ClearsPivot step)
    (s₀ : Factors m n) (P : ℕ → Factors m n → Prop) (start : P 0 s₀)
    (preserve : ∀ (a : ℕ) (d : Fin n) (i k : Fin m) (s : Factors m n),
      k.val = i.val + 1 → (∀ c < d, s.r i c = 0 ∧ s.r k c = 0) →
      P a s → P (a + 1) (step d i k s)) :
    ∃ a : ℕ, a ≤ n * m ∧ P a (columnPrefix step s₀ n) ∧
      IsUpperTrapezoidal (columnPrefix step s₀ n).r := by
  have columns (j : ℕ) (hj : j ≤ n) : ∃ a : ℕ, a ≤ j * m ∧
      P a (columnPrefix step s₀ j) ∧ Cleared j 0 (columnPrefix step s₀ j) := by
    induction j with
    | zero =>
      exact ⟨0,by simp,start,by intro r d h; rcases h with ⟨_,_⟩ | ⟨_,_,_⟩ <;> omega⟩
    | succ j ih =>
      obtain ⟨a,cap,pa,shape⟩ := ih (by omega)
      let S := columnPrefix step s₀ j
      have rows (t : ℕ) (ht : t ≤ m - (j + 1)) : P (a + t) (rowPrefix step j S t) ∧
          Cleared j t (rowPrefix step j S t) := by
        induction t with
        | zero => exact ⟨pa,shape⟩
        | succ t ih =>
          obtain ⟨p,sh⟩ := ih (by omega)
          have d : j < n := by omega
          have inside : t < m - (j + 1) := by omega
          refine ⟨?_,cleared_next law d inside sh⟩
          simp only [rowPrefix,round,dif_pos d,dif_pos inside]
          apply preserve (a + t) _ _ _ _
          · dsimp; omega
          · intro c hc
            have cl : c.val < j := hc
            exact ⟨sh _ _ (Or.inl ⟨cl,by change c.val < m - (t + 2); omega⟩),
              sh _ _ (Or.inl ⟨cl,by change c.val < m - (t + 1); omega⟩)⟩
          · exact p
      obtain ⟨p,sh⟩ := rows (m - (j + 1)) le_rfl
      exact ⟨_,by rw [Nat.succ_mul]; omega,p,cleared_column sh⟩
  obtain ⟨a,cap,p,sh⟩ := columns n le_rfl
  exact ⟨a,cap,p,fun r c h => sh r c (Or.inl ⟨c.isLt,h⟩)⟩

end NLAlib.GivensQR
