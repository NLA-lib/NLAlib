/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SwapFrame

/-!
# Column strips and chronological pivots of DLASWP

## Main results

* `columns_entry` advances a swap by two physical entry assignments.
* `columns_append` joins consecutive strips with the same action.
* `Call.prefix_succ` identifies the row exchange at each signed-stride round.
-/

@[expose] public section

namespace NLAlib.Fortran.RowSwaps

variable {m n : Nat}

/-- Apply a row permutation only within the half-open range of column indices. -/
def columns (a : Lu.Rect m n) (σ : Equiv.Perm (Fin m)) (b e : Nat) : Lu.Rect m n :=
  fun i j => if b ≤ j.val ∧ j.val < e then a (σ i) j else a i j

@[simp] theorem columns_empty (a : Lu.Rect m n) (σ : Equiv.Perm (Fin m)) (b : Nat) :
    columns a σ b b = a := by
  ext i j
  simp [columns, show ¬(b ≤ j.val ∧ j.val < b) by omega]

@[simp] theorem columns_one (a : Lu.Rect m n) (b e : Nat) : columns a 1 b e = a := by
  ext i j; simp [columns]

@[simp] theorem columns_at_end (a : Lu.Rect m n) (σ : Equiv.Perm (Fin m)) (b : Nat)
    (i : Fin m) (j : Fin n) : columns a σ b j.val i j = a i j := by simp [columns]

/-- The temporary contains the original entry in row `i`. Writing row `p` to row `i`
and then the temporary to row `p` extends the processed strip through column `j`. -/
theorem columns_entry (a : Lu.Rect m n) (i p : Fin m) (j : Fin n) (b : Nat)
    (hb : b ≤ j.val) (hne : i ≠ p) :
    entry (entry (columns a (Equiv.swap i p) b j.val) i j (a p j)) p j (a i j) =
      columns a (Equiv.swap i p) b (j.val+1) := by
  ext u v
  by_cases hv : v = j
  · subst v
    by_cases hu : u = i
    · subst u; simp [entry, columns, hb, hne]
    by_cases hp : u = p
    · subst u; simp [entry, columns, hb]
    simp [entry, columns, hb, hu, hp, Equiv.swap_apply_of_ne_of_ne hu hp]
  · have hval : v.val ≠ j.val := fun h => hv (Fin.ext h)
    have hr : v.val < j.val + 1 ↔ v.val < j.val := by omega
    simp [entry, columns, hv, hr]

/-- Two swaps or permutations on one strip compose in execution order. -/
theorem columns_comp (a : Lu.Rect m n) (prior σ : Equiv.Perm (Fin m)) (b e : Nat) :
    columns (columns a prior b e) σ b e = columns a (σ.trans prior) b e := by
  ext i j
  by_cases h : b ≤ j.val ∧ j.val < e <;> simp [columns, h]

/-- Consecutive strips carry the same permutation independently. -/
theorem columns_append (a : Lu.Rect m n) (σ : Equiv.Perm (Fin m)) (b e f : Nat)
    (hb : b ≤ e) (he : e ≤ f) :
    columns (columns a σ b e) σ e f = columns a σ b f := by
  ext i j
  dsimp only [columns]
  split_ifs <;> first | rfl | omega

/-- The complete column range applies the permutation to every column. -/
theorem columns_full (a : Lu.Rect m n) (σ : Equiv.Perm (Fin m)) :
    columns a σ 0 n = fun i j => a (σ i) j := by ext i j; simp [columns]

private theorem order_append_single {ι : Type*} [DecidableEq ι]
    (ps : List (ι × ι)) (p : ι × ι) :
    order (ps ++ [p]) = (Equiv.swap p.1 p.2).trans (order ps) := by
  simp only [order, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem order_cons {ι : Type*} [DecidableEq ι] (p : ι × ι) (ps : List (ι × ι)) :
    order (p :: ps) = (order ps).trans (Equiv.swap p.1 p.2) := by
  induction ps using List.reverseRecOn with
  | nil => rfl
  | append_singleton l h ih =>
    rw [← List.cons_append, order_append_single, ih, order_append_single]
    rfl

/-- Reversing the pivot log applies the inverse accumulated permutation. -/
theorem order_reverse {ι : Type*} [DecidableEq ι] (ps : List (ι × ι)) :
    order ps.reverse = (order ps).symm := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons, order_append_single, ih, order_cons]
    rfl

/-- Index in the caller pivot log consumed during one chronological row-loop round. -/
def Call.rowIndex (x : Call m n) (t : Fin x.len) : Fin x.len :=
  if x.rev then t.rev else t

/-- Absolute candidate row and absolute pivot at the current iteration. -/
def Call.atPair (x : Call m n) (p : Fin x.len → Fin m) (t : Fin x.len) : Fin m × Fin m :=
  let k := x.rowIndex t
  (⟨x.lo + k.val,by have := x.hrows; have := k.isLt; omega⟩, p k)

/-- Permutation after the first `t` pivot rows of the actual, possibly reversed, source loop. -/
def Call.prefix (x : Call m n) (p : Fin x.len → Fin m) (t : Nat) : Equiv.Perm (Fin m) :=
  order ((x.pairs p).take t)

@[simp] theorem Call.prefix_zero (x : Call m n) (p : Fin x.len → Fin m) : x.prefix p 0 = 1 :=
  rfl

@[simp] theorem Call.prefix_full (x : Call m n) (p : Fin x.len → Fin m) :
    x.prefix p x.len = order (x.pairs p) := by
  simp only [Call.prefix]
  congr 1
  apply List.take_of_length_le
  by_cases h : x.stride = 0
  · simp [Call.pairs, h]
  · cases he : x.rev <;> simp [Call.pairs, h, he]

theorem Call.prefix_succ (x : Call m n) (p : Fin x.len → Fin m) (t : Fin x.len)
    (hs : x.stride ≠ 0) :
    x.prefix p (t.val+1) =
      (Equiv.swap (x.atPair p t).1 (x.atPair p t).2).trans (x.prefix p t.val) := by
  have hlen : (x.pairs p).length = x.len := by
    simp only [Call.pairs, hs, ↓reduceIte]
    cases x.rev <;> simp
  have ht : t.val < (x.pairs p).length := hlen.symm ▸ t.isLt
  have he : (x.pairs p)[t.val] = x.atPair p t := by
    simp only [Call.pairs, hs, ↓reduceIte, Call.atPair, Call.rowIndex]
    by_cases hrev : x.rev = true
    · have hf : (⟨x.len-1-t.val, by have := t.isLt; omega⟩ : Fin x.len) = t.rev := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      simpa [hrev, List.getElem_reverse, Fin.val_rev, Nat.sub_sub, Nat.add_comm] using
        congrArg p hf
    · simp [hrev]
  rw [Call.prefix, List.take_add_one, List.getElem?_eq_getElem ht, he]
  exact order_append_single _ _

end NLAlib.Fortran.RowSwaps
