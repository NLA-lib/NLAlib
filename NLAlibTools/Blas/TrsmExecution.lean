/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Blas.TrsmView

/-!
# Execution of scalar triangular substitution on the caller's views

The kernel reads the stored factor triangle and solves one RHS column at a time in the
supplied scalar machine. A complete memory equality describes the resulting writes.

## Main results

* `solveColumns_run` binds the raw loop to scalar substitution at arbitrary accepted views.
-/

@[expose] public section

namespace NLAlib.Blas.Trsm

open Ops Fortran Fortran.Lu Fortran.Lu.Solve TriangularSolve
open Fortran.Lu.Solve.Simple (unitDiag row row_lt row_row coeff column rowValue states action)

variable {K : Type} {r : Nat} {w : Codec K ℚ} {k : Mode} {v : View} {μ : Mem K}
  {P : Rect v.order v.order} {B : Rect v.order r}

private theorem mode_unit (k : Mode) : k.unit = unitDiag k.kind := by cases k <;> rfl

private theorem mode_row (k : Mode) (n i : Nat) : k.row n i = row k.kind n i := by cases k <;> rfl

private def inColumn {n : Nat} (k : TriKind) (B : Rect n r) (c : Fin r) (W : Nat → ℚ) :
    Rect n r := fun i j => if j = c then W (row k n i.val) else B i j

private theorem coefficient_read (hw : w.ReadsEncoded) (h : Inputs w k v μ P B)
    (X : Rect v.order r) (hr : r ≠ 0) {i j : Nat} (hi : i < v.order)
    (hj : j < i ∨ (j = i ∧ unitDiag k.kind = false)) :
    w.read (v.writeRhs w μ X) (coefficientAddress v k i j) =
      some (coeff k.kind (k.kind.factor P) i j) := by
  apply hw
  have hjn : j < v.order := by rcases hj with h|⟨h,-⟩ <;> omega
  let a : Fin v.order := ⟨i, hi⟩
  let b : Fin v.order := ⟨j, hjn⟩
  cases k with
  | lower =>
    have hl : b < a := by simpa [b, a, unitDiag, Mode.kind] using hj
    simpa [coefficientAddress,Mode.row,Mode.kind,cell,row,coeff,
      TriKind.factor,lower,hi,hjn,hl,b,a] using
      (h.read_factor X a b hr hl)
  | upperTrans =>
    have hl : b ≤ a := by change j ≤ i; rcases hj with h|⟨h,-⟩ <;> omega
    simpa [coefficientAddress,Mode.row,Mode.kind,cell,row,coeff,
      TriKind.factor,upper,hi,hjn,hl,b,a] using
      (h.read_factor X b a hr hl)
  | upper =>
    let a' : Fin v.order := ⟨v.order-1-i, by omega⟩
    let b' : Fin v.order := ⟨v.order-1-j, by omega⟩
    have hl : a' ≤ b' := by change v.order-1-i ≤ v.order-1-j; rcases hj with h|⟨h,-⟩ <;> omega
    simpa [coefficientAddress,Mode.row,Mode.kind,cell,row,coeff,
      TriKind.factor,upper,hi,hjn,hl,a',b'] using
      (h.read_factor X a' b' hr hl)
  | lowerTrans =>
    let a' : Fin v.order := ⟨v.order-1-i, by omega⟩
    let b' : Fin v.order := ⟨v.order-1-j, by omega⟩
    have hj' : j < i := by simpa [unitDiag, Mode.kind] using hj
    have hl : a' < b' := by change v.order-1-i < v.order-1-j; omega
    simpa [coefficientAddress,Mode.row,Mode.kind,cell,row,coeff,
      TriKind.factor,lower,hi,hjn,hl,a',b'] using
      (h.read_factor X b' a' hr hl)

private theorem rhs_read (hw : w.ReadsEncoded) (h : Inputs w k v μ P B)
    (X : Rect v.order r) (c : Fin r) (W : Nat → ℚ) {i : Nat} (hi : i < v.order) :
    w.read (v.writeRhs w μ (inColumn k.kind X c W)) (rhsAddress v k c.val i) = some (W i) := by
  let a : Fin v.order := ⟨_, row_lt k.kind hi⟩
  have ha : row k.kind v.order a.val = i := row_row k.kind hi
  apply hw
  simpa [rhsAddress,mode_row,cell,inColumn,show row k.kind v.order i = a.val from rfl,ha]
    using h.read_rhs (inColumn k.kind X c W) a c

private theorem updated_column {n : Nat} (k : TriKind) (B : Rect n r) (c : Fin r) (W : Nat → ℚ)
    {i : Nat} (hi : i < n) (y : ℚ) :
    RowSwaps.entry (inColumn k B c W) ⟨_, row_lt k hi⟩ c y =
      inColumn k B c (Function.update W i y) := by
  ext a b
  by_cases hb : b = c
  · subst b
    have hh : a = ⟨_, row_lt k hi⟩ ↔ row k n a.val = i := by
      constructor
      · rintro rfl
        exact row_row k hi
      · intro h
        apply Fin.ext
        change a.val = row k n i
        rw [← h, row_row k a.isLt]
    simp [RowSwaps.entry,inColumn,hh,Function.update_apply]
  · simp [RowSwaps.entry,inColumn,hb]

private theorem accumulate_eq (M : Machine ℚ) (a b : Nat → Option ℚ) (A B : Nat → ℚ)
    (s : ℚ) (i : Nat) (ha : ∀ j < i, a j = some (A j)) (hb : ∀ j < i, b j = some (B j)) :
    Blas.Trsm.accumulate M a b s i = some (mulSubWord M A B s i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp [Blas.Trsm.accumulate,mulSubWord,
      ih (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega)),
      ha i (by omega), hb i (by omega)]

private theorem row_step (M : Machine ℚ) (hw : w.ReadsEncoded) (h : Inputs w k v μ P B)
    (X : Rect v.order r) (c : Fin r) (W : Nat → ℚ) {i : Nat} (hi : i < v.order) :
    solveRow M w k v c.val i (v.writeRhs w μ (inColumn k.kind X c W)) =
      some (v.writeRhs w μ (inColumn k.kind X c
        (Function.update W i (rowValue M (unitDiag k.kind)
          (coeff k.kind (k.kind.factor P)) W i)))) := by
  let A := coeff k.kind (k.kind.factor P)
  let m := v.writeRhs w μ (inColumn k.kind X c W)
  let z := mulSubWord M (A i) W (W i) i
  have hrhs : r ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt c.isLt)
  have hacc : accumulate M (fun j => w.read m (coefficientAddress v k i j))
      (fun j => w.read m (rhsAddress v k c.val j)) (W i) i = some z :=
    accumulate_eq M _ _ (A i) W (W i) i
      (fun _ hj => coefficient_read hw h _ hrhs hi (Or.inl hj))
      (fun _ hj => rhs_read hw h X c W (lt_trans hj hi))
  have hr := rhs_read hw h X c W hi
  change w.read m _ = _ at hr
  have hwrite (y : ℚ) : m.write (rhsAddress v k c.val i) [w.encode y] =
      some (v.writeRhs w μ (inColumn k.kind X c (Function.update W i y))) := by
    rw [← updated_column k.kind X c W hi y]
    simpa only [rhsAddress,cell,mode_row] using
      h.write_entry (inColumn k.kind X c W) ⟨_,row_lt k.kind hi⟩ c y
  change solveRow M w k v c.val i m = _
  cases hunit : unitDiag k.kind with
  | false =>
    have hd : w.read m (coefficientAddress v k i i) = some (A i i) :=
      coefficient_read hw h _ hrhs hi (Or.inr ⟨rfl,hunit⟩)
    simp [solveRow,mode_unit,hunit,hr,hacc,hd,hwrite,rowValue,z,A]
  | true => simp [solveRow,mode_unit,hunit,hr,hacc,hwrite,rowValue,z,A]

private theorem rows_run (M : Machine ℚ) (hw : w.ReadsEncoded) (h : Inputs w k v μ P B)
    (X : Rect v.order r) (c : Fin r) (b : Nat → ℚ) (s : Nat) (hs : s ≤ v.order) :
    solveRows M w k v c.val (v.writeRhs w μ (inColumn k.kind X c b)) s =
      some (v.writeRhs w μ (inColumn k.kind X c
        (states M (unitDiag k.kind) (coeff k.kind (k.kind.factor P)) b s))) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [solveRows, ih (by omega)]
    exact row_step M hw h X c _ (by omega)

private def finishedColumns {n : Nat} (B X : Rect n r) (s : Nat) : Rect n r :=
  fun i j => if j.val < s then X i j else B i j

private theorem columns_run (M : Machine ℚ) (hw : w.ReadsEncoded) (h : Inputs w k v μ P B)
    (c : Nat) (hc : c ≤ r) :
    solveColumns M w k v (v.writeRhs w μ B) c =
      some (v.writeRhs w μ (finishedColumns B (action M k.kind (k.kind.factor P) B) c)) := by
  let X := action M k.kind (k.kind.factor P) B
  induction c with
  | zero =>
    change some (v.writeRhs w μ B) = some (v.writeRhs w μ (finishedColumns B X 0))
    have hzero : finishedColumns B X 0 = B := by ext i j; simp [finishedColumns]
    rw [hzero]
  | succ c ih =>
    let j : Fin r := ⟨c, by omega⟩
    let old := finishedColumns B X c
    have hstart : inColumn k.kind old j (column k.kind B j) = old := by
      ext a b
      by_cases e : b = j
      · subst b
        simp [inColumn,column,row_lt k.kind a.isLt,row_row k.kind a.isLt,old,finishedColumns,j]
      · simp [inColumn,e]
    have hend : inColumn k.kind old j
        (states M (unitDiag k.kind) (coeff k.kind (k.kind.factor P)) (column k.kind B j) v.order) =
        finishedColumns B X (c+1) := by
      ext a b
      by_cases e : b = j
      · subst b
        simp [inColumn,finishedColumns, X,action,j]
      · have hne : b.val ≠ c := fun h => e (Fin.ext h)
        have hcmp : b.val < c + 1 ↔ b.val < c := by omega
        simp [inColumn,old,finishedColumns,e,hcmp]
    have hs := rows_run M hw h old j (column k.kind B j) v.order le_rfl
    rw [hstart,hend] at hs
    rw [Blas.Trsm.solveColumns, ih (by omega)]
    exact hs

/-- The raw loop executes from the ordinary caller store. Only the active RHS is replaced,
at its original buffer handle, base offset and leading dimension. The substitution action
in the result uses precisely the caller's primitive scalar operations. -/
theorem solveColumns_run (M : Machine ℚ) (hw : w.ReadsEncoded) (h : Inputs w k v μ P B) :
    let X := action M k.kind (k.kind.factor P) B
    solveColumns M w k v μ r = some (v.writeRhs w μ X) := by
  intro X
  have hend : finishedColumns B X r = X := by ext i j; simp [finishedColumns,j.isLt]
  have full := columns_run M hw h r le_rfl
  rw [h.writeRhs_self] at full
  exact full.trans (congrArg (fun out => some (v.writeRhs w μ out)) hend)

end NLAlib.Blas.Trsm
