/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SwapSource
public import NLAlibTools.Fortran.SwapAccess

/-!
# Signed traversal and physical pivot reads in DLASWP

Default integer bounds cover all visited indices and the one-past-end cursor increment,
including the negative final subscript of a reversed high-stride traversal.
-/

@[expose] public section
namespace NLAlib.Fortran.RowSwaps
open Ops

variable {m n : Nat}

/-- One-based signed pivot-vector cursor at a chronological iteration or its exit. -/
def Call.cursor (x : Call m n) (t : Nat) : Int :=
  x.firstIx + t * x.increment

theorem Call.row_count (x : Call m n) :
    tripCount x.firstRow x.lastRow x.direction = some x.len := by
  have hl := x.hlen
  cases hv : x.rev <;>
    simp [Call.firstRow, Call.lastRow, Call.direction, hv, tripCount, show 1 ≤ x.len from hl]

theorem Call.row_bounds (x : Call m n) {t : Nat} (ht : t ≤ x.len) :
    -2147483648 ≤ x.firstRow + t*x.direction ∧ x.firstRow + t*x.direction ≤ 2147483647 := by
  have h₁ := x.hint
  have h₂ := x.hrows
  unfold maxInteger at h₁
  cases hv : x.rev <;> simp [Call.firstRow, Call.direction, hv] <;> omega

theorem Call.row_value (x : Call m n) (p : Fin x.len → Fin m) (t : Fin x.len) :
    x.firstRow + t.val*x.direction = ((x.atPair p t).1.val + 1 : Nat) := by
  have ht := t.isLt
  cases hv : x.rev <;> simp [Call.firstRow, Call.atPair, Call.rowIndex, Call.direction,
    hv, Fin.val_rev] <;> omega

theorem Call.cursor_value (x : Call m n) (t : Fin x.len) :
    x.cursor t.val = (x.lo + (x.rowIndex t).val*x.stride + 1 : Nat) := by
  have h₁ : 1 ≤ x.len := x.hlen
  have ht := t.isLt
  cases hv : x.rev
  · simp [Call.cursor, Call.firstIx, Call.increment, Call.rowIndex, hv]; ring
  · simp only [Call.cursor, Call.firstIx, Call.increment, Call.rowIndex, hv,
      ↓reduceIte, Fin.val_rev]
    push_cast
    rw [Nat.cast_sub h₁, Nat.cast_sub (show t.val + 1 ≤ x.len by omega)]
    push_cast
    ring

theorem Call.cursor_bounds (x : Call m n) {t : Nat} (ht : t ≤ x.len) :
    -2147483648 ≤ x.cursor t ∧ x.cursor t ≤ 2147483647 := by
  have h := x.hix
  unfold maxInteger at h
  have h₁ : 1 ≤ x.len := x.hlen
  have h₂ : (t : Int) * x.stride ≤ (x.len : Int) * x.stride :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  have h₃ : (x.stride : Int) ≤ (x.len : Int) * x.stride := by
    simpa using (mul_le_mul_of_nonneg_right (show (1 : Int) ≤ x.len by exact_mod_cast h₁)
      (show (0 : Int) ≤ x.stride by positivity))
  have h₄ : (x.lo : Int) + 1 + (x.len : Int)*x.stride ≤ 2147483647 := by exact_mod_cast h
  have h₅ : 0 ≤ (t : Int)*x.stride := by positivity
  cases hv : x.rev
  · simp [Call.cursor, Call.firstIx, Call.increment, hv]; omega
  · simp only [Call.cursor, Call.firstIx, Call.increment, hv, ↓reduceIte]
    rw [Nat.cast_sub h₁]
    push_cast
    constructor <;> nlinarith

theorem Call.cursor_next (x : Call m n) (t : Nat) :
    x.cursor t + x.increment = x.cursor (t+1) := by
  simp [Call.cursor]; ring

/-- Reading IPIV(IX) in the source expression obtains the selected signed absolute row. -/
theorem read_pivot (x : Call m n) (p : Fin x.len → Fin m) (hp : x.Pivots p)
    (s : State m n) (t : Fin x.len) (hix : s.reg 5 = some (.int (x.cursor t.val))) :
    Reads x s (.app "IPIV" [.var "IX"]) (.int ((x.atPair p t).2.val+1 : Nat)) := by
  have href : (Expr.app "IPIV" [.var "IX"]).refs abi = ["IPIV","IX"] := by cbv
  have hd : (abi.find? "IPIV").map Decl.shape = some ["*"] := rfl
  constructor
  · rw [href]; intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl|rfl <;> decide
  · intro addr ha
    rw [href] at ha
    have pbase : addr "IPIV" = some (5,x.offP) := ha _ (by simp)
    have ixbase : addr "IX" = some (12,0) := ha _ (by simp)
    have ix : (x.mem s).store.get 12 0 = some (.int (x.cursor t.val)) := (x.read_reg s 5).trans hix
    have hx := x.cursor_value t
    have hidx : 1 ≤ x.cursor t.val := by rw [hx]; omega
    have hoff : (x.cursor t.val - 1).toNat = x.lo + (x.rowIndex t).val*x.stride := by
      rw [hx]; omega
    simp only [readExpr, ixbase, Bind.bind, Option.bind_some, List.mapM_cons, List.mapM_nil,
      ix, hd, hidx, guard, pure, pbase, hoff]
    exact hp (x.rowIndex t)

end NLAlib.Fortran.RowSwaps
