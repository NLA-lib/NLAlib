/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SwapProgram
public import NLAlibTools.Fortran.SwapSource

/-!
# Selecting and initializing the DLASWP pivot traversal

## Main results

* `setup_nonzero_only` initializes the bound and cursor registers for either sign of INCX.
* `setup_zero` follows the zero-increment return.
* `n32_runs` computes the number of columns in complete 32-column blocks.
-/

@[expose] public section
namespace NLAlib.Fortran.RowSwaps

open Ops
variable {m n : Nat}

/-- One-based pivot cursor expression in the negative-increment branch. -/
abbrev firstIxExpr : Expr :=
  .app "+" [.var "K1", .app "*" [.app "-" [.var "K1", .var "K2"], .var "INCX"]]

/-- The four assignments to pivot traversal state in either nonzero-increment branch. -/
def setupSign (rev : Bool) : Code :=
  .seq (.assign "IX0" (if rev then firstIxExpr else .var "K1"))
    (.seq (.assign "I1" (.var (if rev then "K2" else "K1")))
      (.seq (.assign "I2" (.var (if rev then "K1" else "K2")))
        (.assign "INC" (.int (if rev then -1 else 1)))))

/-- Signed-increment branch at the start of the pinned subroutine. -/
def setupCode : Code :=
  .branch (.app ".GT." [.var "INCX", .int 0]) (setupSign false)
    (.branch (.app ".LT." [.var "INCX", .int 0]) (setupSign true) .ret)

/-- First computation following the increment branch. -/
def n32Code : Code := .assign "N32" (.app "*" [.app "/" [.var "N", .int 32], .int 32])

private theorem k1 (x : Call m n) (s : State m n) :
    Reads x s (.var "K1") (.int ((x.lo : Int) + 1)) :=
  read_var _ (by decide) rfl

private theorem k2 (x : Call m n) (s : State m n) :
    Reads x s (.var "K2") (.int ((x.lo : Int) + x.len)) :=
  read_var _ (by decide) rfl

private theorem incx (x : Call m n) (s : State m n) :
    Reads x s (.var "INCX") (.int x.increment) := read_var _ (by decide) rfl

private theorem check_gt (x : Call m n) (s : State m n) :
    Reads x s (.app ".GT." [.var "INCX", .int 0]) (.logical (0 < x.increment)) :=
  read_binary _ rfl (incx x s) (read_int x s 0 (by decide)) rfl

private theorem check_lt (x : Call m n) (s : State m n) :
    Reads x s (.app ".LT." [.var "INCX", .int 0]) (.logical (x.increment < 0)) :=
  read_binary _ rfl (incx x s) (read_int x s 0 (by decide)) rfl

private theorem reverse_ix (x : Call m n) (s : State m n) (hr : x.rev = true) :
    Reads x s firstIxExpr (.int x.firstIx) := by
  let d : Int := -((x.len - 1 : Nat) : Int)
  let prod : Int := ((x.len - 1 : Nat) : Int) * x.stride
  have hlen := x.hlen
  have hm := x.hrows
  have hi := x.hint
  have hs := x.hix
  unfold maxInteger at hi hs
  have he : (x.lo : Int) + 1 - ((x.lo : Int) + x.len) = d := by
    dsimp [d]
    omega
  have hd : -2147483648 ≤ d ∧ d ≤ 2147483647 := by dsimp [d]; omega
  have hprod : 0 ≤ prod := by dsimp [prod]; positivity
  have hlarge : (x.len - 1) * x.stride ≤ x.len * x.stride :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hcap : x.lo + 1 + (x.len - 1) * x.stride ≤ 2147483647 := by omega
  have last : (x.lo : Int) + 1 + prod ≤ 2147483647 := by dsimp only [prod]; exact_mod_cast hcap
  have hD : Reads x s (.app "-" [.var "K1", .var "K2"]) (.int d) :=
    read_binary _ rfl (k1 x s) (k2 x s) (by simp [applyOperator, checkedInteger, he, hd])
  have hmul : d * x.increment = prod := by simp [d, prod, Call.increment, hr]
  have hp : Reads x s (.app "*" [.app "-" [.var "K1", .var "K2"], .var "INCX"])
      (.int prod) := read_binary _ rfl hD (incx x s) (by
        simp [applyOperator, hmul, checkedInteger, show -2147483648 ≤ prod ∧ prod ≤ 2147483647
          by omega])
  apply read_binary _ rfl (k1 x s) hp
  change checkedInteger ((x.lo : Int) + 1 + prod) = _
  rw [checkedInteger, if_pos (show -2147483648 ≤ (x.lo : Int) + 1 + prod ∧
    (x.lo : Int) + 1 + prod ≤ 2147483647 from ⟨by omega,last⟩)]
  simp only [Call.firstIx, hr, ↓reduceIte, prod]


private def prepared (x : Call m n) (s : State m n) : State m n :=
  (((s.put 6 (.int x.firstIx)).put 1 (.int x.firstRow)).put 2 (.int x.lastRow)).put 3
    (.int x.direction)

private theorem prepare_runs (x : Call m n) (s : State m n) (hl : s.live) :
    Runs x (setupSign x.rev) s (prepared x s) := by
  have a : Reads x s (if x.rev then firstIxExpr else Expr.var "K1") (.int x.firstIx) := by
    cases h : x.rev
    · simpa [Call.firstIx, h] using k1 x s
    · simpa [h] using reverse_ix x s h
  let s1 := s.put 6 (.int x.firstIx)
  let s2 := s1.put 1 (.int x.firstRow)
  let s3 := s2.put 2 (.int x.lastRow)
  have b : Reads x s1 (.var (if x.rev then "K2" else "K1")) (.int x.firstRow) := by
    cases h : x.rev
    · simpa [Call.firstRow, h] using k1 x s1
    · simpa [Call.firstRow, h] using k2 x s1
  have c : Reads x s2 (.var (if x.rev then "K1" else "K2")) (.int x.lastRow) := by
    cases h : x.rev
    · simpa [Call.lastRow, h] using k2 x s2
    · simpa [Call.lastRow, h] using k1 x s2
  have d : Reads x s3 (.int (if x.rev then -1 else 1)) (.int x.direction) := by
    unfold Call.direction
    apply read_int
    cases x.rev <;> decide
  apply seq_runs (assign_runs (r := 6) (⟨fun _ => rfl,rfl,by decide⟩ : Slot x "IX0" 6) a) hl
  apply seq_runs (assign_runs (⟨fun _ => rfl,rfl,by decide⟩ : Slot x "I1" 1) b) hl
  apply seq_runs (assign_runs (⟨fun _ => rfl,rfl,by decide⟩ : Slot x "I2" 2) c) hl
  exact assign_runs (⟨fun _ => rfl,rfl,by decide⟩ : Slot x "INC" 3) d

/-- Nonzero INCX sets up the signed traversal and leaves the matrix unchanged. -/
theorem setup_nonzero_only (x : Call m n) (a : Lu.Rect m n) (hs : x.stride ≠ 0) :
    ∃ s, Runs x setupCode (start a) s ∧ Ready x s ∧ s.a = a := by
  let s := start a
  have hl : s.live := rfl
  have h := prepare_runs x s hl
  refine ⟨prepared x s,?_,⟨rfl,rfl,rfl,rfl,hl⟩,rfl⟩
  have hg := check_gt x s
  have hlt := check_lt x s
  cases hr : x.rev
  · rw [hr] at h
    have inc : 0 < x.increment := by simp [Call.increment, hr]; omega
    rw [decide_eq_true inc] at hg
    exact branch_runs true hg h
  · rw [hr] at h
    have inc : x.increment < 0 := by simp [Call.increment, hr]; omega
    rw [decide_eq_false (not_lt_of_ge inc.le)] at hg
    rw [decide_eq_true inc] at hlt
    exact branch_runs false hg (branch_runs true hlt h)

/-- A zero increment returns before N32, any matrix read, or any store. -/
theorem setup_zero (x : Call m n) (a : Lu.Rect m n) (hs : x.stride = 0) :
    Runs x setupCode (start a) ((start a).put 11 (.logical false)) := by
  have inc : x.increment = 0 := by simp [Call.increment, hs]
  have hg := check_gt x (start a)
  have hl := check_lt x (start a)
  rw [inc] at hg hl
  exact branch_runs false hg (branch_runs false hl (ret_runs x _))

/-- The N32 assignment uses truncating integer division on the nonnegative column count. -/
theorem n32_runs (x : Call m n) (s : State m n) :
    Runs x n32Code s (s.put 9 (.int ((n / 32 * 32 : Nat) : Int))) := by
  have hn := x.hint
  unfold maxInteger at hn
  have hr : Reads x s (.var "N") (.int n) := read_var _ (by decide) rfl
  have h32 := read_int x s 32 (by decide)
  have hdvd : (n : Int).tdiv 32 = (n / 32 : Nat) := rfl
  have divr : Reads x s (.app "/" [.var "N", .int 32]) (.int (n / 32 : Nat)) := by
    apply read_binary _ rfl hr h32
    change (if (32 : Int) = 0 then none else checkedInteger ((n : Int).tdiv 32)) = _
    rw [if_neg (by decide), hdvd, checkedInteger, if_pos (by omega)]
  have hm : (n / 32) * 32 ≤ n := Nat.div_mul_le_self _ _
  have rr : Reads x s (.app "*" [.app "/" [.var "N", .int 32], .int 32])
      (.int ((n / 32 * 32 : Nat) : Int)) := by
    apply read_binary _ rfl divr h32
    change checkedInteger (((n / 32 : Nat) : Int) * 32) = _
    rw [show ((n / 32 : Nat) : Int) * 32 = ((n / 32 * 32 : Nat) : Int) by push_cast; rfl]
    rw [checkedInteger, if_pos (by omega)]
  exact assign_runs (⟨fun _ => rfl,rfl,by decide⟩ : Slot x "N32" 9) rr

end NLAlib.Fortran.RowSwaps
