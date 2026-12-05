/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedEntries
public import NLAlibTools.Fortran.LuPivot

/-!
# Selection and physical pivot offsets in rounded DGETF2

The native IDAMAX function receives the remaining column, read at the actual base with
unit stride. The caller translates its relative index into an absolute row with two
checked integer operations.

## Main results

* `select_runs` executes the generated one-based pivot assignment.
* `exact_pivot_query` realizes the earliest-maximum query on every physical active column.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops LuRuntime

variable {m n : Nat} (x : Call m n)

/-- The starting physical address of the active pivot search. -/
def Call.diagonalAddr (k : Fin (min m n)) : Address :=
  (2, x.offA + (k.val * x.lda + k.val))

/-- The one-based relative IDAMAX return, for the current column and remaining rows. -/
def PivotQuery (f : FunctionBindings) (pick : Selector m n) : Prop :=
  ∀ (s : Frame m n) (k : Fin (min m n)), f.iamax (m - k.val : Nat) (x.diagonalAddr k)
    1 (x.mem s) = some (((pick s.a k).val - k.val + 1 : Nat) : Int)

private theorem query (f : FunctionBindings) (μ : Mem Value) (num rel : Nat)
    (a : Address) (v : Option Value) (hq : f.iamax num a 1 μ = some (rel : Int))
    (hrel : rel ≤ maxInteger) :
    actualFunction f μ "IDAMAX" [⟨some (.int num), none⟩, ⟨v, some a⟩, ⟨some (.int 1), none⟩] =
      some (.int rel) := by
  simp only [actualFunction, integerValue, Option.pure_def, Bind.bind, Option.bind_some, hq]
  exact Call.checked hrel

private theorem one_actual (f : FunctionBindings) (addr : String → Option Address)
    (μ : Mem Value) : actual f addr μ Source.one = ⟨some (.int 1), none⟩ := by
  simp [actual, resolveActual, readExpr, checkedInteger, Source.one]

/-- JP receives the checked sum of the starting-row offset and the one-based relative
IDAMAX result. The raw external query may be any implementation meeting its physical contract. -/
theorem select_runs (op : RoundedOps) (f : FunctionBindings) (ext : Externals)
    (τ : Tape Value) (pick : Selector m n) (sel : ∀ a k, StagePivot a k (pick a k))
    (law : PivotQuery x f pick) (k : Fin (min m n)) (s : Frame m n)
    (hj : s.j = some (k.val + 1)) :
    Runs (roundedInterp op f ext) τ x k Source.select s {s with jp := some (pick s.a k)} := by
  let names := ["J", "M", "A", "LDA"]
  let ins := [(10,0), (0,0), (2,x.offA), (3,0)]
  let addr := addresses names ins
  let p := pick s.a k
  have hfit := x.hint
  have hp := (sel s.a k).active
  have hJ := var_actual f addr _ "J" (10,0) _ rfl (x.j_word s hj)
  have hR := remaining_actual x f k s hj addr rfl rfl
  unfold Source.divisions at hR
  have h1 := one_actual f addr (x.mem s)
  have hstart := matrix_actual x f s addr (stageRow k) (stageCol k) Source.j Source.j rfl rfl
    (congrArg Actual.value hJ) (congrArg Actual.value hJ)
  have hcount : actual f addr (x.mem s) (Source.add Source.mLeft Source.one) =
      ⟨some (.int (m - k.val : Nat)), none⟩ := by
    rw [binary_actual _ _ _ "+" rfl _ _ _ _ hR h1]
    exact congrArg (fun v => (⟨v, none⟩ : Actual)) (plus_nat f _ (rowsBelow m k.val) 1
      (m - k.val) none none (by unfold rowsBelow; omega) (by omega))
  have hoff : actual f addr (x.mem s) (Source.sub Source.j Source.one) =
      ⟨some (.int k.val), none⟩ := by
    rw [binary_actual _ _ _ "-" rfl _ _ _ _ hJ h1]
    exact congrArg (fun v => (⟨v, none⟩ : Actual)) (minus_nat f _ (k.val + 1) 1 k.val
      (some (10, 0)) none (by omega) (by omega))
  let qe := Expr.app "IDAMAX" [Source.add Source.mLeft Source.one, Source.jj, Source.one]
  have hquery : actual f addr (x.mem s) qe = ⟨some (.int (p.val-k.val+1 : Nat)), none⟩ := by
    change actual _ _ _ (.app "IDAMAX" _) = _
    rw [actual, resolveActual]
    have hd : dgetf2.find? "IDAMAX" = none := rfl
    simp only [hd, List.map_cons, List.map_nil]
    change (⟨actualFunction _ _ _ [actual f addr _ _, actual f addr _ _, actual f addr _ _],
      none⟩ : Actual) = _
    rw [hcount, hstart, h1]
    exact congrArg (fun v => (⟨v, none⟩ : Actual)) (query f _ (m - k.val) (p.val - k.val + 1)
      (x.diagonalAddr k) (some (.real (s.a (stageRow k) (stageCol k)))) (law s k) (by omega))
  apply assign_of x op f ext τ k s _ "JP" _ (.int (p.val+1 : Nat)) (11,0) names ins
    (by rounded_addresses) rfl (by cbv) (by cbv)
  · simp [ins, Mem.Live, Call.mem, Call.scope, Call.caller]
  · change (actual f addr _ (Source.add (Source.sub Source.j Source.one) qe)).value = _
    rw [binary_actual _ _ _ "+" rfl _ _ _ _ hoff hquery]
    exact plus_nat f (x.mem s) k.val (p.val - k.val + 1) (p.val + 1) none none
      (by dsimp [p]; omega) (by omega)
  · rfl

/-- Distinct earlier equal maxima are excluded by the first-maximum requirement. -/
theorem stagePivot_unique {a : Rect m n} {k : Fin (min m n)} {p q : Fin m}
    (hp : StagePivot a k p) (hq : StagePivot a k q) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact False.elim ((not_lt_of_ge (hp.maximal q hq.active)) (hq.first p hp.active h))
  · exact h
  · exact False.elim ((not_lt_of_ge (hq.maximal p hp.active)) (hp.first q hq.active h))

/-- Exact IDAMAX on the physical column section returns its earliest maximum.
The section starts at the actual diagonal and includes only the remaining rows. -/
theorem exact_pivot_query (k : Fin (min m n)) (s : Frame m n) :
    ∃ p : Fin m, StagePivot s.a k p ∧ exactIamax (m-k.val : Nat) (x.diagonalAddr k) 1
      (x.mem s) = some ((p.val-k.val+1 : Nat) : Int) := by
  let d := rowsBelow m k.val
  have hk : k.val < m := (stageRow k).isLt
  have hlen : d+1 = m-k.val := by dsimp [d, rowsBelow]; omega
  let row (j : Fin (d+1)) : Fin m := ⟨k.val+j.val, by omega⟩
  let col : Panel d 0 := fun i _ => s.a (row i) (stageCol k)
  have hread (j : Fin (d+1)) :
      getReal (x.mem s) (atOffset (x.diagonalAddr k) (j.val*1)) = some (col j 0) := by
    have h := x.read_entry s (row j) (stageCol k)
    dsimp only [row, stageCol] at h
    have he : x.offA+(k.val*x.lda+k.val)+j.val = x.offA+(k.val*x.lda+(k.val+j.val)) := by omega
    simp only [getReal, atOffset, Call.diagonalAddr, mul_one, he, col]
    exact (show (do
      let .real y ← (x.mem s).store.get 2 (x.offA+(k.val*x.lda+(k.val+j.val))) | none
      pure y) = some _ by rw [h]; rfl)
  obtain ⟨q, hq, hr⟩ := exactIamax_firstMaximum (x.mem s) (x.diagonalAddr k) 1
    (by decide) col hread
  have prev (i : Fin m) (hi : k.val ≤ i.val) : ∃ j : Fin (d+1), row j = i := by
    refine ⟨⟨i.val-k.val, by omega⟩, Fin.ext (by dsimp [row]; omega)⟩
  refine ⟨row q, ⟨by dsimp [row]; omega, ?_, ?_⟩, ?_⟩
  · intro i hi; obtain ⟨j, rfl⟩ := prev i hi
    exact hq.maximal j
  · intro i hi hlt; obtain ⟨j, rfl⟩ := prev i hi
    apply hq.first j
    change k.val + j.val < k.val + q.val at hlt
    exact Nat.lt_of_add_lt_add_left hlt
  · rw [← hlen]
    simpa [row] using hr

end NLAlib.Fortran.Lu.RoundedRun
