/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SwapSource
public import NLAlibTools.Fortran.SwapProgram
import NLAlibTools.Fortran.LuRoundedScalar

/-!
# The column strips of the generated DLASWP routine

## Main results

* `full_columns` iterates the 32 - wide strips by the source's J loop.
* `tail_columns` executes the smaller final strip and its conditional.
-/

@[expose] public section
namespace NLAlib.Fortran.RowSwaps

open Ops
variable {m n : Nat}

/-- Effect of one run of the IPIV traversal, supplied by its separate instruction proof. -/
def StripEffect (x : Call m n) (p : Fin x.len → Fin m) : Prop :=
  ∀ (s : State m n), Ready x s → ∀ (a z : Expr) (b w : Nat), b + w ≤ n →
    (∀ t, Keeps s t → Reads x t a (.int (b + 1 : Nat)) ∧ Reads x t z (.int (b + w : Nat))) →
    ∃ t, Runs x (Source.strip a z) s t ∧ Keeps s t ∧ t.a = columns s.a (order (x.pairs p)) b (b + w)

private theorem slotJ (x : Call m n) : Slot x "J" 7 := ⟨fun _ => rfl,rfl,by decide⟩
private theorem slot32 (x : Call m n) : Slot x "N32" 9 := ⟨fun _ => rfl,rfl,by decide⟩
private theorem readN (x : Call m n) (s : State m n) : Reads x s (.var "N") (.int n) :=
  read_var _ (by decide) rfl

private theorem ready_j (x : Call m n) (s : State m n) (h : Ready x s) (v : Value) :
    Ready x (s.put 7 v) := ⟨h.first,h.last,h.dir,h.ix0,h.live⟩

private theorem ready_32 (x : Call m n) (s : State m n) (h : Ready x s) (v : Value) :
    Ready x (s.put 9 v) := ⟨h.first,h.last,h.dir,h.ix0,h.live⟩

private theorem ready_keeps {x : Call m n} {s t : State m n} (h : Ready x s) (k : Keeps s t) :
    Ready x t :=
  ⟨k.i1.trans h.first,k.i2.trans h.last,k.inc.trans h.dir,k.ix0.trans h.ix0,k.live.trans h.live⟩

/-- Number of columns in full blocks. -/
abbrev offset (n : Nat) := n / 32 * 32
/-- One-based upper bound of a full strip. -/
abbrev edge : Expr := .app "+" [.var "J", .int 31]
/-- Native loop over full strips. -/
abbrev block : Code :=
  .range "J" (.int 1) (.var "N32") (.int 32) (Source.strip (.var "J") edge)

/-- The complete-strip guard followed by its source J loop. -/
def Source.fullColumns : Code :=
  .branch (.app ".NE." [.var "N32", .int 0]) block .skip

private theorem steps_count (s : Nat) : tripCount 1 ((s * 32 : Nat) : Int) 32 = some s := by
  cases s with
  | zero => decide
  | succ k =>
    have h : 1 ≤ (((k + 1) * 32 : Nat) : Int) := by omega
    simp only [tripCount, Int.reduceEq, ↓reduceIte, Int.reduceLT, h]
    change some ((↑((k + 1) * 32) - 1 : Int).toNat / 32 + 1) = _
    congr 1
    omega

private theorem block_edges (x : Call m n) (s : State m n) (j : Nat)
    (hj : j < n / 32) (hjv : s.reg 7 = some (.int (1 + (j : Int) * 32))) :
    Reads x s (.var "J") (.int (j * 32 + 1 : Nat)) ∧ Reads x s edge (.int (j * 32 + 32 : Nat)) := by
  have hh : n + 32 ≤ 2147483647 := le_trans (le_max_left ..) x.hint
  have he : (1 + (j : Int) * 32) = ((j * 32 + 1 : Nat) : Int) := by push_cast; ring
  have hj' := read_reg (slotJ x) (hjv.trans (congrArg _ (congrArg Value.int he)))
  refine ⟨hj', read_binary "+" rfl hj' (read_int x s 31 (by decide)) ?_⟩
  simp only [applyOperator, checkedInteger]
  have hn : ((j * 32 + 1 : Nat) : Int) + 31 = ((j * 32 + 32 : Nat) : Int) := by push_cast; ring
  rw [hn, if_pos (by constructor <;> omega)]

private def invariant (x : Call m n) (s : State m n) (σ : Equiv.Perm (Fin m))
    (j : Nat) (t : State m n) : Prop :=
  Ready x t ∧ t.reg 9 = some (.int (offset n)) ∧ t.a = columns s.a σ 0 (j * 32)

private theorem blocks (x : Call m n) (p : Fin x.len → Fin m) (strip : StripEffect x p)
    (s : State m n) (h : Ready x s) (h₃₂ : s.reg 9 = some (.int (offset n))) :
    ∃ t, Runs x block s t ∧ Ready x t ∧ t.reg 9 = s.reg 9 ∧
      t.a = columns s.a (order (x.pairs p)) 0 (offset n) := by
  let σ := order (x.pairs p)
  have hr : n + 32 ≤ 2147483647 := le_trans (le_max_left ..) x.hint
  obtain ⟨u,he,hu⟩ := range_runs "J" 7 (slotJ x) (.int 1) (.var "N32") (.int 32)
    1 (offset n) 32 (Source.strip (.var "J") edge) (n / 32) (read_int _ _ _ (by decide))
    (read_reg (slot32 x) h₃₂) (read_int _ _ _ (by decide)) (by decide) (by decide)
    (steps_count _) (by change _ ≤ 4294967296; omega)
    (by intro j hj; constructor <;> omega) (invariant x s σ)
    ⟨h,h₃₂, by simp⟩ (fun _ _ _ hp => hp.1.live) (by
      intro j hj t ht
      let u := t.put 7 (.int (1 + (j : Int) * 32))
      obtain ⟨v, hv, hk, ha⟩ := strip u (ready_j x t ht.1 _) _ _ (j * 32) 32 (by omega)
        (fun v hv => block_edges x v j hj (hv.j.trans (by rfl)))
      refine ⟨v, hv, ready_keeps (ready_j x t ht.1 _) hk, hk.n32.trans ht.2.1, ?_⟩
      rw [ha]
      change columns t.a σ (j * 32) (j * 32 + 32) = _
      rw [ht.2.2, columns_append _ _ _ _ _ (by omega) (by omega)]
      congr 1; omega)
  exact ⟨_, he, ready_j x _ hu.1 _, hu.2.1.trans h₃₂.symm, hu.2.2⟩

/-- Run all full blocks, with exact coverage of the prefix of column indices. -/
theorem full_columns (x : Call m n) (p : Fin x.len → Fin m) (strip : StripEffect x p)
    (s : State m n) (h : Ready x s) (h₃₂ : s.reg 9 = some (.int (offset n))) :
    ∃ t, Runs x Source.fullColumns s t ∧ Ready x t ∧ t.reg 9 = s.reg 9 ∧
      t.a = columns s.a (order (x.pairs p)) 0 (offset n) := by
  have hc := read_binary ".NE." (x := x) (s := s) (hd := by rfl) (read_reg (slot32 x) h₃₂)
    (read_int x s 0 (by decide)) (c := .logical (((offset n : Nat) : Int) != 0)) rfl
  by_cases hz : offset n = 0
  · refine ⟨s,branch_runs false ?_ (skip_runs _ _),h,rfl,?_⟩
    · simpa [hz] using hc
    · simp [hz]
  · obtain ⟨u,he,hu,hh,ha⟩ := blocks x p strip s h h₃₂
    have hne : (((offset n : Nat) : Int) != 0) = true := by
      apply bne_iff_ne.mpr
      exact_mod_cast hz
    exact ⟨u,branch_runs true (by rwa [hne] at hc) he,hu,hh,ha⟩

/-- Move to the first column beyond the complete strips. -/
abbrev incr32 : Code := .assign "N32" (.app "+" [.var "N32", .int 1])

/-- Final-strip guard and the source update to its first one-based column. -/
def Source.tailColumns : Code :=
  .branch (.app ".NE." [.var "N32", .var "N"])
    (.seq incr32 (Source.strip (.var "N32") (.var "N"))) .skip

private theorem integer_plus (a b : Int) :
    applyOperator "+" [.int a,.int b] = checkedInteger (a+b) := by
  simp only [applyOperator]

private theorem plus_one (q : Nat) (hq : q + 1 ≤ 2147483647) :
    applyOperator "+" [.int q,.int 1] = some (.int (q + 1 : Nat)) := by
  have he : (q : Int) + 1 = ((q + 1 : Nat) : Int) := by simp
  exact (integer_plus _ _).trans ((congrArg checkedInteger he).trans
    (Lu.RoundedRun.Call.checked hq))

private theorem advance32 (x : Call m n) (s : State m n) (h₃₂ : s.reg 9 = some (.int (offset n))) :
    Runs x incr32 s (s.put 9 (.int (offset n + 1 : Nat))) := by
  have hr : n + 32 ≤ 2147483647 := le_trans (le_max_left ..) x.hint
  have hle : offset n ≤ n := Nat.div_mul_le_self n 32
  apply assign_runs (slot32 x)
  exact read_binary "+" rfl (read_reg (slot32 x) h₃₂) (read_int _ _ _ (by decide))
    (plus_one _ (by omega))

private theorem tail_test (x : Call m n) (s : State m n) (h₃₂ : s.reg 9 = some (.int (offset n))) :
    Reads x s (.app ".NE." [.var "N32", .var "N"]) (.logical (((offset n : Nat) : Int) != n)) :=
  read_binary ".NE." rfl (read_reg (slot32 x) h₃₂) (readN x s) rfl

/-- Run the remainder, including an empty remainder after an exact multiple of 32. -/
theorem tail_columns (x : Call m n) (p : Fin x.len → Fin m) (strip : StripEffect x p)
    (s : State m n) (h : Ready x s) (h₃₂ : s.reg 9 = some (.int (offset n))) :
    ∃ t, Runs x Source.tailColumns s t ∧ t.live ∧
      t.a = columns s.a (order (x.pairs p)) (offset n) n := by
  have hc := tail_test x s h₃₂
  by_cases hz : offset n = n
  · refine ⟨s,branch_runs false ?_ (skip_runs _ _),h.live,?_⟩
    · simpa [hz] using hc
    · simp [hz]
  · have hle : offset n ≤ n := Nat.div_mul_le_self n 32
    let v := s.put 9 (.int (offset n + 1 : Nat))
    have hw := advance32 x s h₃₂
    obtain ⟨t,ht,hk,ha⟩ := strip v (ready_32 x _ h _) (.var "N32") (.var "N") (offset n)
      (n - offset n) (by omega) (by
        intro t ht
        refine ⟨read_reg (slot32 x) (ht.n32.trans (by rfl)), ?_⟩
        rw [Nat.add_sub_of_le hle]
        exact readN _ _)
    have hne : (((offset n : Nat) : Int) != (n : Int)) = true := by
      apply bne_iff_ne.mpr
      exact_mod_cast hz
    refine ⟨t,branch_runs true (by rwa [hne] at hc)
      (seq_runs hw h.live ht), hk.live.trans h.live, ?_⟩
    simpa only [Nat.add_sub_of_le hle, v, State.put] using ha

end NLAlib.Fortran.RowSwaps
