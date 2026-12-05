/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SwapIndices
public import NLAlibTools.Fortran.SwapProgram

/-!
# Pivot traversals within a DLASWP column strip

The source computes one signed vector subscript per candidate row. Each pivot action
uses the absolute value read from the original caller buffer. The matrix invariant
folds the permutations in their actual execution order, forward or backward.
-/

@[expose] public section
namespace NLAlib.Fortran.RowSwaps
open Ops

variable {m n : Nat}

local macro "slot" : tactic => `(tactic| exact ⟨fun _ => rfl, rfl, by decide⟩)

theorem Keeps.refl (s : State m n) : Keeps s s :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Keeps.trans {s t u : State m n} (a : Keeps s t) (b : Keeps t u) : Keeps s u :=
  ⟨b.i1.trans a.i1,b.i2.trans a.i2,b.inc.trans a.inc,b.ix0.trans a.ix0,
    b.j.trans a.j,b.n32.trans a.n32,b.live.trans a.live⟩

private theorem keeps_put {s : State m n} (r : Fin 12) (v : Value) (hr : r ∈ [0, 4, 5]) :
    Keeps s (s.put r v) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl <;> constructor <;> rfl

private theorem keeps_cells {s t : State m n}
    (h : ∀ r : Fin 12, r ≠ 8 → r ≠ 10 → t.reg r = s.reg r) : Keeps s t :=
  ⟨h 1 (by decide) (by decide),h 2 (by decide) (by decide),h 3 (by decide) (by decide),
    h 6 (by decide) (by decide),h 7 (by decide) (by decide),h 9 (by decide) (by decide),
    h 11 (by decide) (by decide)⟩

/-- The scalar column loop exchanges a pair of distinct rows using its TEMP word. -/
abbrev CellRule (x : Call m n) := ∀ (s : State m n) (i p : Fin m) (b w : Nat)
    (a z : Expr), Reads x s a (.int (b + 1 : Nat)) → Reads x s z (.int (b + w : Nat)) →
    b + w ≤ n → s.reg 0 = some (.int (i.val + 1 : Nat)) →
    s.reg 4 = some (.int (p.val + 1 : Nat)) → s.live → i ≠ p →
    ∃ t, Runs x (.range "K" a z (.int 1) Source.cells) s t ∧
      t.a = columns s.a (Equiv.swap i p) b (b + w) ∧
      ∀ l : Fin 12, l ≠ 8 → l ≠ 10 → t.reg l = s.reg l

private theorem swap_branch (x : Call m n) (cells : CellRule x) (s : State m n)
    (i p : Fin m) (b w : Nat) (a z : Expr) (ra : Reads x s a (.int (b + 1 : Nat)))
    (rz : Reads x s z (.int (b + w : Nat))) (hw : b + w ≤ n)
    (hi : s.reg 0 = some (.int (i.val + 1 : Nat))) (hp : s.reg 4 = some (.int (p.val + 1 : Nat)))
    (live : s.live) :
    ∃ u, Runs x (.branch (.app ".NE." [.var "IP",.var "I"])
      (.range "K" a z (.int 1) Source.cells) .skip) s u ∧
      u.a = columns s.a (Equiv.swap i p) b (b + w) ∧
      ∀ l : Fin 12, l ≠ 8 → l ≠ 10 → u.reg l = s.reg l := by
  have rI : Reads x s (.var "I") _ := read_reg (by slot : Slot x "I" 0) hi
  have rP : Reads x s (.var "IP") _ := read_reg (by slot : Slot x "IP" 4) hp
  by_cases h : i = p
  · subst p
    refine ⟨s, branch_runs false (read_binary ".NE." rfl rP rI ?_) (skip_runs x s), ?_,
      fun _ _ _ => rfl⟩
    · simp [applyOperator]
    · rw [Equiv.swap_self]; exact (columns_one _ _ _).symm
  · obtain ⟨u,hu,hm,hreg⟩ := cells s i p b w a z ra rz hw hi hp live h
    refine ⟨u, branch_runs true (read_binary ".NE." rfl rP rI ?_) hu, hm,hreg⟩
    have hne : p.val ≠ i.val := fun he => h (Fin.ext he.symm)
    simp [applyOperator, hne]

private theorem add_cursor (x : Call m n) (s : State m n) (j : Nat) (hj : j < x.len)
    (hx : s.reg 5 = some (.int (x.cursor j))) : Runs x
      (.assign "IX" (.app "+" [.var "IX",.var "INCX"])) s (s.put 5 (.int (x.cursor (j + 1)))) := by
  have rI := read_reg (by slot : Slot x "IX" 5) hx
  have rS : Reads x s (.var "INCX") (.int x.increment) := read_var "INCX" (by decide) rfl
  apply assign_runs (by slot : Slot x "IX" 5) (read_binary "+" rfl rI rS ?_)
  simp only [applyOperator, x.cursor_next, checkedInteger, if_pos (x.cursor_bounds hj)]

private structure RowState (x : Call m n) (p : Fin x.len → Fin m) (s : State m n)
    (b w k : Nat) (t : State m n) : Prop where
  matrix : t.a = columns s.a (x.prefix p k) b (b + w)
  ix : t.reg 5 = some (.int (x.cursor k))
  kept : Keeps s t

private theorem row_run (x : Call m n) (cells : CellRule x) (p : Fin x.len → Fin m)
    (hp : x.Pivots p) (hs : x.stride ≠ 0) (s : State m n) (ready : Ready x s)
    (a z : Expr) (b w : Nat) (hw : b + w ≤ n)
    (bounds : ∀ t, Keeps s t →
      Reads x t a (.int (b + 1 : Nat)) ∧ Reads x t z (.int (b + w : Nat)))
    (j : Nat) (hj : j < x.len) (t : State m n) (h : RowState x p s b w j t) :
    ∃ u, Runs x (Source.candidate a z) (t.put 0 (.int (x.firstRow + j * x.direction))) u ∧
      RowState x p s b w (j + 1) u := by
  let k : Fin x.len := ⟨j,hj⟩
  let i := (x.atPair p k).1
  let piv := (x.atPair p k).2
  let q := t.put 0 (.int (x.firstRow + j * x.direction))
  let v := q.put 4 (.int (piv.val + 1 : Nat))
  have hq : Keeps s q := h.kept.trans (keeps_put _ _ (by decide))
  have hv : Keeps s v := hq.trans (keeps_put _ _ (by decide))
  have ri : v.reg 0 = some (.int (i.val + 1 : Nat)) := by
    change some (Value.int (x.firstRow + j * x.direction)) = _
    rw [show x.firstRow + j * x.direction = _ from x.row_value p k]
  have rp : v.reg 4 = some (.int (piv.val + 1 : Nat)) := by simp [v,State.put]
  have ixq : q.reg 5 = some (.int (x.cursor k.val)) := h.ix
  have load := assign_runs (by slot : Slot x "IP" 4) (read_pivot x p hp q k ixq)
  have rnd := swap_branch x cells v i piv b w a z (bounds v hv).1 (bounds v hv).2 hw ri rp
    (hv.live.trans ready.live)
  obtain ⟨v',swap,hm,hr⟩ := rnd
  have hv' : Keeps s v' := hv.trans (keeps_cells hr)
  have ix' : v'.reg 5 = some (.int (x.cursor j)) := (hr 5 (by decide) (by decide)).trans h.ix
  refine ⟨v'.put 5 (.int (x.cursor (j + 1))), ?_, ?_⟩
  · exact seq_runs load (hv.live.trans ready.live)
      (seq_runs swap (hv'.live.trans ready.live) (add_cursor x v' j hj ix'))
  · constructor
    · change v'.a = _
      change v'.a = columns t.a (Equiv.swap i piv) b (b + w) at hm
      rw [hm, h.matrix, columns_comp, show x.prefix p (j + 1) = _ from x.prefix_succ p k hs]
    · simp [State.put]
    · exact hv'.trans (keeps_put _ _ (by decide))

/-- Starting from a configured row traversal, execute the actual nested pivot loop and
obtain the row permutation throughout this strip, for either direction and any nonzero stride. -/
theorem strip_of_cells (x : Call m n) (cells : CellRule x) (p : Fin x.len → Fin m)
    (hp : x.Pivots p) (hs : x.stride ≠ 0) (s : State m n) (ready : Ready x s)
    (a z : Expr) (b w : Nat) (hw : b + w ≤ n)
    (bounds : ∀ t, Keeps s t →
      Reads x t a (.int (b + 1 : Nat)) ∧ Reads x t z (.int (b + w : Nat))) :
    ∃ t, Runs x (Source.strip a z) s t ∧ Keeps s t ∧
      t.a = columns s.a (order (x.pairs p)) b (b + w) := by
  let t₀ := s.put 5 (.int x.firstIx)
  have hkeep : Keeps s t₀ := keeps_put _ _ (by decide)
  have reset := assign_runs (by slot : Slot x "IX" 5)
    (read_reg (by slot : Slot x "IX0" 6) ready.ix0)
  have r1 := read_reg (by slot : Slot x "I1" 1) (hkeep.i1.trans ready.first)
  have r2 := read_reg (by slot : Slot x "I2" 2) (hkeep.i2.trans ready.last)
  have inc := read_reg (by slot : Slot x "INC" 3) (hkeep.inc.trans ready.dir)
  have hfirst : -2147483648 ≤ x.firstRow ∧ x.firstRow ≤ 2147483647 := by
    simpa using x.row_bounds (t := 0) (Nat.zero_le _)
  have hdir : -2147483648 ≤ x.direction ∧ x.direction ≤ 2147483647 := by
    cases hv : x.rev <;> simp [Call.direction, hv]
  have hmax : x.len ≤ doRadix := by
    have h₁ := x.hrows; have h₂ := x.hint; unfold maxInteger at h₂; unfold doRadix; omega
  obtain ⟨t,ht,inv⟩ := range_runs "I" 0 (by slot : Slot x "I" 0)
    (.var "I1") (.var "I2") (.var "INC") _ _ _ (Source.candidate a z) x.len r1 r2 inc
    hfirst hdir x.row_count hmax (fun _ => x.row_bounds) (RowState x p s b w)
    (by constructor
        · simp [t₀,State.put]
        · simp [t₀,State.put,Call.cursor]
        · exact hkeep)
    (fun _ _ _ h => h.kept.live.trans ready.live)
    (row_run x cells p hp hs s ready a z b w hw bounds)
  refine ⟨_, seq_runs reset (hkeep.live.trans ready.live) ht, ?_, ?_⟩
  · exact inv.kept.trans (keeps_put _ _ (by decide))
  · simpa only [State.put, Call.prefix_full] using inv.matrix

end NLAlib.Fortran.RowSwaps
