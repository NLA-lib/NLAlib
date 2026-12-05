/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SwapProgram

/-!
# Reading and exchanging DLASWP matrix words

## Main results

* `read_cell` resolves two integer expressions to the original physical matrix.
* `store_cell` writes the indexed cell and leaves the rest of the physical image intact.
-/

@[expose] public section

namespace NLAlib.Fortran.RowSwaps

open Ops
variable {m n : Nat} {x : Call m n} {s : State m n}

private theorem matrix_refs (i j : Expr) :
    (Expr.app "A" [i,j]).refs abi = ["A","LDA"] ++ (i.refs abi ++ j.refs abi) := by
  have hd : abi.find? "A" = some ⟨"A", .double, ["LDA", "*"], none, .inout⟩ := rfl
  simp [Expr.refs, hd]

private theorem cell_names (i j : Expr) (r : Fin m) (c : Fin n)
    (hi : Reads x s i (.int (r.val + 1 : Nat))) (hj : Reads x s j (.int (c.val + 1 : Nat))) :
    ∀ k ∈ (Expr.app "A" [i,j]).refs abi, k ∈ abi.slots := by
  rw [matrix_refs]
  intro k hk
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with (rfl|rfl)|(h|h)
  · decide
  · decide
  · exact hi.known k h
  · exact hj.known k h

theorem read_cell (i j : Expr) (r : Fin m) (c : Fin n)
    (hi : Reads x s i (.int (r.val + 1 : Nat))) (hj : Reads x s j (.int (c.val + 1 : Nat))) :
    Reads x s (.app "A" [i,j]) (.real (s.a r c)) := by
  refine ⟨cell_names _ _ _ _ hi hj, ?_⟩
  intro addr h
  rw [matrix_refs] at h
  have hi' := hi.read addr (fun k h' => h k (by simp [h']))
  have hj' := hj.read addr (fun k h' => h k (by simp [h']))
  have ha : addr "A" = some (1,x.offA) := h _ (by simp)
  have hl : addr "LDA" = some (2,0) := h _ (by simp)
  have sh : (abi.find? "A").map Decl.shape = some ["LDA","*"] := rfl
  have ld : (x.mem s).store.get 2 0 = some (.int x.lda) := rfl
  have rr : (r.val : Int) + 1 ≤ x.lda := by have := x.hld; omega
  have ind : ((c.val : Int) * x.lda + ((r.val : Int) + 1)).toNat - 1 =
      c.val * x.lda + r.val := by
    rw [show (c.val : Int) * x.lda + ((r.val : Int) + 1) = (↑(c.val * x.lda + r.val + 1) : Int)
      by push_cast; ring, Int.toNat_natCast, Nat.add_sub_cancel]
  simpa [readExpr, List.mapM_cons, hi', hj', sh, ha, hl, readMatrix, ld, rr, ind]
    using (show (x.mem s).store.get 1 (x.offA + (c.val * x.lda + r.val)) =
      some (.real (s.a r c)) from x.read_image s.a r c)

theorem store_cell (i j val : Expr) (r : Fin m) (c : Fin n) (v : ℚ)
    (hi : Reads x s i (.int (r.val + 1 : Nat))) (hj : Reads x s j (.int (c.val + 1 : Nat)))
    (hv : Reads x s val (.real v)) :
    Runs x (.store "A" [i,j] val) s {s with a := entry s.a r c v} := by
  let es := [Expr.app "A" [i,j], val]
  let addr := fun k => ((names es).zip ((names es).map x.base)).lookup k
  have inc (e : Expr) (he : e ∈ es) (k : String) (hk : k ∈ e.refs abi) : k ∈ names es := by
    simpa only [names, List.mem_eraseDups] using List.mem_flatMap.mpr ⟨e,he,hk⟩
  have kv : ∀ k ∈ names es, k ∈ abi.slots := by
    intro k hk
    obtain ⟨e, he, hh⟩ := List.mem_flatMap.mp (by simpa only [names, List.mem_eraseDups] using hk)
    rcases (show e = .app "A" [i,j] ∨ e = val from by simpa [es] using he) with rfl|rfl
    · exact cell_names i j r c hi hj k hh
    · exact hv.known k hh
  have harr (k : String) (hk : k ∈ (Expr.app "A" [i,j]).refs abi) :
      addr k = some (x.base k) := base_lookup x.base _ (inc _ (by simp [es]) k hk)
  have ha : addr "LDA" = some (2,0) := harr _ (by simp [matrix_refs])
  have hir := hi.read addr (fun k hk => harr k (by simp [matrix_refs, hk]))
  have hjr := hj.read addr (fun k hk => harr k (by simp [matrix_refs, hk]))
  have hv' := hv.read addr (fun k hk => base_lookup x.base _ (inc _ (by simp [es]) k hk))
  intro ext τ extra
  apply eval_call_of rfl (input_operands x extra es kv) (b := [(1,x.offA)]) rfl
  · intro a h
    rcases List.mem_append.mp h with h|h
    · exact x.live_names s _ kv a h
    · simp only [List.mem_singleton] at h
      subst a
      change 1 < 19
      decide
  · exact x.shape_same _ _
  · change (do
      let vals ← [i,j].mapM (readExpr abi addr (x.mem s))
      let a ← elementAddress abi "A" addr (1,x.offA) vals (x.mem s)
      (x.mem s).write a [← readExpr abi addr (x.mem s) val]) = _
    simp only [List.mapM_cons, List.mapM_nil, hir, hjr, hv', Bind.bind, pure,
      Option.bind_some, x.matrix_address s addr r c ha]
    exact x.write_entry s r c v

end NLAlib.Fortran.RowSwaps
