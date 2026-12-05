/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedFrame

/-!
# Physical rounded LU word addressing

Matrix element addresses are computed with the caller's stride and offsets. Changes
outside the target of a scalar assignment are excluded by whole-store equality.

## Main results

* `Call.read_entry`, `Call.write_divide` and `Call.write_pivot` relate the physical operations
  to packed entries at arbitrary stages.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops

variable {m n : Nat}

@[simp] theorem Call.matrix_length (x : Call m n) (a : Rect m n) :
    (x.matrix a).length = x.aStore.length := by simp [Call.matrix]

@[simp] theorem Call.pivots_length (x : Call m n) (p : Fin (min m n) → Option Value) :
    (x.pivots p).length = x.pStore.length := by simp [Call.pivots]

theorem Call.mem_shape (x : Call m n) (s : Frame m n) : (x.mem s).store.shape =
    [1,1,x.aStore.length,1,x.pStore.length,1,1,1,1,1,1,1,1] := by
  simp [Call.mem, Call.scope, Call.caller, Store.shape]

private theorem bounds (x : Call m n) (i : Fin m) (j : Fin n) :
    (j.val * x.lda + i.val) % x.lda = i.val ∧ (j.val * x.lda + i.val) / x.lda = j.val := by
  have hl : i.val < x.lda := lt_of_lt_of_le i.isLt (le_trans (le_max_right ..) x.hld)
  have hp : 0 < x.lda := by omega
  simp [Nat.add_comm (j.val * x.lda), Nat.add_mul_div_right, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, hp]

/-- Read the matrix at its physical word in the caller's backing buffer. -/
theorem Call.read_entry (x : Call m n) (s : Frame m n) (i : Fin m) (j : Fin n) :
    (x.mem s).store.get 2 (x.offA + (j.val * x.lda + i.val)) = some (.real (s.a i j)) := by
  have hf : x.offA + (j.val * x.lda + i.val) < (x.matrix s.a).length := by simpa using x.ha i j
  change ((x.matrix s.a)[_]? : Option (Option Value)).join = _
  rw [List.getElem?_eq_getElem hf]
  simp [matrix, (bounds x i j).1, (bounds x i j).2]

/-- Read one active caller pivot word, with arbitrary prior initialization. -/
theorem Call.read_pivot (x : Call m n) (s : Frame m n) (k : Fin (min m n)) :
    (x.mem s).store.get 4 (x.offP + k.val) = s.piv k := by
  have hk : x.offP + k.val < x.pStore.length := by have := x.hp; omega
  change ((x.pivots s.piv)[_]? : Option (Option Value)).join = _
  rw [List.getElem?_eq_getElem (by simpa using hk)]
  simp [pivots, lt_of_lt_of_le k.isLt (Nat.min_le_left ..),
    lt_of_lt_of_le k.isLt (Nat.min_le_right ..)]

private theorem piv_set (x : Call m n) (s : Frame m n) (k : Fin (min m n)) (p : Fin m) :
    (x.pivots s.piv).set (x.offP+k.val) (some (.int (p.val+1))) =
      x.pivots (recordPivot s k p).piv := by
  apply List.ext_getElem
  · simp
  · intro off h₁ h₂
    rw [List.getElem_set]
    by_cases he : x.offP + k.val = off
    · subst off; simp [Call.pivots, recordPivot, lt_of_lt_of_le k.isLt (Nat.min_le_left ..),
          lt_of_lt_of_le k.isLt (Nat.min_le_right ..)]
    · simp only [he, if_false]
      simp only [Call.pivots, List.getElem_ofFn, recordPivot]
      split
      · rename_i h
        rw [Function.update_of_ne]
        intro hh
        have := congrArg Fin.val hh
        dsimp at this
        omega
      · rfl

/-- A scalar write to IPIV(K) changes exactly that one word. -/
theorem Call.write_pivot (x : Call m n) (s : Frame m n) (k : Fin (min m n)) (p : Fin m) :
    (x.mem s).write (4,x.offP+k.val) [.int (p.val+1)] = some (x.mem (recordPivot s k p)) := by
  rw [Mem.write_eq_some]
  · rw [Mem.updBlock_singleton]
    have hh := piv_set x s k p
    apply congrArg some
    exact congrArg (fun buf => (⟨[[some (.int m)], [some (.int n)], x.matrix s.a,
      [some (.int x.lda)], buf, [some (.int s.info)], [some (.real 1)], [some (.real 0)],
      [some (.real x.sf)], [s.i.map fun k => Value.int k], [s.j.map fun k => Value.int k],
      [s.jp.map fun k => Value.int (k.val + 1)], [some (.logical true)]],x.pos⟩ : Mem Value)) hh
  · change x.offP + k.val + 1 ≤ (x.pivots s.piv).length
    rw [pivots_length]
    have := x.hp
    omega

private theorem matrix_set (x : Call m n) (s : Frame m n) (i : Fin m) (j : Fin n) (v : ℚ) :
    (x.matrix s.a).set (x.offA + (j.val*x.lda+i.val)) (some (.real v)) =
      x.matrix (fun r c => if r = i ∧ c = j then v else s.a r c) := by
  apply List.ext_getElem
  · simp only [List.length_set, Call.matrix, List.length_ofFn]
  · intro off h₁ h₂
    rw [List.getElem_set]
    by_cases he : x.offA + (j.val*x.lda+i.val) = off
    · subst off
      simp [Call.matrix, (bounds x i j).1, (bounds x i j).2]
    · simp only [he, if_false, Call.matrix, List.getElem_ofFn]
      split
      · rename_i h
        rw [if_neg]
        rintro ⟨hr,hc⟩
        have hr' := congrArg Fin.val hr
        have hc' := congrArg Fin.val hc
        dsimp at hr' hc'
        have ha := Nat.mod_add_div (off - x.offA) x.lda
        rw [hr', hc', mul_comm x.lda j.val] at ha
        omega
      · rfl

/-- Update a nominated active matrix cell in the caller storage. -/
theorem Call.write_entry (x : Call m n) (s : Frame m n) (i : Fin m) (j : Fin n) (v : ℚ) :
    (x.mem s).write (2,x.offA + (j.val*x.lda+i.val)) [.real v] =
      some (x.mem {s with a := fun r c => if r = i ∧ c = j then v else s.a r c}) := by
  rw [Mem.write_eq_some]
  · rw [Mem.updBlock_singleton]
    apply congrArg some
    exact congrArg (fun buf => (⟨[[some (.int m)], [some (.int n)], buf,
      [some (.int x.lda)], x.pivots s.piv, [some (.int s.info)], [some (.real 1)],
      [some (.real 0)], [some (.real x.sf)], [s.i.map fun k => Value.int k],
      [s.j.map fun k => Value.int k], [s.jp.map fun k => Value.int (k.val + 1)],
      [some (.logical true)]],x.pos⟩ : Mem Value)) (matrix_set x s i j v)
  · change x.offA + (j.val*x.lda+i.val) + 1 ≤ (x.matrix s.a).length
    rw [matrix_length]
    exact x.ha i j

/-- The running division loop writes just one rounded quotient, preserving the entire rest
of the caller memory and scratch. The supplied row is k+t+1 in zero-based indices. -/
theorem Call.write_divide (x : Call m n) (s : Frame m n) (op : RoundedOps)
    (k : Fin (min m n)) (t : Nat) (r : Fin m) (hr : r.val = k.val + t + 1) :
    (x.mem s).write (2,x.offA + (k.val*x.lda + r.val))
      [.real (op.divide (s.a r (stageCol k)) (s.a (stageRow k) (stageCol k)))] =
      some (x.mem {s with a := divideEntry op s.a k t}) := by
  have he : (fun i j => if i = r ∧ j = stageCol k then
      op.divide (s.a r (stageCol k)) (s.a (stageRow k) (stageCol k)) else s.a i j) =
      divideEntry op s.a k t := by
    ext i j
    by_cases hi : i = r <;> by_cases hj : j = stageCol k
    · subst i; subst j; simp [divideEntry, hr]
    · simp [divideEntry, hi, hj]
    · have hir : i.val ≠ k.val + t + 1 := fun h => hi (Fin.ext (h.trans hr.symm))
      simp [divideEntry, hi, hir]
    · simp [divideEntry, hi, hj]
  simpa only [he, show (stageCol k).val = k.val from rfl] using x.write_entry s r (stageCol k)
    (op.divide (s.a r (stageCol k)) (s.a (stageRow k) (stageCol k)))

end NLAlib.Fortran.Lu.RoundedRun
