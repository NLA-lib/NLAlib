/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedLoop
public import NLAlibTools.Fortran.LuRoundedStorage

/-!
# Initial caller memory and returned LU values

A complete initialized active rectangle can be supplied in existing caller storage.
Padding and the previously present pivot and status words are arbitrary. On return the
same physical words decode the packed matrix and LAPACK's absolute one-based pivot log.

## Main results

* `Call.initial_caller` identifies the entry image with ordinary caller memory.
* `Call.output_pivot` reads each finally stored pivot at its physical offset.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops

variable {m n : Nat}

/-- Ordinary caller memory with the original arrays, dimensions and signed INFO cell. -/
def Call.original (x : Call m n) (info : Option Value) : Mem Value :=
  ⟨[[some (.int m)], [some (.int n)], x.aStore, [some (.int x.lda)], x.pStore, [info]], x.pos⟩

/-- The active input entries are initialized and represented at their physical offsets. -/
def Call.Holds (x : Call m n) (a : Rect m n) : Prop :=
  ∀ (i : Fin m) (j : Fin n), x.aStore[x.offA + (j.val*x.lda+i.val)]'(x.ha i j) =
    some (.real (a i j))

/-- Read the old pivot log, including uninitialized words. -/
def Call.initial (x : Call m n) (a : Rect m n) : Frame m n :=
  start a fun k => x.pStore[x.offP+k.val]'(by have := x.hp; omega)

private theorem matrix_of_holds (x : Call m n) (a : Rect m n) (ha : x.Holds a) :
    x.matrix a = x.aStore := by
  apply List.ext_getElem
  · exact x.matrix_length a
  · intro j hj hj'
    simp only [Call.matrix, List.getElem_ofFn]
    split
    · rename_i h
      let r : Fin m := ⟨(j-x.offA) % x.lda, h.2.1⟩
      let c : Fin n := ⟨(j-x.offA) / x.lda, h.2.2⟩
      have he : x.offA + (c.val*x.lda+r.val) = j := by
        have hh := Nat.mod_add_div (j-x.offA) x.lda
        dsimp only [c,r]
        rw [mul_comm _ x.lda]
        omega
      exact (ha r c).symm.trans (by simp [he])
    · rfl

private theorem initial_pivots (x : Call m n) (a : Rect m n) :
    x.pivots (x.initial a).piv = x.pStore := by
  apply List.ext_getElem
  · exact x.pivots_length _
  · intro j hj hj'
    simp only [Call.pivots, List.getElem_ofFn]
    split
    · rename_i h
      dsimp only [Call.initial, start]
      simp only [Nat.add_sub_cancel' h.1]
    · rfl

/-- The declarative argument image uses precisely the caller's original six buffers. -/
theorem Call.initial_caller (x : Call m n) (a : Rect m n) (ha : x.Holds a) (info : Option Value) :
    x.caller (x.initial a) info = x.original info := by
  unfold caller original
  rw [initial_pivots]
  change (⟨[_,_,x.matrix a,_,_,_],x.pos⟩ : Mem Value) = _
  rw [matrix_of_holds x a ha]

/-- A returned packed entry is read at the same physical address in the original argument A. -/
theorem Call.output_entry (x : Call m n) (s : Frame m n) (i : Fin m) (j : Fin n) :
    (x.caller s (some (.int s.info))).store.get 2 (x.offA + (j.val*x.lda+i.val)) =
      some (.real (s.a i j)) := x.read_entry s i j

/-- The complete returned vector of IPIV values at the caller's physical offsets. -/
theorem Call.output_pivot (x : Call m n) (op : RoundedOps) (pick : Selector m n)
    (s : Frame m n) (k : Fin (min m n)) :
    let out := finished op x pick s
    (x.caller out (some (.int out.info))).store.get 4 (x.offP+k.val) =
      some (.int ((selected op x pick s k).val + 1)) := by
  intro out
  change (x.mem out).store.get 4 _ = _
  rw [x.read_pivot out k, finished_piv]

end NLAlib.Fortran.Lu.RoundedRun
