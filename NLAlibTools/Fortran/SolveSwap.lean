/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SolveLink
public import NLAlibTools.Fortran.SolveHandoff
public import NLAlibTools.Fortran.SolveAccuracy
public import NLAlibTools.Fortran.SwapGeometry

/-!
# The pivot vector passed to DLASWP by the generated solve

## Main results

* `factor_pivot_words` reads the original LU vector retained by the solver frame.
* `helper_permutation` identifies the two signed calls with the mutually inverse LU permutations.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

open Ops RoundedRun

variable {n r : Nat}

/-- Signed dimension bounds for the loop counters of the pivot helper. -/
def Call.IntegerRange (x : Call n r) : Prop :=
  max (r + 32) (max (n+1) x.ldb) ≤ maxInteger

/-- The helper receives the RHS buffer as its only mutable array and traverses the complete
IPIV vector at unit absolute stride. -/
def Call.helper (x : Call n r) (fw : Bool) (hn : n ≠ 0) (hi : x.IntegerRange) :
    RowSwaps.Call n r where
  lda := x.ldb
  offA := x.offB
  aStore := x.bStore
  hld := x.hldb
  ha := x.hb
  lo := 0
  len := n
  stride := 1
  rev := !fw
  offP := x.offP
  pStore := x.pStore
  pos := x.pos
  hlen := Nat.pos_of_ne_zero hn
  hrows := by omega
  hint := hi
  hix := by
    have H : n+1 ≤ maxInteger := le_trans (le_max_left ..) (le_trans (le_max_right ..) hi)
    simpa [Nat.add_comm] using H

/-- The completed factorization's actual physical IPIV cells satisfy the helper's pivot law. -/
theorem factor_pivot_words (s : RightHandSides n r) (f : Factorization n)
    (fw : Bool) (hn : n ≠ 0) (hi : (s.attach f f.buffers).IntegerRange) :
    ((s.attach f f.buffers).helper fw hn hi).Pivots f.pivot := by
  intro i
  let k : Fin (min n n) := ⟨i.val, by rw [min_self]; exact i.isLt⟩
  have h := f.layout.output_pivot f.arithmetic f.pick f.start k
  change ((f.layout.pivots f.finish.piv)[f.layout.offP + (0 + i.val * 1)]?).join = _
  rw [Nat.mul_one, Nat.zero_add]
  change (f.layout.pivots f.finish.piv)[f.layout.offP+i.val]?.join =
    some (.int (((selected f.arithmetic f.layout f.pick f.start k).val + 1 : Nat) : Int))
  change (f.layout.pivots f.finish.piv)[f.layout.offP+i.val]?.join = _ at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- The actual positive and negative call sites select the LU permutation and its inverse. -/
theorem helper_permutation (s : RightHandSides n r) (f : Factorization n)
    (fw : Bool) (hn : n ≠ 0) (hi : (s.attach f f.buffers).IntegerRange) :
    RowSwaps.order (((s.attach f f.buffers).helper fw hn hi).pairs f.pivot) =
      if fw then f.order else f.order.symm := by
  let p := selected f.arithmetic f.layout f.pick f.start
  have he : List.ofFn (fun k : Fin n => ((⟨0+k.val,by omega⟩ : Fin n),f.pivot k)) =
      List.ofFn (fun k : Fin n => (k,f.pivot k)) := by
    congr 1
    funext k
    congr 1
    apply Fin.ext
    exact Nat.zero_add _
  cases fw
  · change RowSwaps.order (List.ofFn
      (fun k : Fin n => ((⟨0+k.val, by omega⟩ : Fin n), f.pivot k))).reverse = f.order.symm
    rw [he, RowSwaps.order_reverse, order_square_log]
  · change RowSwaps.order (List.ofFn
      (fun k : Fin n => ((⟨0+k.val, by omega⟩ : Fin n), f.pivot k))) = f.order
    rw [he, order_square_log]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1400000 in
-- Reduce the concrete seven-argument frame only at its two signed call sites.
/-- Agreement of caller and helper physical dimensions and layout, including entry padding. -/
theorem invokeSwap_of_helper (x : Call n r) (fw : Bool) (hn : n ≠ 0) (hi : x.IntegerRange)
    (t : Tape Value) (b c : Rect n r)
    (hk : let h := x.helper fw hn hi
      eval (interpretation dlaswp.toInterface (fun _ _ _ _ _ => none)) t dlaswp.routine.body h.env
        (h.caller (h.image b)) = some (h.caller (h.image c))) :
    invokeSwap t (.int r) (.int x.ldb) (.int n) (.int (if fw then 1 else -1))
      (x.rhs b) x.pStore x.offB x.offP x.pos =
      some (swapMemory (.int r) (.int x.ldb) (.int n) (.int (if fw then 1 else -1))
        (x.rhs c) x.pStore x.pos) := by
  have hlen : (x.rhs b).length = x.bStore.length := by simp [Call.rhs]
  let y := x.helper fw hn hi
  have he : swapEnv (x.rhs b) x.pStore x.offB x.offP = y.env := by
    unfold swapEnv
    rw [hlen]
    rfl
  have hm (a : Rect n r) : swapMemory (.int r) (.int x.ldb) (.int n)
        (.int (if fw then 1 else -1)) (x.rhs a) x.pStore x.pos = y.caller (y.image a) := by
    have hinc : y.increment = (if fw then 1 else -1) := by cases fw <;> rfl
    have hrow : y.lo+y.len = n := Nat.zero_add _
    unfold RowSwaps.Call.caller swapMemory
    rw [hinc, hrow]
    rfl
  unfold invokeSwap
  rw [he, hm b, hm c]
  exact hk

end NLAlib.Fortran.Lu.Solve
