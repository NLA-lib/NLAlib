/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticSearchExecution
public import NLAlib.Ops.Adaptive

/-!
# Data-dependent search for a request capacity

One fresh two-cell buffer holds the running power and the threshold. The continuation
receives the number of loop rounds directly as an index, after scratch has been freed.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.requestSearch_executes` returns the first
  crossing to the continuation, with the full charge for its primitive and control operations.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops Ops.Reference

variable {Op Tst : Type} [Has ScalarOp Op] [Has CmpTst Tst]

/-- Double a stored request until reaching one, binding the integer round count. -/
def requestSearch (request scratch : ℕ) (next : AdaptiveStmt Op Tst) : AdaptiveStmt Op Tst :=
  .search .cell (.const 2) (requestSearchInit request scratch) (Has.inj CmpTst.lt) []
    (requestSearchTest scratch) (requestSearchRound scratch) next

/-- The search performs exactly the observed number of additions and one final comparison.
The continuation sees the original memory, the resulting index and the complete cost history. -/
theorem requestSearch_executes {M : Machine ℝ} {I : Interp Op Tst ℝ} (s : IsScalar M I)
    (c : IsCmp id I) (one : M.lit 1 = 1) (R : ResourceModel Op Tst)
    (w : ∀ o : ScalarOp, R.workspace (Has.inj o) [] = 0) (τ : Tape ℝ)
    {ρ : Env} (a : State Op Tst ℝ) {request buf : ℕ} (hreq : ρ.buf[request]? = some buf)
    {x : ℝ} (hx : a.mem.store.get buf 0 = some x) (hle : a.cur ≤ a.peak)
    (j : ℕ) (early : ∀ i < j, requestPower M x i < 1) (reached : 1 ≤ requestPower M x j)
    {next : AdaptiveStmt Op Tst} {out : Option (State Op Tst ℝ)}
    (hnext : next.Executes I R τ (ρ.pushIdx j)
      {a with cost := a.cost + requestSearchCount j, peak := max a.peak (a.cur + 2)} out) :
    (requestSearch request ρ.buf.length next).Executes I R τ ρ a out := by
  have hb : (ρ.pushBuf a.mem.store.length).buf[ρ.buf.length]? = some a.mem.store.length := by simp
  have hw := request_search_rounds s c R w τ a.mem hb x (a.cost + requestInitCharge)
    (a.cur + 2) (max a.peak (a.cur + 2)) (le_max_right _ _) j early reached 0 j (zero_add j)
  apply AdaptiveStmt.Executes.search hle rfl (request_search_init s one R w τ ρ a hreq hx)
    (n := j + 1) (j := j) (mid := charge requestTestCharge
      (atRound M x a.mem (a.cost + requestInitCharge) (a.cur + 2) (max a.peak (a.cur + 2)) j))
  · simpa [atRound, requestInitialized, charge, requestInitCharge, requestPower, add_assoc] using hw
  · omega
  · convert hnext using 1
    simp [released, charge, atRound, requestSearchCount, scratchMem, Store.pop,
      requestSearchTest, operands, dimensions, requestCell, Reference.index, requestAddressCharge,
      add_assoc, two_nsmul]
    ac_rfl

end NLAlib.SpectralBisection.RelativeAutomatic
