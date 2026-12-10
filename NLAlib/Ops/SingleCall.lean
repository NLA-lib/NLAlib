/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.WeightedCost
public import NLAlib.Ops.Reference.Accounting
public import NLAlib.Ops.Link

/-!
# Tracing one optional subroutine call

A context contains one distinguished subtree outside any loop. Its prefix evaluator returns
the actual memory and environment on entry. Work outside that invocation is bounded by the
static work of the context with its hole erased.

## Main results

* `NLAlib.Ops.SingleCall.split_work` bounds the work outside the measured invocation.
* `NLAlib.Ops.SingleCall.firstEntry_instrument` identifies its entry in the source evaluator.
-/

@[expose] public section
namespace NLAlib.Ops

/-- A single distinguished call site, possibly on the false arm of a conditional. -/
inductive SingleCall (Op Tst : Type) where
  /-- The distinguished invocation itself. -/
  | hole
  /-- Execute the first statement before entering the call context. -/
  | before (s : Stmt Op Tst) (c : SingleCall Op Tst)
  /-- Execute the second statement after leaving the call context. -/
  | after (c : SingleCall Op Tst) (s : Stmt Op Tst)
  /-- Reach the invocation when the test selects its false branch. -/
  | otherwise (q : Tst) (ds : List IExp) (xs : List Operand) (s : Stmt Op Tst)
      (c : SingleCall Op Tst)
  /-- Enter the body after a bounded index query. -/
  | bindIdx (q : Tst) (xs : List Operand) (bound : IExp) (c : SingleCall Op Tst)
  /-- Enter the body with a fresh buffer. -/
  | alloc (fmt : StorageFormat) (len : IExp) (c : SingleCall Op Tst)
  /-- Enter the body with the supplied dimensions and buffer views. -/
  | frame (ds : List IExp) (xs : List Operand) (c : SingleCall Op Tst)
  /-- Retain the program annotation surrounding the invocation. -/
  | note (n : Note) (c : SingleCall Op Tst)

namespace SingleCall

variable {Op Tst K : Type}

/-- Restore the full program at its designated site. -/
def plug (s : Stmt Op Tst) : SingleCall Op Tst → Stmt Op Tst
  | .hole => s
  | .before t c => .seq t (plug s c)
  | .after c t => .seq (plug s c) t
  | .otherwise q ds xs t c => .ite q ds xs t (plug s c)
  | .bindIdx q xs b c => .bindIdx q xs b (plug s c)
  | .alloc fmt n c => .allocAs fmt n (plug s c)
  | .frame ds xs c => .frame ds xs (plug s c)
  | .note n c => .note n (plug s c)

/-- Evaluate the prefix only, following the program's guards and allocations up to the call. -/
def firstEntry (I : Interp Op Tst K) (τ : Tape K) :
    SingleCall Op Tst → Env → Mem K → Option (Env × Mem K)
  | .hole, ρ, m => some (ρ, m)
  | .before t c, ρ, m => (eval I τ t ρ m).bind (firstEntry I τ c ρ)
  | .after c _, ρ, m => firstEntry I τ c ρ m
  | .otherwise q ds xs _ c, ρ, m =>
    (IExp.evalList ρ.idx ds).bind fun d => (Operand.evalList ρ xs).bind fun a =>
      (I.test q d a m).bind fun v => if v then none else firstEntry I τ c ρ m
  | .bindIdx q xs bound c, ρ, m =>
    (Operand.evalList ρ xs).bind fun a => (bound.eval ρ.idx).bind fun b =>
      (I.index q a m).bind fun i => if i ≤ b then firstEntry I τ c (ρ.pushIdx i) m else none
  | .alloc _ len c, ρ, m =>
    (len.eval ρ.idx).bind fun n => firstEntry I τ c (ρ.pushBuf m.store.length)
      ⟨m.store.push n, m.pos⟩
  | .frame ds xs c, ρ, m =>
    (IExp.evalList ρ.idx ds).bind fun d => (Operand.evalList ρ xs).bind fun a =>
      if m.Live a then firstEntry I τ c (Env.frame d a) m else none
  | .note _ c, ρ, m => firstEntry I τ c ρ m

/-- Locate the same site in the canonical tree that charges all structural instructions. -/
def instrument : SingleCall Op Tst → SingleCall (Op ⊕ Bookkeeping) Tst
  | .hole => .hole
  | .before s c => .before (tally [.sequence]) (.before s.instrument c.instrument)
  | .after c s => .before (tally [.sequence]) (.after c.instrument s.instrument)
  | .otherwise q ds xs s c =>
    .before (tally (indexBookkeeping ds ++ operandBookkeeping xs ++ [.branch]))
      (.otherwise q ds xs s.instrument c.instrument)
  | .bindIdx q xs b c => .before (tally (operandBookkeeping xs ++ b.bookkeeping ++ [.bindIdx]))
      (.bindIdx q xs b c.instrument)
  | .alloc fmt len c =>
    .before (tally len.bookkeeping)
      (.before (.call (.inr .allocate) [.const fmt.bytes, len] [] [])
        (.after (.alloc fmt len c.instrument)
          (.call (.inr .release) [.const fmt.bytes, len] [] [])))
  | .frame ds xs c => .before (tally (indexBookkeeping ds ++ operandBookkeeping xs ++ [.frame]))
      (.frame ds xs c.instrument)
  | .note _ c => c.instrument

/-- Instrumenting before or after reassembling the tree yields the same instructions. -/
theorem plug_instrument (c : SingleCall Op Tst) (s : Stmt Op Tst) :
    c.instrument.plug s.instrument = (c.plug s).instrument := by
  induction c <;> simp [instrument, plug, Stmt.instrument, *]

/-- Structural accounting leaves the source call's entry memory and environment unchanged. -/
theorem firstEntry_instrument (I : Interp Op Tst K) (τ : Tape K) (c : SingleCall Op Tst)
    (ρ : Env) (m : Mem K) : c.instrument.firstEntry I.instrument τ ρ m = c.firstEntry I τ ρ m := by
  induction c generalizing ρ m with
  | alloc fmt len c ih =>
    simp only [instrument, firstEntry, run_tally, Option.bind_some, eval, IExp.evalList,
      Operand.evalList, Interp.callS_instrument_inr, ih,
      show (IExp.const fmt.bytes).eval ρ.idx = some fmt.bytes from rfl]
    cases len.eval ρ.idx <;> rfl
  | _ => simp [instrument, firstEntry, run_tally, run_instrument, *] <;> rfl

/-- Link each closed sibling on the path while preserving the frame surrounding the hole. -/
def link {Lo : Type} (T : Table Op Lo Tst) : SingleCall Op Tst → SingleCall Lo Tst
  | .hole => .hole
  | .before s c => .before (s.link T) (c.link T)
  | .after c s => .after (c.link T) (s.link T)
  | .otherwise q ds xs s c => .otherwise q ds xs (s.link T) (c.link T)
  | .bindIdx q xs b c => .bindIdx q xs b (c.link T)
  | .alloc f n c => .alloc f n (c.link T)
  | .frame ds xs c => .frame ds xs (c.link T)
  | .note n c => .note n (c.link T)

/-- The linked evaluator reaches the same entry point as the induced high-level interpreter. -/
theorem firstEntry_link {Lo : Type} (I : Interp Lo Tst K) (T : Table Op Lo Tst)
    (τ : Tape K) (c : SingleCall Op Tst) (ρ : Env) (m : Mem K) :
    (c.link T).firstEntry I τ ρ m = c.firstEntry (I.link T) τ ρ m := by
  induction c generalizing ρ m <;> simp [link, firstEntry, run_link, *] <;> rfl

/-- A successful run gives a measured inner work increment or zero when the call is skipped. -/
def Measured (I : Interp Op Tst K) (W : Op → List ℕ → ℕ) (τ : Tape K)
    (work : Count Op Tst →+ ℕ) (s : Stmt Op Tst) (k : ℕ) :
    Option (Env × Mem K) → Prop
  | none => k = 0
  | some (ρ, m) => ∃ x y : St Op Tst K, x.mem = m ∧ x.cur ≤ x.peak ∧
      evalCounted I W τ s ρ x = some y ∧ k = work y.cost - work x.cost

/-- Charge all driver instructions and the actual increment measured inside its one call. -/
theorem split_work (I : Interp Op Tst K) (W op : Op → List ℕ → ℕ)
    (q : Tst → List ℕ → ℕ) (τ : Tape K) (c : SingleCall Op Tst) (s : Stmt Op Tst)
    {ρ : Env} {a b : St Op Tst K} (ha : a.cur ≤ a.peak)
    (hr : evalCounted I W τ (c.plug s) ρ a = some b) :
    ∃ k, Measured I W τ (Count.lift (Sum.elim op q)) s k (c.firstEntry I τ ρ a.mem) ∧
      Count.lift (Sum.elim op q) b.cost ≤ Count.lift (Sum.elim op q) a.cost +
        stmtWeightedCost op q (c.plug .abort) ρ.idx + k := by
  induction c generalizing ρ a b with
  | hole =>
    refine ⟨_, ⟨a, b, rfl, ha, hr, rfl⟩, ?_⟩
    simp only [plug, stmtWeightedCost, Nat.add_zero]
    omega
  | before t c ih =>
    obtain ⟨m, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨k, hm, hw⟩ := ih (Reference.consistent_of_evalCounted h₁ ha) h₂
    have he := map_mem_exec I W τ t ρ a
    rw [h₁] at he
    refine ⟨k, by simpa only [firstEntry, ← he, Option.map_some, Option.bind_some] using hm, ?_⟩
    have ht := evalCounted_weight_le op q h₁
    simp only [plug, stmtWeightedCost]
    omega
  | after c t ih =>
    obtain ⟨m, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨k, hm, hw⟩ := ih ha h₁
    have ht := evalCounted_weight_le op q h₂
    refine ⟨k, hm, ?_⟩
    simp only [plug, stmtWeightedCost]
    omega
  | otherwise test ds xs t c ih =>
    obtain ⟨d, hd, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨a', hx, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨v, hv, hr⟩ := Option.bind_eq_some_iff.mp hr
    have ht : Count.lift (Sum.elim op q) (a.tick test d).cost =
        Count.lift (Sum.elim op q) a.cost + q test d := by
      simp [St.tick, Count.test, Count.lift_single]
    simp only [firstEntry, hd, hx, hv, Option.bind_some]
    simp only [plug, stmtWeightedCost, hd, Option.map_some, Option.getD_some]
    cases v
    · obtain ⟨k, hm, hw⟩ := ih (a := a.tick test d) ha hr
      rw [ht] at hw
      exact ⟨k, hm, by omega⟩
    · have hw := evalCounted_weight_le op q (show evalCounted I W τ t ρ _ = some b from hr)
      rw [ht] at hw
      exact ⟨0, rfl, by omega⟩
  | bindIdx test xs bound c ih =>
    obtain ⟨as, hx, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨B, hB, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨i, hi, hr⟩ := Option.bind_eq_some_iff.mp hr
    split_ifs at hr with hb
    obtain ⟨k, hm, hw⟩ := ih (a := a.tick test []) ha hr
    change Measured _ _ _ _ _ k (firstEntry I τ c (ρ.pushIdx i) a.mem) at hm
    refine ⟨k, by simpa only [firstEntry, hx, hB, hi, Option.bind_some, if_pos hb] using hm, ?_⟩
    have hs := Finset.le_sup (s := Finset.range (B+1)) (b := i)
      (f := fun j => stmtWeightedCost op q (c.plug .abort) (ρ.idx ++ [j]))
      (Finset.mem_range.mpr (by omega))
    simp only [St.tick, map_add, Count.test, Count.lift_single, one_nsmul, Sum.elim_inr,
      Env.pushIdx] at hw
    simp only [plug, stmtWeightedCost, hB, Option.getD_some]
    omega
  | alloc fmt len c ih =>
    obtain ⟨n, hn, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨m, h, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨k, hm, hw⟩ := ih (Nat.le_max_right ..) h
    exact ⟨k, by simpa only [firstEntry, hn, Option.bind_some] using hm, hw⟩
  | frame ds xs c ih =>
    obtain ⟨d, hd, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨as, hx, hr⟩ := Option.bind_eq_some_iff.mp hr
    split_ifs at hr with hl
    obtain ⟨k, hm, hw⟩ := ih ha hr
    refine ⟨k, by simpa only [firstEntry, hd, hx, Option.bind_some, if_pos hl] using hm, ?_⟩
    simpa only [plug, stmtWeightedCost, hd, Operand.evalList_off_of_evalList hx,
      Env.idx_frame] using hw
  | note _ _ ih => exact ih ha hr

end SingleCall
end NLAlib.Ops
