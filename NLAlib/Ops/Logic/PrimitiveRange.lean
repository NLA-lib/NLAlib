/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Exec

/-!
# Range predicates at primitive operands visited by a reference execution

A primitive guard can express that an exact sum is in range, or that a divisor is nonzero.
Reference branches and intermediate stores determine which guards must hold.

## Main results

* `NLAlib.Ops.PrimitiveRange.eval` transports a successful reference execution when every visited
  primitive satisfies its guard and checked calls agree within that range.
-/

@[expose] public section

namespace NLAlib.Ops.PrimitiveRange

variable {O Q K : Type}

/-- A local range predicate receives the operation, dimensions, resolved input and output
addresses, and the memory immediately before the primitive. -/
abbrev Guard (O K : Type) := O → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Mem K → Prop

/-- The loop body meets its local range condition at each true test before exit. -/
def whileRange {α : Type} (test : ℕ → α → Option Bool) (body : ℕ → α → Option α)
    (ok : ℕ → α → Prop) : ℕ → ℕ → α → Prop
  | 0, _, _ => True
  | k + 1, i, a => test i a = some true →
    ok i a ∧ ∀ b, body i a = some b → whileRange test body ok k (i + 1) b

/-- Every primitive actually reached by the reference meets the operand range condition.
There is no comparison to the final result, nor any requirement that a checked program return. -/
def Holds (J : Interp O Q K) (τ : Tape K) (guard : Guard O K) :
    Stmt O Q → Env → Mem K → Prop
  | .skip, _, _ | .abort, _, _ => True
  | .seq s t, ρ, a => Holds J τ guard s ρ a ∧
    ∀ b, Ops.eval J τ s ρ a = some b → Holds J τ guard t ρ b
  | .call o ds xs ys, ρ, a => ∀ d x y, IExp.evalList ρ.idx ds = some d →
    Operand.evalList ρ xs = some x → Operand.evalList ρ ys = some y → guard o d x y a
  | .ite q ds xs t e, ρ, a => ∀ v, J.testAt q ds xs ρ a = some v →
    if v then Holds J τ guard t ρ a else Holds J τ guard e ρ a
  | .bindIdx q xs bound t, ρ, a => ∀ x n v, Operand.evalList ρ xs = some x →
    bound.eval ρ.idx = some n → J.index q x a = some v → v ≤ n → Holds J τ guard t (ρ.pushIdx v) a
  | .allocAs _ len t, ρ, a => ∀ n, len.eval ρ.idx = some n →
    Holds J τ guard t (ρ.pushBuf a.store.length) ⟨a.store.push n, a.pos⟩
  | .frame ds xs t, ρ, a => ∀ d x, IExp.evalList ρ.idx ds = some d →
    Operand.evalList ρ xs = some x → a.Live x → Holds J τ guard t (Env.frame d x) a
  | .loop n t, ρ, a => ∀ k, n.eval ρ.idx = some k → ∀ i < k, ∀ b,
    iter (fun j => Ops.eval J τ t (ρ.pushIdx j)) i a = some b → Holds J τ guard t (ρ.pushIdx i) b
  | .whileFuel bound q ds xs t e, ρ, a => ∀ k, bound.eval ρ.idx = some k →
    let test := fun i => J.testAt q ds xs (ρ.pushIdx i)
    let body := fun i => Ops.eval J τ t (ρ.pushIdx i)
    whileRange test body (fun i => Holds J τ guard t (ρ.pushIdx i)) k 0 a ∧
    ∀ j b, whileIter (fun i m => (test i m).map (·, m)) body k 0 a = some (j, b) →
      Holds J τ guard e (ρ.pushIdx j) b
  | .note _ t, ρ, a => Holds J τ guard t ρ a

private theorem iter_transfer {α : Type} {t u : ℕ → α → Option α} {n : ℕ} {a b : α}
    (h : iter t n a = some b) (step : ∀ i < n, ∀ c e, iter t i a = some c →
      t i c = some e → u i c = some e) : iter u n a = some b := by
  induction n generalizing b with
  | zero => exact h
  | succ n ih =>
    obtain ⟨c, hc, he⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨c, ih hc (fun i hi => step i (by omega)), step n (by omega)
      c b hc he⟩

private theorem while_transfer {α : Type} {q : ℕ → α → Option Bool} {t u : ℕ → α → Option α}
    {ok : ℕ → α → Prop} (step : ∀ i c e, ok i c → t i c = some e → u i c = some e)
    {k i j a b} (range : whileRange q t ok k i a)
    (h : whileIter (fun l m => (q l m).map (·, m)) t k i a = some (j, b)) :
    whileIter (fun l m => (q l m).map (·, m)) u k i a = some (j, b) := by
  induction k generalizing i a with
  | zero => exact h
  | succ k ih =>
    cases hv : q i a with
    | none => simp [whileIter, hv] at h
    | some v =>
      cases v with
      | false => simpa [whileIter, hv] using h
      | true =>
        obtain ⟨ha, hs⟩ := range hv
        obtain ⟨c, hc, rest⟩ := Option.bind_eq_some_iff.mp
          (show (t i a).bind _ = some (j, b) by simpa [whileIter, hv] using h)
        simpa [whileIter, hv, step _ _ _ ha hc] using ih (hs _ hc) rest

/-- A successful reference statement has exactly the same returned memory under checked
primitives when every visited call is in range and agrees there. -/
theorem eval {J I : Interp O Q K} {τ : Tape K} {guard : Guard O K}
    (calls : ∀ o d xs ys a b, guard o d xs ys a → J.call o d xs ys τ a = some b →
      I.call o d xs ys τ a = some b)
    (tests : I.test = J.test) (indices : I.index = J.index)
    {s : Stmt O Q} {ρ : Env} {a b : Mem K}
    (range : Holds J τ guard s ρ a) (href : Ops.eval J τ s ρ a = some b) :
    Ops.eval I τ s ρ a = some b := by
  induction s generalizing ρ a b with
  | skip => exact href
  | abort => exact href
  | seq s t ihs iht =>
    obtain ⟨c, hc, hb⟩ := Option.bind_eq_some_iff.mp href
    exact Option.bind_eq_some_iff.mpr ⟨c, ihs range.1 hc, iht (range.2 _ hc) hb⟩
  | call o ds xs ys =>
    simp only [Ops.eval, Option.bind_eq_some_iff] at href ⊢
    obtain ⟨d, hd, x, hx, y, hy, h⟩ := href
    obtain ⟨live, call, shape⟩ := Interp.callS_eq_some_iff.mp h
    exact ⟨d, hd, x, hx, y, hy, Interp.callS_eq_some_iff.mpr
      ⟨live, calls _ _ _ _ _ _ (range _ _ _ hd hx hy) call, shape⟩⟩
  | ite q ds xs t e ht he =>
    simp only [Ops.eval, Option.bind_eq_some_iff, tests] at href ⊢
    obtain ⟨d, hd, x, hx, v, hv, hs⟩ := href
    have hr := range v (by simp [Interp.testAt, hd, hx, hv])
    refine ⟨d, hd, x, hx, v, hv, ?_⟩
    cases v <;> first | exact ht hr hs | exact he hr hs
  | bindIdx q xs bound t ih =>
    simp only [Ops.eval, Option.bind_eq_some_iff, indices] at href ⊢
    obtain ⟨x, hx, n, hn, v, hv, he⟩ := href
    refine ⟨x, hx, n, hn, v, hv, ?_⟩
    split at he
    · rename_i hle
      rw [if_pos hle]
      exact ih (range _ _ _ hx hn hv hle) he
    · cases he
  | allocAs fmt len t ih =>
    simp only [Ops.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at href ⊢
    obtain ⟨n, hn, c, hc, rfl⟩ := href
    exact ⟨n, hn, c, ih (range _ hn) hc, rfl⟩
  | loop n t ih =>
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp href
    exact Option.bind_eq_some_iff.mpr ⟨k, hk, iter_transfer h
      (fun i hi c _ hc => ih (range _ hk _ hi c hc))⟩
  | frame ds xs t ih =>
    simp only [Ops.eval, Option.bind_eq_some_iff] at href ⊢
    obtain ⟨d, hd, x, hx, he⟩ := href
    refine ⟨d, hd, x, hx, ?_⟩
    split at he
    · rename_i hl
      rw [if_pos hl]
      exact ih (range _ _ hd hx hl) he
    · cases he
  | whileFuel bound q ds xs t e ht he =>
    simp only [Ops.eval, Option.bind_eq_some_iff] at href ⊢
    obtain ⟨k, hk, ⟨j, c⟩, hc, hr⟩ := href
    refine ⟨k, hk, (j, c), ?_, he ((range _ hk).2 _ _ hc) hr⟩
    have hh : I.testAt q ds xs = J.testAt q ds xs := by funext; simp [Interp.testAt, tests]
    simp only [hh]
    exact while_transfer (fun _ _ _ => ht) ((range _ hk).1) hc
  | note _ t ih => exact ih range href

end NLAlib.Ops.PrimitiveRange
