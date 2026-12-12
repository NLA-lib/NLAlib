/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticRequest

/-!
# Machine-independent enclosure of Shah's request arithmetic

Endpoint computations use real arithmetic. Each row of the schedule propagates lower and
upper bounds for every scalar machine with the stated unit roundoff. A bounded doubling
search compares both extreme power sequences with the endpoint targets.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.Request.enclose_sound`
  encloses each realized request word under relative arithmetic.
-/
@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic.Request
open Ops

/-- Lower and upper bounds on one rounded real scalar. -/
structure Interval where
  /-- Lower endpoint. -/
  lo : ℝ
  /-- Upper endpoint. -/
  hi : ℝ

/-- Membership in the closed interval. -/
def Interval.Has (s : Interval) (x : ℝ) : Prop := s.lo ≤ x ∧ x ≤ s.hi

/-- The interval containing exactly its argument. -/
def point (x : ℝ) : Interval := ⟨x,x⟩

/-- The real interval enlarged by one relative rounding error. -/
noncomputable def Interval.rounded (s : Interval) (u : ℝ) : Interval :=
  let e := u * max |s.lo| |s.hi|
  ⟨s.lo - e, s.hi + e⟩

private theorem rounded_has {s : Interval} {u x y : ℝ} (hu : 0 ≤ u) (hx : s.Has x)
    (err : |y - x| ≤ u * |x|) : (s.rounded u).Has y := by
  have cap : |x| ≤ max |s.lo| |s.hi| := abs_le.mpr
    ⟨by linarith [hx.1, neg_le_abs s.lo, le_max_left |s.lo| |s.hi|],
     by linarith [hx.2, le_abs_self s.hi, le_max_right |s.lo| |s.hi|]⟩
  have e := mul_le_mul_of_nonneg_left cap hu
  rw [abs_le] at err
  exact ⟨by dsimp [Interval.rounded]; linarith [hx.1],
    by dsimp [Interval.rounded]; linarith [hx.2]⟩

/-- Addition of endpoint intervals. -/
noncomputable def Interval.plus (s t : Interval) : Interval := ⟨s.lo+t.lo,s.hi+t.hi⟩

private theorem plus_has {s t : Interval} {x y : ℝ} (hx : s.Has x) (hy : t.Has y) :
    (s.plus t).Has (x+y) := ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- Subtraction of endpoint intervals. -/
noncomputable def Interval.minus (s t : Interval) : Interval := ⟨s.lo-t.hi,s.hi-t.lo⟩

/-- All products, quotients and square roots in this schedule have nonnegative operands.
Requiring their endpoint intervals to certify these domains simplifies the endpoint formulas. -/
noncomputable def Interval.times (s t : Interval) : Option Interval :=
  if 0 ≤ s.lo ∧ 0 ≤ t.lo then some ⟨s.lo*t.lo,s.hi*t.hi⟩ else none

/-- Division by an interval with strictly positive lower endpoint. -/
noncomputable def Interval.over (s t : Interval) : Option Interval :=
  if 0 ≤ s.lo ∧ 0 < t.lo then some ⟨s.lo/t.hi,s.hi/t.lo⟩ else none

/-- Square root of a nonnegative interval. -/
noncomputable def Interval.root (s : Interval) : Option Interval :=
  if 0 ≤ s.lo then some ⟨√s.lo,√s.hi⟩ else none

/-- The endpoint register file. -/
abbrev Boxes := Reg → Option Interval

/-- The bounded search can succeed as soon as the upper rounded power reaches the lower
input endpoint, and must succeed by the time the lower power reaches the upper endpoint. -/
noncomputable def logInterval (u : ℝ) (fuel : ℕ) (s : Interval) : Option Interval := by
  classical
  exact if upper : ∃ j ≤ fuel, s.hi ≤ (1-u) * (2*(1-u))^j then
    if lower : ∃ j ≤ fuel, s.lo ≤ (1+u) * (2*(1+u))^j then
      some ((((⟨(Nat.find lower : ℝ), (Nat.find upper : ℝ)⟩ : Interval).rounded u).plus
        ((point 2).rounded u)).rounded u)
    else none
  else none

private theorem logInterval_sound {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) {N : ℕ} {s t : Interval} {x : ℝ} (hx : s.Has x)
    (check : logInterval u N s = some t) : ∃ y, logValue M N x = some y ∧ t.Has y := by
  classical
  unfold logInterval at check
  split at check <;> rename_i upper
  · split at check <;> rename_i lower
    · obtain rfl := Option.some.inj check
      have reach : ∃ j ≤ N, x ≤ doubled M j :=
        ⟨Nat.find upper, (Nat.find_spec upper).1,
          (hx.2.trans (Nat.find_spec upper).2).trans (doubled_bounds hM hu hu1 _).1⟩
      have lo : Nat.find lower ≤ Nat.find reach := Nat.find_min' lower
        ⟨(Nat.find_spec reach).1,
          (hx.1.trans (Nat.find_spec reach).2).trans (doubled_bounds hM hu hu1 _).2⟩
      have hi : Nat.find reach ≤ Nat.find upper := Nat.find_min' reach
        ⟨(Nat.find_spec upper).1,
          (hx.2.trans (Nat.find_spec upper).2).trans (doubled_bounds hM hu hu1 _).1⟩
      refine ⟨_, dif_pos reach, rounded_has hu (plus_has (rounded_has hu ?_ (hM.lit _))
        (rounded_has hu ?_ (hM.lit _))) (hM.add _ _)⟩
      · constructor <;> push_cast <;> exact_mod_cast ‹_›
      · constructor <;> norm_num [point]
    · contradiction
  · contradiction

/-- Enclose the output of an expression with independent worst-case scalar roundings.
The radius literal one is exact by the same small-integer convention as the inner routine. -/
noncomputable def Expr.box (u : ℝ) (fuel : ℕ) (b : Boxes) : Expr → Option Interval
  | .lit q => some (if q = 1 then point 1 else (point q).rounded u)
  | .sqrt r => do return (← (← b r).root).rounded u
  | .log r => (b r).bind (logInterval u fuel)
  | .minimum r t => do
    let x ← b r
    let y ← b t
    return ⟨min x.lo y.lo, min x.hi y.hi⟩
  | .add r t => do return ((← b r).plus (← b t)).rounded u
  | .sub r t => do return ((← b r).minus (← b t)).rounded u
  | .mul r t => do return (← (← b r).times (← b t)).rounded u
  | .div r t => do return (← (← b r).over (← b t)).rounded u

/-- Every initialized endpoint register contains its corresponding word. -/
def Contains (b : Boxes) (w : Words) : Prop :=
  ∀ r s, b r = some s → ∃ x, w r = some x ∧ s.Has x

private theorem box_sound {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hone : M.lit 1 = 1) {N : ℕ} {b : Boxes} {w : Words}
    (env : Contains b w) {e : Expr} {t : Interval} (check : e.box u N b = some t) :
    ∃ y, e.value M N w = some y ∧ t.Has y := by
  cases e with
  | lit q =>
    obtain rfl := Option.some.inj check
    by_cases h : q = 1
    · subst q
      exact ⟨_,rfl,by simp [hone,point,Interval.Has]⟩
    · simp only [h, if_false]
      exact ⟨_,rfl,rounded_has hu ⟨le_rfl,le_rfl⟩ (hM.lit q)⟩
  | log r =>
    obtain ⟨s, hr, ht⟩ := Option.bind_eq_some_iff.mp check
    obtain ⟨x,hw,hx⟩ := env r s hr
    simpa only [Expr.value,hw,Option.bind_some] using logInterval_sound hM hu hu1 hx ht
  | sqrt r =>
    obtain ⟨s, hr, ht⟩ := Option.bind_eq_some_iff.mp check
    obtain ⟨v,hv, he⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨x,hw,hx⟩ := env r s hr
    unfold Interval.root at hv
    split at hv <;> try contradiction
    rename_i h
    obtain rfl := Option.some.inj hv
    obtain rfl := Option.some.inj he
    exact ⟨M.sqrt x,by simp [Expr.value,hw],rounded_has hu
      ⟨Real.sqrt_le_sqrt hx.1,Real.sqrt_le_sqrt hx.2⟩
      (by simpa only [id_eq, abs_of_nonneg (Real.sqrt_nonneg x)] using hM.sqrt x (h.trans hx.1))⟩
  | minimum r s =>
      obtain ⟨a,ha,check⟩ := Option.bind_eq_some_iff.mp check
      obtain ⟨b,hb,check⟩ := Option.bind_eq_some_iff.mp check
      obtain ⟨x,hw,hx⟩ := env r a ha
      obtain ⟨y,hy,hyb⟩ := env s b hb
      simp only [Expr.value,hw,hy]
      obtain rfl := Option.some.inj check
      exact ⟨_,rfl,min_le_min hx.1 hyb.1,min_le_min hx.2 hyb.2⟩
  | add r s =>
      obtain ⟨a,ha,check⟩ := Option.bind_eq_some_iff.mp check
      obtain ⟨b,hb,check⟩ := Option.bind_eq_some_iff.mp check
      obtain ⟨x,hw,hx⟩ := env r a ha
      obtain ⟨y,hy,hyb⟩ := env s b hb
      simp only [Expr.value,hw,hy]
      obtain rfl := Option.some.inj check
      exact ⟨_,rfl,rounded_has hu (plus_has hx hyb) (hM.add x y)⟩
  | sub r s =>
      obtain ⟨a,ha,check⟩ := Option.bind_eq_some_iff.mp check
      obtain ⟨b,hb,check⟩ := Option.bind_eq_some_iff.mp check
      obtain ⟨x,hw,hx⟩ := env r a ha
      obtain ⟨y,hy,hyb⟩ := env s b hb
      simp only [Expr.value,hw,hy]
      obtain rfl := Option.some.inj check
      exact ⟨_,rfl,rounded_has hu ⟨sub_le_sub hx.1 hyb.2,sub_le_sub hx.2 hyb.1⟩ (hM.sub x y)⟩
  | mul r s =>
      obtain ⟨a,ha,check⟩ := Option.bind_eq_some_iff.mp check
      obtain ⟨b,hb,check⟩ := Option.bind_eq_some_iff.mp check
      obtain ⟨x,hw,hx⟩ := env r a ha
      obtain ⟨y,hy,hyb⟩ := env s b hb
      simp only [Expr.value,hw,hy]
      obtain ⟨v,hv,hc⟩ := Option.bind_eq_some_iff.mp check
      obtain rfl := Option.some.inj hc
      unfold Interval.times at hv
      split at hv <;> try contradiction
      rename_i h
      obtain rfl := Option.some.inj hv
      exact ⟨_,rfl,rounded_has hu ⟨mul_le_mul hx.1 hyb.1 h.2 (h.1.trans hx.1),
        mul_le_mul hx.2 hyb.2 (h.2.trans hyb.1) ((h.1.trans hx.1).trans hx.2)⟩ (hM.mul _ _)⟩
  | div r s =>
      obtain ⟨a,ha,check⟩ := Option.bind_eq_some_iff.mp check
      obtain ⟨b,hb,check⟩ := Option.bind_eq_some_iff.mp check
      obtain ⟨x,hw,hx⟩ := env r a ha
      obtain ⟨y,hy,hyb⟩ := env s b hb
      simp only [Expr.value,hw,hy]
      obtain ⟨v,hv,hc⟩ := Option.bind_eq_some_iff.mp check
      obtain rfl := Option.some.inj hc
      unfold Interval.over at hv
      split at hv <;> try contradiction
      rename_i h
      obtain rfl := Option.some.inj hv
      have hpos := h.2.trans_le hyb.1
      exact ⟨_,rfl,rounded_has hu ⟨div_le_div₀ (h.1.trans hx.1) hx.1 hpos hyb.2,
        div_le_div₀ ((h.1.trans hx.1).trans hx.2) hx.2 h.2 hyb.1⟩ (hM.div x y hpos.ne')⟩

/-- Evaluate the endpoint recurrence along a list of request rows. -/
noncomputable def encloseRows (u : ℝ) (fuel : ℕ) : List Row → Boxes → Option Boxes
  | [], b => some b
  | r :: rs, b => do
    let t ← r.expr.box u fuel b
    encloseRows u fuel rs (Function.update b r.dest (some t))

private theorem encloseRows_sound {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hone : M.lit 1 = 1) {N : ℕ} (xs : List Row)
    {b out : Boxes} {w : Words} (current : Contains b w) (check : encloseRows u N xs b = some out) :
    ∃ w', evalRows M N xs w = some w' ∧ Contains out w' := by
  induction xs generalizing b w with
  | nil => obtain rfl := Option.some.inj check; exact ⟨w,rfl,current⟩
  | cons r rs ih =>
    obtain ⟨s,hs,next⟩ := Option.bind_eq_some_iff.mp check
    obtain ⟨v,hv,mem⟩ := box_sound hM hu hu1 hone current hs
    have env : Contains (Function.update b r.dest (some s))
        (Function.update w r.dest (some v)) := by
      intro i t h
      by_cases same : i = r.dest
      · subst i
        simp only [Function.update_self, Option.some.injEq] at h
        exact ⟨v,Function.update_self ..,h ▸ mem⟩
      · simp only [Function.update_of_ne same] at h ⊢
        exact current i t h
    simpa only [evalRows,hv,Option.bind_eq_bind,Option.bind_some] using ih env next

/-- The initial dimension and both input words are exact inputs to the enclosure. -/
def initBoxes (n : ℕ) (δ p : ℝ) : Boxes
  | .delta => some (point δ) | .prob => some (point p)
  | .tmp i => if i.val = 0 then some (point n) else none
  | _ => none

/-- The schedule's endpoint register file depends solely on the public request and roundoff. -/
noncomputable def enclose (n a b : ℕ) (δ p u : ℝ) : Option Boxes :=
  encloseRows u (32*(n+a+b+16)) rows (initBoxes n δ p)

/-- The realized scalar words of every admitted machine lie in the computed endpoint intervals. -/
theorem enclose_sound {M : Machine ℝ} {u δ p : ℝ} (hM : StdModel u id M) (hu : 0 ≤ u)
    (hu1 : u ≤ 1) {n a b : ℕ} (lit : IsExactNatLit id M (max n 4)) {out : Boxes}
    (check : enclose n a b δ p u = some out) :
    ∃ w, compute M n a b δ p = some w ∧ Contains out w := by
  have one : M.lit 1 = 1 := by simpa using lit 1 (by omega)
  have order : M.lit n = n := by simpa using lit n (by omega)
  refine encloseRows_sound hM hu hu1 one rows ?_ check
  intro r t hr
  cases r with
  | tmp i =>
    by_cases hi : i.val = 0
    · simp only [initBoxes, hi, ↓reduceIte, Option.some.injEq] at hr
      subst t
      exact ⟨(n : ℝ),by simp [initial,hi,order],le_rfl,le_rfl⟩
    · simp [initBoxes,hi] at hr
  | delta | prob => obtain rfl := Option.some.inj hr; exact ⟨_,rfl,le_rfl,le_rfl⟩
  | _ => contradiction

end NLAlib.SpectralBisection.RelativeAutomatic.Request
