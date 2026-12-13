/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomatic
public import NLAlib.Ops.Logic.Allocation

/-!
# Rounded doubling in the automatic bisection schedule

The exponent search compares against the actual sequence of rounded powers. A geometric
lower bound supplies sufficient fuel, including when successive additions round downward.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.logBudget_writes_of_value`
  relates the counted doubling loop to its computed logarithm budget.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops

/-- The power stored after exactly this many iterations of the rounded doubling loop. -/
def doubled (M : Machine ℝ) : ℕ → ℝ
  | 0 => M.lit 1
  | j + 1 => M.add (doubled M j) (doubled M j)

/-- Growth bounds for the stored doubled powers, including rounding of the initial one. -/
theorem doubled_bounds {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (j : ℕ) :
    (1 - u) * (2 * (1 - u)) ^ j ≤ doubled M j ∧ doubled M j ≤ (1 + u) * (2 * (1 + u)) ^ j := by
  induction j with
  | zero =>
    have h := hM.lit 1
    simp only [id_eq, Rat.cast_one, abs_one, mul_one, abs_le] at h
    simp only [doubled, pow_zero, mul_one]
    constructor <;> linarith
  | succ j ih =>
    have hpos : 0 ≤ doubled M j := le_trans (by positivity) ih.1
    have h := hM.add (doubled M j) (doubled M j)
    change |M.add (doubled M j) (doubled M j) - (doubled M j + doubled M j)| ≤
      u * |doubled M j + doubled M j| at h
    rw [abs_of_nonneg (add_nonneg hpos hpos), abs_le] at h
    simp only [doubled, pow_succ]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ih.1 (show 0 ≤ 2 * (1 - u) by linarith)]
    · nlinarith [mul_le_mul_of_nonneg_right ih.2 (show 0 ≤ 2 * (1 + u) by linarith)]

variable {Op Tst : Type} [Has ScalarOp Op] [Has IndexOp Op] [Has CmpTst Tst]

open Classical in
/-- The actual Ops doubling search returns a covering power when the request lies below
the worst-case power at the last iteration. The stored index is the literal of the
first crossing. Both the initial literal and every subsequent doubling may round. -/
theorem ceilLogTwo_writes_first {M : Machine ℝ} {I : Interp Op Tst ℝ}
    (hS : IsScalar M I) (hC : IsCmp id I) (hI : IsIndexLit M I)
    {N : ℕ} {τ : Tape ℝ} {m : Mem ℝ} {x y e : ℕ × ℕ} {a : ℝ}
    (hx : m.store.get x.1 x.2 = some a) (hcap : ∃ k ≤ N, a ≤ doubled M k)
    (hy : y.2 < m.store.len y.1) (he : e.2 < m.store.len e.1)
    (hxy : Fp.Disj (Store.inBlock x.1 x.2 1) (Store.inBlock y.1 y.2 1))
    (hye : Fp.Disj (Store.inBlock y.1 y.2 1) (Store.inBlock e.1 e.2 1)) :
    Writes .total I τ ceilLogTwo (Env.frame [N] [x, y, e])
      (Store.inBlock y.1 y.2 1 ⊔ Store.inBlock e.1 e.2 1)
      (fun t => t.pos = m.pos ∧ ∃ j ≤ N,
        t.store.get y.1 y.2 = some (doubled M j) ∧ t.store.get e.1 e.2 = some (M.lit j) ∧
        a ≤ doubled M j ∧ (∀ k < j, doubled M k < a)) m := by
  let Y := Store.inBlock y.1 y.2 1
  let E := Store.inBlock e.1 e.2 1
  let Inv (i : ℕ) (t : Mem ℝ) : Prop :=
    t.pos = m.pos ∧ t.store.get y.1 y.2 = some (doubled M i) ∧
      (∀ k < i, doubled M k < a)
  unfold ceilLogTwo
  refine (writes_call_const (hS (.lit 1)) rfl trivial hy).seq_le le_sup_left ?_
  intro m₁ hfr₁ ⟨hp₁, hw₁⟩
  have hx₁ := hfr₁.keep (Store.readsOnly_get _ _ _) hxy.symm hx
  have h0 : Inv 0 m₁ := ⟨hp₁, hw₁, by simp⟩
  refine writes_whileFuel (N := N) rfl (fun _ => Y) (fun _ _ => le_rfl) E Inv _ h0 ?_ ?_
  · intro i hi t hfr ⟨hp, hw, hlower⟩
    have hxt := hfr.keep (Store.readsOnly_get _ _ _) hxy.symm hx₁
    have ht := hC.test_lt (d := []) hw hxt
    change Mode.total.Holds (I.test (Has.inj CmpTst.lt) [] [y, x] t) _
    rw [ht]
    apply Mode.holds_some
    by_cases hc : doubled M i < a
    · simp only [id_eq, hc, decide_true, if_true]
      have hy' : y.2 < t.store.len y.1 := by simpa only [hfr.len_eq, hfr₁.len_eq] using hy
      refine (writes_call_bin (hS .add) rfl rfl trivial hw hw rfl
        (fun _ => ⟨by simpa [Mem.Live] using Store.lt_length_of_get hw, hy'⟩)).mono le_rfl ?_
      intro t' _ ⟨hp', hout⟩
      refine ⟨hp'.trans hp, hout, ?_⟩
      intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
      · exact hlower _ hk
      · exact hc
    · simp only [id_eq, hc, decide_false]
      have het : e.2 < t.store.len e.1 := by simpa only [hfr.len_eq, hfr₁.len_eq] using he
      refine (writes_indexLit hI rfl rfl het).mono le_rfl ?_
      intro t' hfr' ⟨hp', hout⟩
      exact ⟨hp'.trans hp, i, hi.le, hfr'.keep (Store.readsOnly_get _ _ _) hye.symm hw, hout,
        le_of_not_gt hc, hlower⟩
  · intro t hfr ⟨hp, hw, hlower⟩
    have het : e.2 < t.store.len e.1 := by simpa only [hfr.len_eq, hfr₁.len_eq] using he
    refine (writes_indexLit hI rfl rfl het).mono le_rfl ?_
    intro t' hfr' ⟨hp', hout⟩
    obtain ⟨k, hle, covers⟩ := hcap
    have heq : k = N := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact False.elim ((not_lt_of_ge covers) (hlower k hlt))
      · exact heq
    exact ⟨hp'.trans hp, N, le_rfl, hfr'.keep (Store.readsOnly_get _ _ _) hye.symm hw, hout,
      heq ▸ covers, hlower⟩

/-- With $u≤1/4$, any target at most $2^k$ is covered within $2k+1$ doublings.
This bound tolerates downward errors in the initial literal and in every addition. -/
theorem doubling_fuel {u : ℝ} (hu : u ≤ 1 / 4) (k : ℕ) {fuel : ℕ} (hf : 2 * k + 1 ≤ fuel) :
    (2 : ℝ) ^ k ≤ (1 - u) * (2 * (1 - u)) ^ fuel := by
  have hg : (1 : ℝ) ≤ 2 * (1 - u) := by linarith
  have hsmall : (2 : ℝ) ^ k ≤ ((3 / 2 : ℝ) ^ 2) ^ k := by
    gcongr
    norm_num
  rw [← pow_mul] at hsmall
  have hp : 0 ≤ (3 / 2 : ℝ) ^ (2 * k) := by positivity
  calc
    (2 : ℝ) ^ k ≤ (3 / 2 : ℝ) ^ (2 * k) := hsmall
    _ ≤ (3 / 4 : ℝ) * (3 / 2 : ℝ) ^ (2 * k + 1) := by rw [pow_succ]; linarith
    _ ≤ (1 - u) * (2 * (1 - u)) ^ (2 * k + 1) := by gcongr <;> linarith
    _ ≤ (1 - u) * (2 * (1 - u)) ^ fuel :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg hf) (by linarith)

/-- Under a roundoff budget proportional to the iteration count, the returned covering
power is at most $2^{j+1}$. The safety margin in the stored logarithm covers this extra bit. -/
theorem doubled_le_next_power {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (hu : 0 ≤ u)
    (j : ℕ) (hsmall : ((j : ℝ) + 2) * u ≤ 1 / 4) :
    doubled M j ≤ (2 : ℝ) ^ (j + 1) := by
  have hju : 0 ≤ (j : ℝ) * u := by positivity
  have hu1 : u ≤ 1 := by nlinarith
  have hj : (↑(j + 1) : ℝ) * u ≤ 1 := by push_cast; nlinarith
  have hpow := one_add_pow_sub_one_le hu hj
  have hhalf : ((↑(j + 1) : ℝ) * u) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    gcongr
    push_cast
    nlinarith
  have htwo : (1 + u) ^ (j + 1) ≤ 2 := by push_cast at hpow hhalf; nlinarith
  calc
    doubled M j ≤ (1 + u) * (2 * (1 + u)) ^ j := (doubled_bounds hM hu hu1 j).2
    _ = (2 : ℝ) ^ j * (1 + u) ^ (j + 1) := by rw [mul_pow, pow_succ]; ring
    _ ≤ (2 : ℝ) ^ j * 2 := by gcongr
    _ = (2 : ℝ) ^ (j + 1) := (pow_succ _ _).symm

/-- The computed safety margin survives both rounded literals and the rounded addition. -/
theorem logBudget_margin {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (hu : 0 ≤ u)
    (j : ℕ) (hsmall : ((j : ℝ) + 2) * u ≤ 1 / 4) :
    (j : ℝ) + 1 ≤ M.add (M.lit j) (M.lit 2) := by
  have lit (k : ℕ) : (1 - u) * k ≤ M.lit k := by
    have h := (abs_le.mp (hM.lit k)).1
    simp only [Rat.cast_natCast, id_eq, Nat.abs_cast] at h
    linarith
  have hju : 0 ≤ (j : ℝ) * u := by positivity
  have hu1 : 0 ≤ 1 - u := by nlinarith
  have hj := lit j
  have htwo := lit 2
  norm_num at htwo
  have hsum : (1 - u) * ((j : ℝ) + 2) ≤ M.lit j + M.lit 2 := by nlinarith
  have hsum0 := le_trans (mul_nonneg hu1 (by positivity)) hsum
  have h := hM.add (M.lit j) (M.lit 2)
  simp only [id_eq, abs_of_nonneg hsum0, abs_le] at h
  have hmul := mul_le_mul_of_nonneg_left hsum hu1
  nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- Two input conversions and one addition can increase the exact budget by at most one. -/
theorem logBudget_upper {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (hu : 0 ≤ u)
    (j : ℕ) (hsmall : ((j : ℝ) + 2) * u ≤ 1 / 4) :
    M.add (M.lit j) (M.lit 2) ≤ (j : ℝ) + 3 := by
  have lit (k : ℕ) : |M.lit k - (k : ℝ)| ≤ u * k := by
    simpa only [id_eq, Rat.cast_natCast, Nat.abs_cast] using hM.lit k
  have hj := abs_le.mp (lit j)
  have htwo := abs_le.mp (lit 2)
  norm_num at htwo
  have hju : 0 ≤ (j : ℝ) * u := by positivity
  have hu1 : u ≤ 1 := by nlinarith
  have hsum0 : 0 ≤ M.lit j + M.lit 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h := hM.add (M.lit j) (M.lit 2)
  simp only [id_eq, abs_of_nonneg hsum0, abs_le] at h
  have hsum : M.lit j + M.lit 2 ≤ (j : ℝ) + 2 + 1 / 4 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsum hu]

/-- Execution of the complete schedule helper, including the exhaustion test and the
rounded addition of its safety margin. The result names the actual first crossing count. -/
theorem logBudget_writes_first {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) (hC : IsCmp id I) (hI : IsIndexLit M I)
    {N : ℕ} {τ : Tape ℝ} {m : Mem ℝ} {x z : ℕ × ℕ} {a : ℝ}
    (hx : m.store.get x.1 x.2 = some a) (hcap : ∃ k ≤ N, a ≤ doubled M k)
    (hz : z.2 < m.store.len z.1) :
    Writes .total I τ logBudget (Env.frame [N] [x, z]) (Store.inBlock z.1 z.2 1)
      (fun t => t.pos = m.pos ∧ ∃ j ≤ N,
        t.store.get z.1 z.2 = some (M.add (M.lit j) (M.lit 2)) ∧
        a ≤ doubled M j ∧ (∀ k < j, doubled M k < a)) m := by
  have hxl := Store.lt_length_of_get hx
  have hzl := Store.lt_length_of_lt_len hz
  change Writes .total I τ (Stmt.allocs [.const 1, .const 1] _) _ _ _ m
  apply writes_allocs_preserving_post (ns := [1, 1]) rfl
  · rintro s s' p hbelow ⟨hp, j, hj, word, cover, lower⟩
    exact ⟨hp, j, hj, hbelow.get_of hzl word, cover, lower⟩
  · intro store hlen lens below
    let y : ℕ × ℕ := (m.store.length, 0)
    let e : ℕ × ℕ := (m.store.length + 1, 0)
    let m₀ : Mem ℝ := ⟨store, m.pos⟩
    have hy : store.len y.1 = 1 := by simpa [y] using lens 0 (by decide)
    have he : store.len e.1 = 1 := by simpa [e] using lens 1 (by decide)
    have hxy : Fp.Disj (Store.inBlock x.1 x.2 1) (Store.inBlock y.1 y.2 1) :=
      Fp.disj_inBlock_of_ne (by dsimp [y]; omega)
    have hxe : Fp.Disj (Store.inBlock x.1 x.2 1) (Store.inBlock e.1 e.2 1) :=
      Fp.disj_inBlock_of_ne (by dsimp [e]; omega)
    have hye : Fp.Disj (Store.inBlock y.1 y.2 1) (Store.inBlock e.1 e.2 1) :=
      Fp.disj_inBlock_of_ne (by dsimp [y, e]; omega)
    have hx₀ := below.get_of hxl hx
    have search := ceilLogTwo_writes_first (m := m₀) (x := x) (y := y) (e := e)
      (τ := τ) hS hC hI hx₀ hcap (by change 0 < store.len y.1; rw [hy]; decide)
      (by change 0 < store.len e.1; rw [he]; decide) hxy hye
    refine search.frame_seq_le rfl rfl ?_ ?_ ?_
    · simp [Mem.Live, m₀, hlen, y, e]; omega
    · exact sup_le (Fp.inBlock_le_sup_above le_rfl) (Fp.inBlock_le_sup_above (by dsimp [e]; omega))
    · rintro t fr ⟨hp, j, hj, hpower, hindex, cover, lower⟩
      have hxt := fr.keep (Store.readsOnly_get _ _ _)
        (Fp.disj_sup_left.mpr ⟨hxy.symm, hxe.symm⟩) hx₀
      have htest := hC.test_lt (d := []) hpower hxt
      simp only [id_eq, not_lt_of_ge cover, decide_false] at htest
      apply writes_ite rfl rfl htest
      simp only [Bool.false_eq_true, if_false]
      have hy' : y.2 < t.store.len y.1 := by
        rw [fr.len_eq]; change 0 < store.len y.1; rw [hy]; decide
      refine (writes_call_const (hS (.lit 2)) rfl trivial hy').seq_le
        (Fp.inBlock_le_sup_above le_rfl) ?_
      rintro t' fr' ⟨hp', two⟩
      have idx := fr'.keep (Store.readsOnly_get _ _ _) hye hindex
      refine (writes_call_bin (hS .add) rfl rfl trivial idx two rfl ?_).mono le_sup_left ?_
      · intro _
        have hz' : z.2 < t'.store.len z.1 := by
          rw [fr'.len_eq, fr.len_eq]; exact (below z.1 hzl).1 ▸ hz
        refine ⟨?_, hz'⟩
        simp only [Mem.live_cons, Mem.live_nil, and_true]
        exact ⟨Store.lt_length_of_get idx, Store.lt_length_of_get two,
          Store.lt_length_of_lt_len hz'⟩
      · rintro out _ ⟨hpos, hword⟩
        exact ⟨hpos.trans (hp'.trans hp), j, hj, hword, cover, lower⟩

open Classical in
/-- Functional value of the checked helper. The first rounded power reaching the target
determines the literal count, which is added to the literal two in machine arithmetic. -/
noncomputable def logValue (M : Machine ℝ) (fuel : ℕ) (x : ℝ) : Option ℝ :=
  if h : ∃ j ≤ fuel, x ≤ doubled M j then some (M.add (M.lit (Nat.find h)) (M.lit 2)) else none

/-- The counted instruction sequence realizes the functional value at the caller's address. -/
theorem logBudget_writes_of_value {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) (hC : IsCmp id I) (hI : IsIndexLit M I)
    {N : ℕ} {τ : Tape ℝ} {m : Mem ℝ} {x z : ℕ × ℕ} {a v : ℝ}
    (hx : m.store.get x.1 x.2 = some a) (hval : logValue M N a = some v)
    (hz : z.2 < m.store.len z.1) :
    Writes .total I τ logBudget (Env.frame [N] [x, z]) (Store.inBlock z.1 z.2 1)
      (fun t => t.pos = m.pos ∧ t.store.get z.1 z.2 = some v) m := by
  classical
  unfold logValue at hval
  split_ifs at hval with h
  · refine (logBudget_writes_first hS hC hI hx h hz).mono le_rfl ?_
    rintro t _ ⟨hp, j, hj, word, cov, prev⟩
    have hle := Nat.find_min' h (show j ≤ N ∧ a ≤ doubled M j from ⟨hj, cov⟩)
    have heq : Nat.find h = j := by
      rcases lt_or_eq_of_le hle with hl | he
      · exact False.elim ((not_lt_of_ge (Nat.find_spec h).2) (prev _ hl))
      · exact he
    rw [heq] at hval
    exact ⟨hp, word.trans hval⟩

/-- The value used by the functional schedule trace exists under a target-dependent
precision and fuel bound. Its exponent brackets the target even after rounding. -/
theorem logValue_bounds {M : Machine ℝ} {N k : ℕ} {u a : ℝ}
    (hM : StdModel u id M) (hu : 0 ≤ u) (hf : 2 * k + 1 ≤ N)
    (hprec : (2 * (k : ℝ) + 3) * u ≤ 1 / 4) (hcap : a ≤ 2 ^ k) :
    ∃ j ≤ 2 * k + 1, ∃ b, logValue M N a = some b ∧ a ≤ (2 : ℝ) ^ (j + 1) ∧
      (j : ℝ) + 1 ≤ b ∧ b ≤ (j : ℝ) + 3 := by
  classical
  have hku : 0 ≤ (k : ℝ) * u := by positivity
  have hu4 : u ≤ 1 / 4 := by nlinarith
  have hu1 : u ≤ 1 := by linarith
  have hcover := (hcap.trans (doubling_fuel hu4 k le_rfl)).trans
    (doubled_bounds hM hu hu1 (2 * k + 1)).1
  have h : ∃ j ≤ N, a ≤ doubled M j := ⟨_, hf, hcover⟩
  let j := Nat.find h
  have hj : j ≤ 2 * k + 1 := Nat.find_min' h ⟨hf, hcover⟩
  have hj' : (j : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hj
  have hsmall : ((j : ℝ) + 2) * u ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (by linarith) hu).trans hprec
  exact ⟨j, hj, _, dif_pos h, (Nat.find_spec h).2.trans (doubled_le_next_power hM hu j hsmall),
    logBudget_margin hM hu j hsmall, logBudget_upper hM hu j hsmall⟩

/-- A sufficient doubling count and a two-sided bound on the word returned by the
whole logarithm estimate. Assumptions use a bound on the target and unit roundoff.
In particular the guard succeeds before the schedule continues. -/
theorem logBudget_writes_of_le_pow {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) (hC : IsCmp id I) (hI : IsIndexLit M I)
    {N k : ℕ} {u : ℝ} (hM : StdModel u id M) (hu : 0 ≤ u) (hf : 2 * k + 1 ≤ N)
    (hprec : (2 * (k : ℝ) + 3) * u ≤ 1 / 4)
    {τ : Tape ℝ} {m : Mem ℝ} {x z : ℕ × ℕ} {a : ℝ}
    (hx : m.store.get x.1 x.2 = some a) (hcap : a ≤ 2 ^ k) (hz : z.2 < m.store.len z.1) :
    Writes .total I τ logBudget (Env.frame [N] [x, z]) (Store.inBlock z.1 z.2 1)
      (fun t => t.pos = m.pos ∧ ∃ j ≤ 2 * k + 1, ∃ b,
        t.store.get z.1 z.2 = some b ∧ a ≤ (2 : ℝ) ^ (j + 1) ∧
        (j : ℝ) + 1 ≤ b ∧ b ≤ (j : ℝ) + 3) m := by
  obtain ⟨j, hj, b, hv, bounds⟩ := logValue_bounds hM hu hf hprec hcap
  refine (logBudget_writes_of_value hS hC hI hx hv hz).mono le_rfl ?_
  rintro t _ ⟨hp, hw⟩
  exact ⟨hp, j, hj, b, hw, bounds⟩

end NLAlib.SpectralBisection.RelativeAutomatic
