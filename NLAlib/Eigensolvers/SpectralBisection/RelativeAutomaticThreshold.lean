/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticCapacity
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticSteps

/-!
# Bounds for the stored sign threshold in the automatic relative-error program

The upper bound compares the computed threshold with Shah's admissible threshold at
the integer depth read by the bisection routine. The lower bound limits the doubling
fuel needed to select its Newton–Schulz iteration count.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.thresholdWord_upper`
  bounds the stored threshold in relative arithmetic.
-/
@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops

private theorem rel_mul {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (x y : ℝ) :
    |M.mul x y - (x * y)| ≤ u * |x * y| := hM.mul x y

private theorem rel_add {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (x y : ℝ) :
    |M.add x y - (x + y)| ≤ u * |x + y| := hM.add x y

private theorem rel_sub {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (x y : ℝ) :
    |M.sub x y - (x - y)| ≤ u * |x - y| := hM.sub x y

private theorem rel_div {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (x y : ℝ) (hy : y ≠ 0) :
    |M.div x y - (x / y)| ≤ u * |x / y| := hM.div x y hy

/-- Dimension factor in the threshold denominator. -/
noncomputable def thresholdDimension (M : Machine ℝ) (n : ℕ) (l : ℝ) : ℝ :=
  M.sqrt (M.mul (M.mul (M.lit n) (min (M.lit n) (M.add l (M.lit 1))))
    (min (M.lit n) (M.lit 3)))

/-- Sum of the dimension and logarithmic factors in the threshold denominator. -/
noncomputable def thresholdSum (M : Machine ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  M.add (M.mul (M.mul (M.lit 2) (M.sqrt (M.lit 2))) (M.sqrt (M.lit n))) (M.sqrt v)

/-- Denominator in the rounded threshold computation. -/
noncomputable def thresholdDen (M : Machine ℝ) (n : ℕ) (l v : ℝ) : ℝ :=
  M.mul (M.mul (M.mul (M.mul (M.lit 52) (M.mul l l))
    (M.sub (M.mul (M.lit 2) l) (M.lit 1))) (thresholdDimension M n l)) (thresholdSum M n v)

/-- Stored threshold as a function of the actual rounded depth and logarithm words. -/
noncomputable def thresholdWord (M : Machine ℝ) (n : ℕ) (l ε p v : ℝ) : ℝ :=
  let d := M.sub l (M.lit 1)
  M.mul (M.lit (3 / 4)) (M.div (M.mul (M.mul (M.mul d d) ε) (M.sqrt p))
    (thresholdDen M n l v))

private theorem below_sqrt {M : Machine ℝ} {u x : ℝ} {k : ℕ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 4) (h : Below k x) : Below ((k+1)/2 + 1) (M.sqrt x) := by
  have r := relative_interval (x := √x) (z := M.sqrt x)
    (by simpa only [id_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hM.sqrt x h.1)
    (Real.sqrt_nonneg _) hu
  have exponent : k ≤ (k+1)/2 * 2 := by omega
  have sq := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) exponent
  rw [pow_mul] at sq
  have hroot := Real.sqrt_le_iff.mpr ⟨by positivity, h.2.trans sq⟩
  exact ⟨le_trans (by positivity) r.1, by rw [pow_succ]; linarith [r.2]⟩

private theorem below_add {M : Machine ℝ} {u x y : ℝ} {i j : ℕ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 4) (hx : Below i x) (hy : Below j y) : Below (max i j + 2) (M.add x y) := by
  have r := relative_interval (rel_add hM x y) (add_nonneg hx.1 hy.1) hu
  have X := hx.2.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_left i j))
  have Y := hy.2.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_right i j))
  exact ⟨le_trans (div_nonneg (add_nonneg hx.1 hy.1) (by norm_num)) r.1,
    by rw [pow_add]; norm_num; linarith [r.2]⟩

/-- Dyadic exponent covering the order, the depth word and the shift logarithm. -/
def orderBits (n a b : ℕ) : ℕ := Nat.clog 2 (2*n + a + b + 64)

/-- A lower bound of two to the negative of this exponent suffices for the stored threshold. -/
def thresholdBits (n a b : ℕ) : ℕ := a + (b+1)/2 + 6 * orderBits n a b + 60

/-- The threshold denominator is polynomial in the order and the two request bit counts. -/
theorem thresholdDen_below {M : Machine ℝ} {u l v : ℝ} {n a b : ℕ}
    (hM : StdModel u id M) (hu : u ≤ 1 / 4) (hl : 6 ≤ l) (hl' : l ≤ (n : ℝ) + a + 33)
    (hv : 1 ≤ v) (hv' : v ≤ 2 * (n : ℝ) + b + 18) :
    Below (5 * orderBits n a b + 31) (thresholdDen M n l v) := by
  let q : ℕ := orderBits n a b
  have env : (2:ℝ)*n+a+b+64 ≤ 2^q := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2*n+a+b+64)
  have litN := lit_interval hM hu n (by positivity)
  push_cast at litN
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  have ha0 := Nat.cast_nonneg (α := ℝ) a
  have hb0 := Nat.cast_nonneg (α := ℝ) b
  have N : Below (q+1) (M.lit n) := by
    refine ⟨(by linarith only [hn0,litN.1]), ?_⟩
    rw [pow_succ]; linarith [litN.2, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have L : Below q l := ⟨by linarith, by linarith only [hl',env,hn0,hb0]⟩
  have V : Below q v := ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) a]⟩
  have one := lit_interval hM hu 1 (by norm_num)
  have two := lit_interval hM hu 2 (by norm_num)
  have three := lit_interval hM hu 3 (by norm_num)
  have fifty := lit_interval hM hu 52 (by norm_num)
  norm_num at one two three fifty
  have C2 : Below 2 (M.lit 2) := ⟨by linarith, by norm_num; linarith⟩
  have C52 : Below 7 (M.lit 52) := ⟨by linarith, by norm_num; linarith⟩
  have A := relative_interval (rel_add hM l (M.lit 1)) (show 0 ≤ l + M.lit 1 by linarith) hu
  have P : Below (q + 1) (min (M.lit n) (M.add l (M.lit 1))) :=
    ⟨le_min N.1 (by linarith [A.1]), (min_le_left _ _).trans N.2⟩
  have Q : Below 3 (min (M.lit n) (M.lit 3)) :=
    ⟨le_min N.1 (by linarith), (min_le_right _ _).trans (by norm_num; linarith)⟩
  have dim := below_sqrt hM hu (below_mul hM hu (below_mul hM hu N P) Q)
  have S := below_add hM hu (below_mul hM hu (below_mul hM hu C2 (below_sqrt hM hu C2))
    (below_sqrt hM hu N)) (below_sqrt hM hu V)
  have twice := below_mul hM hu C2 L
  have r := relative_interval (rel_mul hM (M.lit 2) l) (mul_nonneg C2.1 L.1) hu
  have extra := mul_nonneg (show 0 ≤ M.lit 2 - 1 by linarith) L.1
  have subt := relative_interval (rel_sub hM (M.mul (M.lit 2) l) (M.lit 1))
    (show 0 ≤ M.mul (M.lit 2) l - M.lit 1 by nlinarith [r.1]) hu
  have Z : Below (2 + q + 1 + 1) (M.sub (M.mul (M.lit 2) l) (M.lit 1)) :=
    ⟨by nlinarith [subt.1, r.1, mul_nonneg (show 0 ≤ M.lit 2 - 1 by linarith) L.1],
     by rw [pow_succ]; linarith [subt.2, twice.2]⟩
  have den := below_mul hM hu (below_mul hM hu (below_mul hM hu
    (below_mul hM hu C52 (below_mul hM hu L L)) Z) dim) S
  refine ⟨den.1, den.2.trans (pow_le_pow_right₀ one_le_two ?_)⟩
  change _ ≤ 5*q+31
  omega

private theorem rounded_pos {u x y : ℝ} (h : |y - x| ≤ u * |x|) (hx : 0 < x) (hu : u ≤ 1 / 4) :
    0 < y := lt_of_lt_of_le (by positivity) (relative_interval h hx.le hu).1

/-- The threshold denominator is strictly positive for positive order and a successful log. -/
theorem thresholdDen_pos {M : Machine ℝ} {u l v : ℝ} {n : ℕ}
    (hM : StdModel u id M) (hu : u ≤ 1 / 4) (hn : 0 < n) (hl : 6 ≤ l) (hv : 0 < v) :
    0 < thresholdDen M n l v := by
  have lit (q : ℚ) (hq : 0 < q) : 0 < M.lit q :=
    rounded_pos (hM.lit q) (by exact_mod_cast hq) hu
  have mul (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < M.mul x y :=
    rounded_pos (rel_mul hM x y) (mul_pos hx hy) hu
  have add (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < M.add x y :=
    rounded_pos (rel_add hM x y) (add_pos hx hy) hu
  have sqrtp (x : ℝ) (hx : 0 < x) : 0 < M.sqrt x :=
    rounded_pos (x := √x) (y := M.sqrt x) (by
      simpa only [id_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hM.sqrt x hx.le)
      (Real.sqrt_pos.mpr hx) hu
  have ord := lit n (by exact_mod_cast hn)
  have lpos : 0 < l := by linarith
  have one := lit_interval hM hu 1 (by norm_num)
  have two := lit_interval hM hu 2 (by norm_num)
  norm_num at one two
  have r := relative_interval (rel_mul hM (M.lit 2) l) (mul_nonneg (by linarith) lpos.le) hu
  have extra := mul_nonneg (show 0 ≤ M.lit 2 - 1 by linarith) lpos.le
  have subp := rounded_pos (rel_sub hM (M.mul (M.lit 2) l) (M.lit 1))
    (show 0 < M.mul (M.lit 2) l - M.lit 1 by nlinarith [r.1]) hu
  unfold thresholdDen thresholdDimension thresholdSum
  repeat' first
    | assumption | apply mul | apply sqrtp | apply add | apply lt_min | apply lit | norm_num

/-- Positive lower bound on the stored tolerance, in input parameters only. -/
theorem toleranceWord_lower {M : Machine ℝ} {u δ : ℝ} {a n e : ℕ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 4) (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) (heOrder : n + 1 ≤ 2 ^ e) :
    ((2 : ℝ) ^ (a + e + 21))⁻¹ ≤ toleranceWord M n δ := by
  obtain ⟨he, _, h⟩ := toleranceWord_bounds_of_order hM hu hδ heOrder
  have one := lit_interval hM hu 1 (by norm_num)
  norm_num at one
  have R := (relative_interval (rel_div hM (M.lit 1) _ he.ne')
    (div_nonneg (by linarith) he.le) hu).1.trans h
  refine (inv_le_iff_one_le_mul₀ (by positivity : 0 < (2 : ℝ) ^ (a + e + 21))).mpr ?_
  rw [show a + e + 21=a + e + 19 + 2 by omega, pow_add]
  have H : M.lit 1 / toleranceWord M n δ ≤ 2 ^ (a + e + 19) * 2 := by linarith
  have := (div_le_iff₀ he).mp H
  norm_num
  nlinarith

/-- The stored threshold has a dyadic lower bound sufficient for both downstream searches. -/
theorem thresholdWord_lower {M : Machine ℝ} {u l v δ p : ℝ} {n a b : ℕ}
    (hM : StdModel u id M) (hu : u ≤ 1 / 4) (hn : 0 < n)
    (hl : 6 ≤ l) (hl' : l ≤ (n : ℝ) + a + 33) (hv : 1 ≤ v) (hv' : v ≤ 2 * (n : ℝ) + b + 18)
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) :
    ((2 : ℝ) ^ (thresholdBits n a b))⁻¹ ≤ thresholdWord M n l (toleranceWord M n δ) p v := by
  let ε := toleranceWord M n δ
  let D := thresholdDen M n l v
  let d := M.sub l (M.lit 1)
  have e0 : 0 < ε := (toleranceWord_bounds hM hu hδ).1
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have D0 : 0 < D := thresholdDen_pos hM hu hn hl (by linarith)
  have DH : D ≤ (2 : ℝ) ^ (5 * orderBits n a b + 31) := (thresholdDen_below hM hu hl hl' hv hv').2
  have C := lit_interval hM hu (3 / 4) (by norm_num)
  have one := lit_interval hM hu 1 (by norm_num)
  norm_num at C one
  have d1 : 1 ≤ d := by
    have H := relative_interval (rel_sub hM l (M.lit 1)) (show 0 ≤ l - M.lit 1 by linarith) hu
    dsimp [d]; linarith [H.1]
  have d2 := (relative_interval (rel_mul hM d d) (mul_nonneg (by linarith) (by linarith)) hu).1
  have d2' : 1 / 2 ≤ M.mul d d := by nlinarith [mul_nonneg (sub_nonneg.mpr d1) (sub_nonneg.mpr d1)]
  have d3 := (relative_interval (rel_mul hM (M.mul d d) ε) (mul_nonneg (by linarith) e0.le) hu).1
  have d3' : ε / 4 ≤ M.mul (M.mul d d) ε := by nlinarith [mul_le_mul_of_nonneg_right d2' e0.le]
  have S := (relative_interval (x := √p) (z := M.sqrt p)
    (by simpa only [id_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hM.sqrt p p0.le)
    (Real.sqrt_nonneg _) hu).1
  have expBound : b ≤ (b+1)/2 * 2 := by omega
  have shift := inv_anti₀ (by positivity : 0 < (2:ℝ)^b)
    (pow_le_pow_right₀ one_le_two expBound)
  rw [pow_mul, ← inv_pow] at shift
  have root : ((2:ℝ)^((b+1)/2))⁻¹ ≤ √p :=
    (Real.le_sqrt (by positivity) p0.le).mpr (shift.trans hp)
  have rp := Real.sqrt_pos.mpr p0
  let num := M.mul (M.mul (M.mul d d) ε) (M.sqrt p)
  have nd := (relative_interval (rel_mul hM (M.mul (M.mul d d) ε) (M.sqrt p))
    (mul_nonneg (by linarith) (by linarith)) hu).1
  have n' : ε * √p / 16 ≤ num := by
    dsimp [num]
    nlinarith [mul_le_mul d3' S (by positivity) (by linarith)]
  have n0 : 0 < num := lt_of_lt_of_le (by positivity) n'
  have r := (relative_interval (rel_div hM num D D0.ne') (div_nonneg n0.le D0.le) hu).1
  have rr : 0 ≤ M.div num D := le_trans (by positivity) r
  have β := (relative_interval (rel_mul hM (M.lit (3 / 4)) (M.div num D))
    (mul_nonneg (by linarith) rr) hu).1
  have β' : ε * √p / (256 * D) ≤ thresholdWord M n l ε p v := by
    change _ ≤ M.mul (M.lit (3 / 4)) (M.div num D)
    have R : num / D ≤ 2 * M.div num D := by linarith
    have R' := (div_le_iff₀ D0).mp R
    have B : M.div num D ≤ 8 * M.mul (M.lit (3 / 4)) (M.div num D) := by
      nlinarith [mul_le_mul_of_nonneg_right C.1 rr]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right B D0.le]
  apply le_trans _ β'
  apply (le_div_iff₀ (by positivity)).mpr
  have order : n+1 ≤ 2^(orderBits n a b) :=
    le_trans (by omega : n+1 ≤ 2*n+a+b+64) (Nat.le_pow_clog (by decide) _)
  have e := toleranceWord_lower hM hu hδ order
  apply le_trans _ (mul_le_mul e root (by positivity) e0.le)
  calc
    _ ≤ ((2 : ℝ) ^ (thresholdBits n a b))⁻¹ * (256 * (2 : ℝ) ^ (5 * orderBits n a b + 31)) := by
      gcongr
    _ ≤ _ := by
      rw [← mul_inv, ← pow_add, inv_mul_eq_div, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num]
      simp only [←pow_add]
      exact pow_le_pow_right₀ one_le_two (by unfold thresholdBits; omega)

private noncomputable abbrev c : ℝ := 9999 / 10000

private theorem tight {u x w : ℝ} (h : |w - x| ≤ u * |x|) (hx : 0 ≤ x) (hu : u ≤ 1 / 10000) :
    c * x ≤ w ∧ w ≤ (10001 / 10000) * x := by
  rw [abs_of_nonneg hx, abs_le] at h
  have := mul_le_mul_of_nonneg_right hu hx
  dsimp [c]
  constructor <;> linarith

/-- A factor of `c^k` records the rounding loss along a path through the denominator. -/
private structure Lower (k : ℕ) (x w : ℝ) : Prop where
  nonneg : 0 ≤ x
  bound : c ^ k * x ≤ w

private theorem Lower.word {k : ℕ} {x w : ℝ} (h : Lower k x w) : 0 ≤ w :=
  le_trans (mul_nonneg (by positivity : 0 ≤ c ^ k) h.nonneg) h.bound

private theorem Lower.weaken {i j : ℕ} {x w : ℝ} (h : Lower i x w) (hij : i ≤ j) : Lower j x w :=
  ⟨h.nonneg, (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num [c]) (by norm_num [c]) hij) h.nonneg).trans h.bound⟩

private theorem Lower.lit {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 10000) (q : ℚ) (hq : 0 ≤ q) : Lower 1 (q : ℝ) (M.lit q) := by
  have h : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  exact ⟨h, by simpa using (tight (hM.lit q) h hu).1⟩

private theorem Lower.mul {M : Machine ℝ} {u x y X Y : ℝ} {i j : ℕ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 10000) (a : Lower i x X) (b : Lower j y Y) :
    Lower (i + j + 1) (x * y) (M.mul X Y) := by
  refine ⟨mul_nonneg a.nonneg b.nonneg, le_trans ?_
    (tight (rel_mul hM X Y) (mul_nonneg a.word b.word) hu).1⟩
  have H := mul_le_mul a.bound b.bound (mul_nonneg (by positivity) b.nonneg) a.word
  rw [pow_succ, pow_add]
  calc
    _ = c * ((c ^ i * x) * (c ^ j * y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by norm_num [c])

private theorem Lower.add {M : Machine ℝ} {u x y X Y : ℝ} {i : ℕ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 10000) (a : Lower i x X) (b : Lower i y Y) :
    Lower (i + 1) (x + y) (M.add X Y) := by
  refine ⟨add_nonneg a.nonneg b.nonneg, le_trans ?_
    (tight (rel_add hM X Y) (add_nonneg a.word b.word) hu).1⟩
  rw [pow_succ]
  have H := mul_le_mul_of_nonneg_left (add_le_add a.bound b.bound) (by norm_num [c] : 0 ≤ c)
  linarith only [H]

private theorem Lower.min {i : ℕ} {x y X Y : ℝ} (a : Lower i x X) (b : Lower i y Y) :
    Lower i (min x y) (min X Y) := by
  refine ⟨le_min a.nonneg b.nonneg, le_min ?_ ?_⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans a.bound
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans b.bound

private theorem Lower.sqrt {M : Machine ℝ} {u x X : ℝ} {i : ℕ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 10000) (a : Lower i x X) : Lower (i + 1) (√x) (M.sqrt X) := by
  refine ⟨Real.sqrt_nonneg x, le_trans ?_ (tight (x := √X) (w := M.sqrt X)
    (by simpa only [id_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hM.sqrt X a.word)
    (Real.sqrt_nonneg _) hu).1⟩
  have H : c ^ i * √x ≤ √X := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt a.nonneg]
    exact (mul_le_mul_of_nonneg_right (by
      have h1 := pow_le_one₀ (by norm_num [c] : 0 ≤ c) (by norm_num [c]) (n := i)
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by positivity : 0 ≤ c ^ i)])
      a.nonneg).trans a.bound
  rw [pow_succ, mul_comm (c ^ i), mul_assoc]
  exact mul_le_mul_of_nonneg_left H (by norm_num [c])

private theorem Lower.of_le {x X : ℝ} (hx : 0 ≤ x) (h : x ≤ X) : Lower 0 x X :=
  ⟨hx, by simpa using h⟩

private theorem Lower.divExact {M : Machine ℝ} {u x X p : ℝ} {i : ℕ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 10000) (a : Lower i x X) (hp : 0 < p) : Lower (i + 1) (x / p) (M.div X p) := by
  refine ⟨div_nonneg a.nonneg hp.le, le_trans ?_
    (tight (rel_div hM X p hp.ne') (div_nonneg a.word hp.le) hu).1⟩
  rw [pow_succ]
  have H := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a.bound hp.le)
    (by norm_num [c] : 0 ≤ c)
  convert H using 1; ring

private theorem lowerNM {M : Machine ℝ} {u l : ℝ} {n d : ℕ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 10000) (hl : (d : ℝ) ≤ l) : Lower 4
    ((n : ℝ) * min (n : ℝ) (d + 1))
    (M.mul (M.lit n) (min (M.lit n) (M.add l (M.lit 1)))) := by
  have N : Lower 1 (n : ℝ) (M.lit n) := by simpa using Lower.lit hM hu n (by positivity)
  have one : Lower 1 1 (M.lit 1) := by simpa using Lower.lit hM hu 1 (by norm_num)
  have L := (Lower.of_le (Nat.cast_nonneg d (α := ℝ)) hl).weaken (show 0 ≤ 1 by decide)
  exact Lower.mul hM hu N ((N.weaken (show 1 ≤ 2 by decide)).min (Lower.add hM hu L one))

private theorem logTarget_lower {M : Machine ℝ} {u l p : ℝ} {n d : ℕ}
    (hM : StdModel u id M) (hu : u ≤ 1 / 10000) (hl : (d : ℝ) ≤ l) (hp : 0 < p) :
    let x := 96 * (n : ℝ) * min (n : ℝ) (d + 1) / p
    let y := M.div (M.mul (M.lit 96)
      (M.mul (M.lit n) (min (M.lit n) (M.add l (M.lit 1))))) p
    x ≤ (3 / 2) * y := by
  have lit : Lower 1 96 (M.lit 96) := by simpa using Lower.lit hM hu 96 (by norm_num)
  have H := Lower.divExact hM hu (Lower.mul hM hu lit (lowerNM (n := n) hM hu hl)) hp
  dsimp only
  rw [mul_assoc 96]
  nlinarith only [H.bound, H.nonneg, show (c : ℝ) ^ (1 + 4 + 1 + 1) ≥ 2 / 3 by norm_num [c],
    mul_nonneg (show 0 ≤ c ^ (1 + 4 + 1 + 1) - 2 / 3 by norm_num [c]) H.nonneg]

private theorem lowerDen {M : Machine ℝ} {u l p v : ℝ} {n d : ℕ}
    (hM : StdModel u id M) (hu : u ≤ 1 / 10000) (hl : (d : ℝ) ≤ l) (hd : 6 ≤ (d : ℝ))
    (hlog : Real.log (96 * n * min (n : ℝ) (d + 1) / p) ≤ v)
    (hlog0 : 0 ≤ Real.log (96 * n * min (n : ℝ) (d + 1) / p)) :
    let den := 52 * (d : ℝ) ^ 2 * (2 * d - 1) *
      √(n * min (n : ℝ) (d + 1) * min (n : ℝ) (Real.exp 1)) *
      (2 * √2 * √(n : ℝ) + √(Real.log (96 * n * min (n : ℝ) (d + 1) / p)))
    (99 / 100) * den ≤ thresholdDen M n l v := by
  have N : Lower 1 (n : ℝ) (M.lit n) := by simpa using Lower.lit hM hu n (by positivity)
  have E : Lower 1 (Real.exp 1) (M.lit 3) := by
    have three : Lower 1 3 (M.lit 3) := by simpa using Lower.lit hM hu 3 (by norm_num)
    exact ⟨(Real.exp_pos _).le, (mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
      (by norm_num [c])).trans three.bound⟩
  have dim := Lower.sqrt hM hu (Lower.mul hM hu (lowerNM (n := n) hM hu hl) (N.min E))
  have two : Lower 1 2 (M.lit 2) := by simpa using Lower.lit hM hu 2 (by norm_num)
  have left := Lower.mul hM hu (Lower.mul hM hu two (Lower.sqrt hM hu two)) (Lower.sqrt hM hu N)
  have right := Lower.sqrt hM hu (Lower.of_le hlog0 hlog)
  have sum := Lower.add hM hu left (right.weaken (show 1 ≤ 7 by decide))
  have L := Lower.of_le (Nat.cast_nonneg d (α := ℝ)) hl
  have fifty : Lower 1 52 (M.lit 52) := by simpa using Lower.lit hM hu 52 (by norm_num)
  have LL := Lower.mul hM hu fifty (Lower.mul hM hu L L)
  have DL := Lower.mul hM hu two L
  have U := (tight (x := (1 : ℝ)) (w := M.lit 1) (by simpa using hM.lit 1) zero_le_one hu).2
  have sub : Lower 4 (2 * (d : ℝ) - 1) (M.sub (M.mul (M.lit 2) l) (M.lit 1)) := by
    have W := DL.bound
    norm_num [c] at W
    have G : 0 ≤ M.mul (M.lit 2) l - M.lit 1 := by linarith
    refine ⟨by linarith, ?_⟩
    have H := (tight (rel_sub hM _ _) G hu).1
    norm_num [c] at H ⊢
    linarith
  have H := Lower.mul hM hu (Lower.mul hM hu (Lower.mul hM hu LL sub) dim) sum
  dsimp only
  rw [sq]
  exact (mul_le_mul_of_nonneg_right (by norm_num [c]) H.nonneg).trans H.bound

private noncomputable abbrev f : ℝ := 10001 / 10000

private theorem mulUpper {M : Machine ℝ} {u X Y x y : ℝ} (hM : StdModel u id M)
    (ht : u ≤ 1 / 10000) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hX : X ≤ x) (hY : Y ≤ y) :
    0 ≤ M.mul X Y ∧ M.mul X Y ≤ f * (x * y) := by
  have H := tight (rel_mul hM X Y) (mul_nonneg hx hy) ht
  exact ⟨le_trans (mul_nonneg (by norm_num [c]) (mul_nonneg hx hy)) H.1,
    H.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul hX hY hy (hx.trans hX)) (by norm_num [f]))⟩

/-- Rounding the program's numerator preserves the slack between its threshold and Shah's
admissible threshold at the integer depth. -/
private theorem numUpper {M : Machine ℝ} {u l ε p : ℝ} {d : ℕ} (hM : StdModel u id M)
    (ht : u ≤ 1 / 10000) (hl : (d : ℝ) ≤ l) (hl' : l ≤ (d : ℝ) + 1) (hd : 16 ≤ (d : ℝ))
    (he : 0 < ε) (hp : 0 < p) :
    let w := M.sub l (M.lit 1)
    let num := M.mul (M.mul (M.mul w w) ε) (M.sqrt p)
    0 ≤ num ∧ num ≤ (5 / 4) * (((d : ℝ) - 1) ^ 2 * ε * √p) := by
  let w := M.sub l (M.lit 1)
  have one := tight (x := (1 : ℝ)) (w := M.lit 1) (by simpa using hM.lit 1) zero_le_one ht
  have delta := tight (rel_sub hM l (M.lit 1)) (by linarith [one.2]) ht
  have wp : 0 ≤ w := le_trans (mul_nonneg (by norm_num [c]) (by linarith [one.2])) delta.1
  have wh : w ≤ (11 / 10) * ((d : ℝ) - 1) := by
    dsimp [w]
    norm_num [c] at one
    linarith [delta.2, one.1]
  have a := mulUpper hM ht wp wp wh wh
  have b := mulUpper hM ht a.1 he.le a.2 (le_refl ε)
  have sq := tight (x := √p) (w := M.sqrt p) (by
    simpa only [id_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hM.sqrt p hp.le)
    (Real.sqrt_nonneg _) ht
  have sp : 0 ≤ M.sqrt p := le_trans (mul_nonneg (by norm_num [c]) (Real.sqrt_nonneg _)) sq.1
  have term := mulUpper hM ht b.1 sp b.2 sq.2
  refine ⟨term.1, term.2.trans ?_⟩
  have pos : 0 ≤ ((d : ℝ) - 1) ^ 2 * ε * √p := by positivity
  dsimp [f]
  nlinarith only [pos]

/-- The tolerance clamp guarantees sufficient depth to absorb the conversion to a natural. -/
theorem thresholdDepth_min {ε : ℝ} {d : ℕ} (he : 0 < ε) (hε : ε ≤ (2 : ℝ)⁻¹ ^ 15)
    (hd : ⌈Real.logb 2 ε⁻¹⌉₊ + 5 ≤ d) : 16 ≤ d := by
  rw [inv_pow] at hε
  have h := inv_anti₀ he hε
  rw [inv_inv] at h
  have log := Real.logb_le_logb_of_le one_lt_two (by positivity : 0 < (2 : ℝ) ^ 15) h
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at log
  have H : (15 : ℝ) ≤ ⌈Real.logb 2 ε⁻¹⌉₊ := log.trans (Nat.le_ceil _)
  have : 15 ≤ ⌈Real.logb 2 ε⁻¹⌉₊ := by exact_mod_cast H
  omega

/-- Under relative arithmetic, the threshold stored by the program is admissible at the
natural depth consumed by recursive bisection. -/
theorem thresholdWord_upper {M : Machine ℝ} {n fuel : ℕ} {u l ε p v : ℝ}
    (hM : StdModel u id M) (hu : 0 ≤ u) (ht : u ≤ 1 / 10000)
    (hprec : ((fuel : ℝ) + 2) * u ≤ 1 / 16) (hn : 0 < n) (hl : 0 ≤ l) (hd : 16 ≤ ⌊l⌋₊)
    (he : 0 < ε) (hp : 0 < p) (hp1 : p ≤ 1)
    (hv : logValue M fuel (M.div (M.mul (M.lit 96)
      (M.mul (M.lit n) (min (M.lit n) (M.add l (M.lit 1))))) p) = some v) :
    thresholdWord M n l ε p v ≤ signThresholdBound n ⌊l⌋₊ ε p := by
  let d := ⌊l⌋₊
  have hd' : 16 ≤ (d : ℝ) := by exact_mod_cast hd
  have floor : (d : ℝ) ≤ l := Nat.floor_le hl
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let x := 96 * (n : ℝ) * min (n : ℝ) (d + 1) / p
  have x1 : 1 ≤ x := by
    have a : 1 ≤ min (n : ℝ) (d + 1) := le_min n1 (by linarith)
    dsimp [x]
    apply (le_div_iff₀ hp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr n1) (sub_nonneg.mpr a)]
  have lx := Real.log_nonneg x1
  have l2 := stepLog_lower hM hu hprec (zero_lt_one.trans_le x1)
    (logTarget_lower (n := n) hM ht floor hp) hv
  have logle : Real.log x ≤ v := by
    unfold Real.logb at l2
    have hh := (div_le_iff₀ (Real.log_pos one_lt_two)).mp l2
    have v0 : 0 ≤ v := (div_nonneg lx (Real.log_pos one_lt_two).le).trans l2
    have small : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left small v0]
  have den := lowerDen hM ht floor (by linarith : 6 ≤ (d : ℝ)) logle lx
  let Q := 52 * (d : ℝ) ^ 2 * (2 * d - 1) * √(n * min (n : ℝ) (d + 1) * min (n : ℝ) (Real.exp 1)) *
    (2 * √2 * √(n : ℝ) + √(Real.log x))
  have Q0 : 0 < Q := by
    have : 0 < 2 * (d : ℝ) - 1 := by linarith
    have : 0 < (d : ℝ) := by linarith
    dsimp only [Q]
    positivity
  change (99 / 100) * Q ≤ thresholdDen M n l v at den
  let D := thresholdDen M n l v
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) den
  let w := M.sub l (M.lit 1)
  let z := M.mul (M.mul (M.mul w w) ε) (M.sqrt p)
  let Z := ((d : ℝ) - 1) ^ 2 * ε * √p
  have num := numUpper hM ht floor (Nat.lt_floor_add_one l).le hd' he hp
  change 0 ≤ z ∧ z ≤ (5 / 4) * Z at num
  have R := tight (rel_div hM z D D0.ne') (div_nonneg num.1 D0.le) ht
  have rp : 0 ≤ M.div z D := (mul_nonneg (by norm_num [c]) (div_nonneg num.1 D0.le)).trans R.1
  have coef := tight (x := (3 / 4 : ℝ)) (w := M.lit (3 / 4)) (by simpa using hM.lit (3 / 4))
    (by norm_num) ht
  have W := mulUpper hM ht (le_trans (by norm_num [c]) coef.1) rp coef.2 R.2
  change M.mul (M.lit (3 / 4)) (M.div z D) ≤ Z / Q
  apply W.2.trans
  have Zn : 0 ≤ Z := by dsimp [Z]; positivity
  have HD : (99 / 100) * Q ≤ D := den
  calc
    _ = ((f ^ 3 * (3 / 4)) * z) / D := by ring
    _ ≤ ((f ^ 3 * (3 / 4)) * ((5 / 4) * Z)) / ((99 / 100) * Q) := by
      gcongr
      exact num.2
    _ ≤ Z / Q := by
      rw [div_le_div_iff₀ (by positivity) Q0]
      dsimp [f]
      nlinarith only [mul_nonneg Zn Q0.le]

end NLAlib.SpectralBisection.RelativeAutomatic
