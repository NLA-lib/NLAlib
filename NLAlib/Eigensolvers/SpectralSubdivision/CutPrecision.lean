/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.ScheduleAccuracy

/-!
# Precision of a conservative matrix-sign cut

The Newton cap increases the bound on intermediate inverses exponentially in the
number of iterations. Since the cap is logarithmic in the input scale, all the
intermediate norms and local errors still admit fixed powers of that scale.

## Main results

* `NLAlib.SpectralSubdivision.conservative_cut_projector_error` checks the projector
  error budget at every parent order with the same unit roundoff and kernel prices.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

private structure PowerBound (s x : ℝ) (a : ℤ) : Prop where
  nonneg : 0 ≤ x
  bound : x ≤ s ^ a

private theorem PowerBound.weaken {s x a b} (h : PowerBound s x a) (hs : 1 ≤ s) (hab : a ≤ b) :
    PowerBound s x b := ⟨h.nonneg, h.bound.trans (zpow_le_zpow_right₀ hs hab)⟩

private theorem PowerBound.mul {s x y a b} (hx : PowerBound s x a) (hy : PowerBound s y b)
    (hs : 0 < s) : PowerBound s (x*y) (a+b) := by
  refine ⟨mul_nonneg hx.nonneg hy.nonneg, ?_⟩
  rw [zpow_add₀ hs.ne']
  exact mul_le_mul hx.bound hy.bound hy.nonneg (zpow_nonneg hs.le _)

private theorem PowerBound.add {s x y a} (hx : PowerBound s x a) (hy : PowerBound s y a)
    (hs : 2 ≤ s) : PowerBound s (x+y) (a+1) := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg, ?_⟩
  rw [zpow_add_one₀ (by linarith : s ≠ 0)]
  have := mul_le_mul_of_nonneg_left hs (zpow_nonneg (by linarith : 0 ≤ s) a)
  linarith only [this,hx.bound,hy.bound]

private theorem PowerBound.square {s x a} (hx : PowerBound s x a) (hs : 0 < s) :
    PowerBound s (x^2) (a+a) := by simpa only [pow_two] using hx.mul hx hs

private theorem PowerBound.cube {s x a} (hx : PowerBound s x a) (hs : 0 < s) :
    PowerBound s (x^3) (a+a+a) := by
  simpa only [pow_succ, pow_zero, one_mul] using ((hx.mul hx hs).mul hx hs)

private theorem PowerBound.max {s x y a} (hx : PowerBound s x a) (hy : PowerBound s y a) :
    PowerBound s (max x y) a := ⟨hx.nonneg.trans (le_max_left _ _), max_le hx.bound hy.bound⟩

private theorem scale_pow (s : ℝ) (hs : 0 ≤ s) (n : ℕ) : PowerBound s (s^n) n :=
  ⟨pow_nonneg hs _, by rw [zpow_natCast]⟩

private theorem scale_one {s : ℝ} : PowerBound s 1 0 := ⟨zero_le_one, by simp⟩

private theorem scale_factor {s x : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) : PowerBound s x 1 :=
  ⟨hx, by simpa only [zpow_one]⟩

/-- With $S=s^{358}$ and precision factor $q\le s^{-2500}$, the numerical
error in the stored projector is at most $s^{-160}$, uniformly in the parent order.
Here $X$ is the norm of its shifted matrix, $K$ is its eigenbasis condition, and the
line margin is $s^{-105}$. The inequalities include every inverse solve and the final
rank test. [Colbrook2026, Sections 5–7], with conservative budgets. -/
theorem conservative_cut_projector_error {s m u q X K P Ω : ℝ} {b : ℕ}
    (hs : 256 ≤ s) (hb : s = (2 : ℝ) ^ b) (hm : 0 ≤ m) (hmS : m ≤ s)
    (hu : 0 ≤ u) (huS : u ≤ 1 / s ^ 2500) (hq : 0 ≤ q) (hqS : q ≤ 1 / s ^ 2500)
    (hX : 0 ≤ X) (hX10 : X ≤ 10) (hK : 0 ≤ K) (hKS : K ≤ 2 * s ^ 31)
    (hP : 0 ≤ P) (hPS : P ≤ 2 * s ^ 31) (hΩ : s ^ 360 ≤ Ω) :
    let c := 110 * b
    let S := s ^ 358
    let H := K / (1 / s ^ 105)
    let J := 4 ^ c * (2 * H)
    let e := 36 * m * u * S + 25 * q * S ^ 3
    let e₀ := u * X
    let β := 1 / s ^ 160
    q * S ^ 2 ≤ 1 / 8 ∧ 16 * S ≤ Ω ∧ X + e₀ ≤ S ∧ H * e₀ ≤ 1 / 2 ∧
    J + 2 * e ≤ S ∧ 2 * J * e ≤ 1 / 2 ∧
    β / 4 + (c * (2 ^ c * (max 1 (2 * J ^ 2) * e)) + 2 ^ c * (max 1 (2 * H ^ 2) * e₀)) / 2 +
      m * (4 * u * (1 + S)) ≤ β ∧ 2 * (m * (P + β)) ≤ Ω ∧
    m * β + 2 * m * u * (m * (P + β)) ≤ 1 / 8 ∧ m + 1 ≤ Ω ∧ u * (m + 1) ≤ 1 / 8 := by
  intro c S H J e e₀ β
  have s0 : 0 < s := by linarith
  have s1 : 1 ≤ s := by linarith
  have s2 : 2 ≤ s := by linarith
  have sf (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ s) := scale_factor hx hx'
  have pp (j : ℕ) := scale_pow s s0.le j
  have ux : PowerBound s u (-2500) := ⟨hu, by simpa [one_div] using huS⟩
  have qx : PowerBound s q (-2500) := ⟨hq, by simpa [one_div] using hqS⟩
  have mx := sf m hm hmS
  have two := sf 2 (by norm_num) (by linarith)
  have four := sf 4 (by norm_num) (by linarith)
  have Kb : PowerBound s K 32 := ⟨hK, hKS.trans ((two.mul (pp 31) s0).bound)⟩
  have Pb : PowerBound s P 32 := ⟨hP, hPS.trans ((two.mul (pp 31) s0).bound)⟩
  have Hb : PowerBound s H 137 := by simpa [H] using Kb.mul (pp 105) s0
  have Sb : PowerBound s S 358 := pp 358
  have p2 : (2 : ℝ)^c = s^110 := by rw [hb, ← pow_mul]; congr 1; exact Nat.mul_comm _ _
  have p4 : (4 : ℝ)^c = s^220 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm 2 c, pow_mul, p2, ← pow_mul]
  have Jb : PowerBound s J 357 := by
    have h : J ≤ 4 * s^356 := by
      dsimp only [J,H]; rw [p4, div_eq_mul_inv K, one_div, inv_inv]
      calc
        _ ≤ s ^ 220 * (2 * (2 * s ^ 31 * s ^ 105)) := by gcongr
        _ = _ := by ring
    exact ⟨by dsimp only [J]; positivity, h.trans (four.mul (pp 356) s0).bound⟩
  have eb : PowerBound s e (-1424) := by
    have l := (((sf 36 (by norm_num) (by linarith)).mul mx s0).mul ux s0).mul Sb s0
    have r := ((sf 25 (by norm_num) (by linarith)).mul qx s0).mul (Sb.cube s0) s0
    exact (l.weaken s1 (by decide : (1+1+-2500+358 : ℤ) ≤ -1425)).add r s2
  have e0b : PowerBound s e₀ (-2499) := ux.mul (sf X hX (by linarith)) s0
  have small {x : ℝ} {a : ℤ} (h : PowerBound s x a) (ha : a ≤ -1) : x ≤ 1/s := by
    simpa [one_div] using (h.weaken s1 ha).bound
  have eighth : 1/s ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have half : 1/s ≤ 1/2 := eighth.trans (by norm_num)
  have cN : (c : ℝ) ≤ s ^ 2 := by
    have bS : (b : ℝ) ≤ s := by rw [hb]; exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
    change ((110 * b : ℕ) : ℝ) ≤ s ^ 2
    push_cast
    nlinarith only [bS, mul_nonneg s0.le (show 0 ≤ s - 110 by linarith)]
  have cb : PowerBound s (c : ℝ) 2 := ⟨by positivity, cN⟩
  have bx : PowerBound s β (-160) := ⟨by dsimp [β]; positivity, by simp [β, one_div]⟩
  have mx1 := mx.add (scale_one.weaken s1 (by decide : (0 : ℤ) ≤ 1)) s2
  have pβ := Pb.add (bx.weaken s1 (by decide)) s2
  have rank := (mx.mul bx s0).add ((((two.mul mx s0).mul ux s0).mul (mx.mul pβ s0) s0).weaken
    s1 (by decide)) s2
  have truncErr := mx.mul ((four.mul ux s0).mul ((scale_one.weaken s1 (by decide)).add Sb s2) s0) s0
  have iterate (Y : ℝ) (a : ℤ) (h : PowerBound s Y a) (ha : 0 ≤ 1 + (a+a)) :=
    (scale_one.weaken s1 ha).max (two.mul (h.square s0) s0)
  have err1 := cb.mul ((pp 110).mul ((iterate J 357 Jb (by decide)).mul eb s0) s0) s0
  have err2 := (pp 110).mul ((iterate H 137 Hb (by decide)).mul e0b s0) s0
  have quarter {x a} (hx : PowerBound s x a) (ha : a ≤ -161) : x ≤ β/4 := by
    apply (hx.weaken s1 ha).bound.trans
    change (s ^ 161)⁻¹ ≤ (1/s^160)/4
    rw [← one_div, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ s 160]; gcongr; linarith
  refine ⟨(small (qx.mul (Sb.square s0) s0) (by decide)).trans eighth, ?_, ?_,
    (small (Hb.mul e0b s0) (by decide)).trans half, ?_, ?_, ?_, ?_,
    (small rank (by decide)).trans eighth, ?_, (small (ux.mul mx1 s0) (by decide)).trans eighth⟩
  · have h := (sf 16 (by norm_num) (by linarith)).mul Sb s0
    exact (h.weaken s1 (by decide : 359 ≤ (360:ℤ))).bound.trans hΩ
  · have h := (sf X hX (by linarith)).add (e0b.weaken s1 (by decide)) s2
    exact (h.weaken s1 (by decide : 2 ≤ (358:ℤ))).bound
  · exact (Jb.add ((two.mul eb s0).weaken s1 (by decide)) s2).bound
  · exact (small ((two.mul Jb s0).mul eb s0) (by decide)).trans half
  · rw [p2]
    linarith only [quarter err1 (by decide), quarter err2 (by decide), quarter truncErr (by decide),
      bx.nonneg]
  · exact ((two.mul (mx.mul pβ s0) s0).weaken s1 (by decide : 35 ≤ (360:ℤ))).bound.trans hΩ
  · exact (mx1.weaken s1 (by decide : 2 ≤ (360:ℤ))).bound.trans hΩ

/-- The conservative Newton cap meets the exact matrix-sign convergence condition
for line margin $s^{-105}$, eigenvalue magnitudes bounded by ten and target
$s^{-160}/4$. -/
theorem conservative_cut_steps {s K : ℝ} {b : ℕ} (hs : 256 ≤ s) (hb : s = (2 : ℝ) ^ b)
    (hK : 0 ≤ K) (hKS : K ≤ 2 * s ^ 31) :
    (10 + 1) ^ 2 * Real.log (1 + K / ((1 / s ^ 160) / 4)) ≤
      2 * (1 / s ^ 105) * 2 ^ (110 * b) := by
  have s0 : 0 < s := by linarith
  have s1 : 1 ≤ s := by linarith
  have h8 : 8 * s ^ 191 + 1 ≤ s ^ 192 := by
    rw [pow_succ s 191]
    nlinarith only [mul_le_mul_of_nonneg_left (show 9 ≤ s by linarith) (pow_nonneg s0.le 191),
      one_le_pow₀ s1 (n := 191)]
  have harg : 1 + K / ((1 / s ^ 160) / 4) ≤ s ^ 192 := by
    calc
      _ ≤ 1 + (2 * s ^ 31) / ((1 / s ^ 160) / 4) := by gcongr
      _ = 8 * s ^ 191 + 1 := by field_simp; ring
      _ ≤ _ := h8
  have hlog := Real.log_le_log (by positivity) harg
  rw [Real.log_pow] at hlog
  have hb' : (2 : ℝ) ^ (110*b) = s ^ 110 := by rw [hb, ← pow_mul, Nat.mul_comm b]
  have he : 2 * (1 / s ^ 105) * s ^ 110 = 2 * s ^ 5 := by field_simp
  rw [hb',he]
  have hsq : s ^ 3 ≤ s ^ 5 := pow_le_pow_right₀ s1 (by decide)
  have h256 : 256 ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs 2
  nlinarith only [hlog, Real.log_le_sub_one_of_pos s0, hsq,
    mul_le_mul_of_nonneg_right h256 s0.le, s0]

/-- The Gaussian range theorem's thresholds at the per-visit allowance $s^{-6}$
hold for every interior rank without any prior knowledge of the split sizes. -/
theorem conservative_sketch_thresholds {s m r : ℝ} (hs : 256 ≤ s)
    (hr : 0 < r) (hrm : r ≤ m) (hm : m ≤ s) :
    let p := 1 / s ^ 6
    1 / s ^ 4 ≤ √(p / (2 * Real.exp 1 * r)) ∧
      √2 * (√2 * (√m + √r + √(2 * Real.log (4 / p)))) ≤ s := by
  intro p
  have s0 : 0 < s := by linarith
  have s1 : 1 ≤ s := by linarith
  have he := Real.exp_one_lt_d9
  have hden : 0 < 2 * Real.exp 1 * r := by positivity
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hden]
    change (1 / s ^ 4) ^ 2 * _ ≤ 1 / s ^ 6
    calc
      _ ≤ (1 / s ^ 4) ^ 2 * (s * s) := by gcongr <;> linarith
      _ = _ := by field_simp
  · have hroot (x : ℝ) (hx : x ≤ s) : √x ≤ s/8 := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, by
        nlinarith only [hx, mul_nonneg s0.le (show 0 ≤ s - 64 by linarith)]⟩
    have log : Real.log (4/p) ≤ 8 * s := by
      rw [show 4/p = 4*s^6 by dsimp [p]; field_simp, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
      change Real.log 4 + 6 * Real.log s ≤ 8 * s
      linarith only [Real.log_le_sub_one_of_pos s0, hs,
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have htail : √(2 * Real.log (4/p)) ≤ s/4 := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, by nlinarith only [log, mul_nonneg s0.le (sub_nonneg.mpr hs)]⟩
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    linarith only [hroot r (hrm.trans hm),hroot m hm,htail]

/-- At an interior split the sample rounding, product and QR budgets give subspace
error at most $s^{-150}$ and keep both kernel inputs inside range. -/
theorem conservative_sketch_error {s m H x u q a Ω : ℝ} (hs : 256 ≤ s)
    (hm : 0 ≤ m) (hmS : m ≤ s) (hH : 0 ≤ H) (hHS : H ≤ s) (hx : 1 / s ^ 4 ≤ x)
    (hu : 0 ≤ u) (huS : u ≤ 1 / s ^ 2500) (hq : 0 ≤ q) (hqS : q ≤ 1 / s ^ 2500)
    (ha : 0 ≤ a) (haS : a ≤ 2 * s ^ 31 + 1 / s ^ 160) (hΩ : s ^ 360 ≤ Ω) :
    let β := 1 / s ^ 160
    let ρ := m * (2 * u * H)
    let v := a * (H + ρ)
    let f := q * max v 0
    let j := q * max (v + f) 0
    let b := β * H + a * ρ + f + j + q * (v + f + j)
    v ≤ Ω ∧ v + f ≤ Ω ∧ b < x ∧ b / x ≤ 1 / s ^ 150 := by
  intro β ρ v f j b
  have s0 : 0 < s := by linarith
  have s1 : 1 ≤ s := by linarith
  have s2 : 2 ≤ s := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have ux : PowerBound s u (-2500) := ⟨hu, by simpa [one_div] using huS⟩
  have qx : PowerBound s q (-2500) := ⟨hq, by simpa [one_div] using hqS⟩
  have bx : PowerBound s β (-160) := ⟨by dsimp [β]; positivity, by simp [β, one_div]⟩
  have two := scale_factor (show (0 : ℝ) ≤ 2 by norm_num) s2
  have Hb := scale_factor hH hHS
  have a' := (two.mul (scale_pow s s0.le 31) s0).add (bx.weaken s1 (by decide)) s2
  have ab : PowerBound s a 33 := ⟨ha, haS.trans a'.bound⟩
  have ρb := (scale_factor hm hmS).mul (((two.mul ux s0).mul Hb s0)) s0
  have vb : PowerBound s v 35 := ab.mul (Hb.add (ρb.weaken s1 (by decide)) s2) s0
  have fb : PowerBound s f (-2465) := by
    dsimp only [f]; rw [max_eq_left vb.nonneg]; exact qx.mul vb s0
  have vfb := vb.add (fb.weaken s1 (by decide)) s2
  have jb : PowerBound s j (-2464) := by
    dsimp only [j]; rw [max_eq_left vfb.nonneg]; exact qx.mul vfb s0
  have tail := qx.mul (vfb.add (jb.weaken s1 (by decide)) s2) s0
  have b₁ := (bx.mul Hb s0).add ((ab.mul ρb s0).weaken s1 (by decide)) s2
  have b₂ := b₁.add (fb.weaken s1 (by decide)) s2
  have b₃ := b₂.add (jb.weaken s1 (by decide)) s2
  have bb : PowerBound s b (-155) := b₃.add (tail.weaken s1 (by decide)) s2
  have b' : b ≤ 1 / s ^ 155 := by simpa [one_div] using bb.bound
  have hratio : b / x ≤ 1 / s ^ 151 := calc
    _ ≤ (1 / s ^ 155) / (1 / s ^ 4) := by gcongr
    _ = _ := by field_simp
  refine ⟨(vb.weaken s1 (by decide : (35 : ℤ) ≤ 360)).bound.trans hΩ,
    (vfb.weaken s1 (by decide : (36 : ℤ) ≤ 360)).bound.trans hΩ, ?_, ?_⟩
  · apply (div_lt_one hx0).mp (hratio.trans_lt ?_)
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by linarith) (by decide)
  · exact hratio.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ s1 (by decide)))

end NLAlib.SpectralSubdivision
