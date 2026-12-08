/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Schedule
public import NLAlib.Eigensolvers.SpectralSubdivision.Work

/-!
# Work for a requested tolerance and failure budget

Dyadic magnitude bounds on the exact rational selector bound both loop caps by multiples
of the input bit lengths. Combining the caps with the native kernel-work theorem bounds a
returned execution directly in terms of its order and its two requests.

## Main results

`schurProgram_work_le_of_schedule` bounds a scheduled execution in terms of its inputs.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- Sum of the binary magnitude of the order and the requested accuracy and confidence bits. -/
def requestBits (n : ℕ) (δ p : ℚ) : ℕ :=
  1 + Nat.clog 2 n + schedule?.ceilLog (1 / δ) + schedule?.ceilLog (1 / p)

private theorem clog_le {x : ℚ} {e : ℕ} (h : x ≤ 2 ^ e) : schedule?.ceilLog x ≤ e := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  apply Int.toNat_le.mpr
  apply Rat.ceil_le_iff.mpr
  exact_mod_cast h

private theorem le_two_pow_clog (x : ℚ) : x ≤ 2 ^ schedule?.ceilLog x := by
  have hz : x.ceil ≤ (x.ceil.toNat : ℤ) := by omega
  have hn := Nat.le_pow_clog (by decide : 1 < 2) x.ceil.toNat
  exact Rat.le_ceil.trans ((by exact_mod_cast hz : (x.ceil : ℚ) ≤ (x.ceil.toNat : ℚ)).trans
    (by exact_mod_cast hn))

private structure Mag (b e : ℕ) (x : ℚ) : Prop where
  pos : 0 < x
  hi : x ≤ 2 ^ (e * b)
  inv : x⁻¹ ≤ 2 ^ (e * b)

private theorem Mag.nat {b e n : ℕ} (hn : 0 < n) (h : n ≤ 2 ^ (e * b)) :
    Mag b e (n : ℚ) := by
  have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity, by exact_mod_cast h,
    (inv_le_one_of_one_le₀ h1).trans (one_le_pow₀ (by norm_num))⟩

private theorem Mag.const {b : ℕ} (hb : 1 ≤ b) (n e : ℕ) (hn : 0 < n) (h : n ≤ 2 ^ e) :
    Mag b e (n : ℚ) := Mag.nat hn (h.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right e hb)))

private theorem Mag.of_bits {b e n : ℕ} (hn : 0 < n) (h : n ≤ e * b) : Mag b e (n : ℚ) :=
  Mag.nat hn (h.trans (Nat.lt_two_pow_self.le))

private theorem Mag.mul {b i j x y} (hx : Mag b i x) (hy : Mag b j y) :
    Mag b (i + j) (x * y) := by
  constructor
  · exact mul_pos hx.pos hy.pos
  · rw [Nat.add_mul, pow_add]
    gcongr <;> first | exact hx.hi | exact hy.hi | exact hx.pos.le | exact hy.pos.le
  · rw [mul_inv, Nat.add_mul, pow_add]
    exact mul_le_mul hx.inv hy.inv (inv_nonneg.mpr hy.pos.le) (by positivity)

private theorem Mag.div {b i j x y} (hx : Mag b i x) (hy : Mag b j y) :
    Mag b (i + j) (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul ⟨inv_pos.mpr hy.pos, hy.inv, by simpa using hy.hi⟩

private theorem Mag.pow {b i x} (hx : Mag b i x) (k : ℕ) : Mag b (i * k) (x ^ k) := by
  have e : i * k * b = i * b * k := by ring
  constructor
  · exact pow_pos hx.pos _
  · rw [e, pow_mul]
    exact pow_le_pow_left₀ hx.pos.le hx.hi _
  · rw [← inv_pow, e, pow_mul]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hx.pos.le) hx.inv _

private theorem Mag.mono {b i j x} (hx : Mag b i x) (h : i ≤ j) : Mag b j x := by
  have hpow : (2 : ℚ) ^ (i * b) ≤ 2 ^ (j * b) := by gcongr; norm_num
  exact ⟨hx.pos, hx.hi.trans hpow, hx.inv.trans hpow⟩

private theorem Mag.min {b i x y} (hx : Mag b i x) (hy : Mag b i y) : Mag b i (min x y) := by
  rcases le_total x y with h | h
  · simpa only [min_eq_left h] using hx
  · simpa only [min_eq_right h] using hy

private theorem Mag.pow_two {b i k : ℕ} (h : k ≤ i * b) : Mag b i ((2 : ℚ) ^ k) := by
  exact_mod_cast (Mag.nat (by positivity : 0 < (2 : ℕ)^k)
    (Nat.pow_le_pow_right (by decide : 0 < 2) h))

private theorem Mag.dyadic {b i k : ℕ} (h : k ≤ i * b) : Mag b i (schedule?.dyadic k) := by
  have ht := Mag.pow_two h
  simpa only [schedule?.dyadic, one_div] using
    (show Mag b i (((2 : ℚ) ^ k)⁻¹) from ⟨inv_pos.mpr ht.pos, ht.inv, by simpa using ht.hi⟩)

private theorem sqrt_bounds {n : ℕ} (hn : 0 < n) :
    0 < schedule?.ceilSqrt n ∧ schedule?.ceilSqrt n ≤ n := by
  have hs := Nat.sqrt_pos.mpr hn
  have hle := Nat.sqrt_le_self n
  simp only [schedule?.ceilSqrt]
  split
  · exact ⟨hs, hle⟩
  · rename_i hne
    have hlt : n.sqrt < n := by
      by_contra! h
      have he := le_antisymm hle h
      have hsq := Nat.sqrt_le n
      rw [he] at hsq hne
      exact hne (le_antisymm hsq (Nat.le_mul_of_pos_right n hn))
    omega


open schedule? in
private theorem gap_depth_pos (k : ℕ) : 0 < ceilLog (64 / dyadic k) := by
  by_contra! hz
  have hh := le_two_pow_clog (64 / dyadic k)
  rw [show ceilLog (64 / dyadic k) = 0 by omega, pow_zero] at hh
  have h1 : dyadic k ≤ 1 := by
    unfold dyadic
    rw [one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hp : 0 < dyadic k := by unfold dyadic; positivity
  have := (div_le_iff₀ hp).mp hh
  linarith

open schedule? in
private theorem bits_caps (n i j b : ℕ) (hb : 1 ≤ b) (hn : 0 < n)
    (horder : n ≤ 2 ^ b) (hi : i ≤ b) (hj : j ≤ b) :
    (scheduleOfBits n i j).depth ≤ 1480 * b ∧ (scheduleOfBits n i j).steps ≤ 3344 * b := by
  let δ := dyadic i
  let β := dyadic j / 8
  let order : ℚ := n
  let width := ceilSqrt (max 19 (ceilLog (8 * order ^ 3 / β)))
  let G := order * width
  let γ := δ * dyadic (ceilLog (16 * G))
  let t : ℚ := 2 ^ ((ceilLog (9 * order ^ 3 / (γ ^ 2 * β)) + 1) / 2)
  let gap := dyadic ((ceilLog (576 * t ^ 8 * order ^ 8 / (β * γ ^ 8)) + 5) / 6)
  let H := ceilLog (64 / gap)
  let depth := 2 * H
  let spacing := 8 * dyadic H
  let K := 9 * order * t
  let margin := spacing * β / (8 * order)
  let σ : ℚ := (ceilSqrt (n * 2 ^ 128) : ℚ) / 2 ^ 64
  let μ := min (δ / 12) (min (gap / (192 * σ * t)) (margin / (12 * t)))
  let d := min (μ / depth) (margin / (16 * order * K))
  let s := dyadic ((ceilLog (order ^ 3 / β) + 1) / 2)
  let τ := min (1 / (16 * order)) (s * d / (256 * G))
  change depth ≤ 1480 * b ∧ ceilLog (162 / margin * ceilLog (8 * K / τ)) ≤ 3344 * b
  have cn := Mag.const hb
  have ho : Mag b 1 order := Mag.nat hn (by simpa)
  have hd : Mag b 1 δ := Mag.dyadic (by simpa using hi)
  have hβ : Mag b 4 β := (Mag.dyadic (i := 1) (by simpa using hj)).div
    (cn 8 3 (by decide) (by decide))
  have hw := clog_le (((cn 8 3 (by decide) (by decide)).mul (ho.pow 3)).div hβ).hi
  norm_num1 at hw
  have hw' := sqrt_bounds (n := max 19 (ceilLog (8 * order ^ 3 / β))) (by omega)
  have hwidth : Mag b 20 (width : ℚ) := Mag.of_bits hw'.1 (hw'.2.trans (by omega))
  have hG : Mag b 21 G := ho.mul hwidth
  have hγ : Mag b 26 γ :=
    hd.mul (Mag.dyadic (clog_le ((cn 16 4 (by decide) (by decide)).mul hG).hi))
  have ht' := clog_le (((cn 9 4 (by decide) (by decide)).mul (ho.pow 3)).div
    ((hγ.pow 2).mul hβ)).hi
  norm_num1 at ht'
  have ht : Mag b 63 t := Mag.pow_two (by omega)
  have hg' := clog_le ((((cn 576 10 (by decide) (by decide)).mul (ht.pow 8)).mul
    (ho.pow 8)).div (hβ.mul (hγ.pow 8))).hi
  norm_num1 at hg'
  have hg : Mag b 734 gap := Mag.dyadic (by omega)
  have hH : H ≤ 740 * b := clog_le ((cn 64 6 (by decide) (by decide)).div hg).hi
  have hHpos : 0 < H := gap_depth_pos _
  have hdepth : depth ≤ 1480 * b := by dsimp only [depth]; omega
  have hD : Mag b 1480 (depth : ℚ) := Mag.of_bits (by dsimp [depth]; omega) hdepth
  have hspacing : Mag b 743 spacing := (cn 8 3 (by decide) (by decide)).mul (Mag.dyadic hH)
  have hK : Mag b 68 K := ((cn 9 4 (by decide) (by decide)).mul ho).mul ht
  have hmargin : Mag b 751 margin := (hspacing.mul hβ).div ((cn 8 3 (by decide) (by decide)).mul ho)
  have hσ : Mag b 193 σ := by
    have hlarge : Mag b 128 ((2 : ℚ) ^ 128) := Mag.pow_two (by omega)
    have hbign := ho.mul hlarge
    have hn128 : (n : ℚ) * 2 ^ 128 ≤ 2 ^ (129 * b) := hbign.hi
    have hsq := sqrt_bounds (n := n * 2 ^ 128) (by positivity)
    have hnum : Mag b 129 (ceilSqrt (n * 2 ^ 128) : ℚ) :=
      Mag.nat hsq.1 (hsq.2.trans (by exact_mod_cast hn128))
    exact hnum.div (Mag.pow_two (by omega : 64 ≤ 64 * b))
  have hμ : Mag b 998 μ := ((hd.div (cn 12 4 (by decide) (by decide))).mono (by decide)).min
    (((hg.div (((cn 192 8 (by decide) (by decide)).mul hσ).mul ht)).mono (by decide)).min
      ((hmargin.div ((cn 12 4 (by decide) (by decide)).mul ht)).mono (by decide)))
  have hd' : Mag b 2478 d := (hμ.div hD).min
    ((hmargin.div (((cn 16 4 (by decide) (by decide)).mul ho).mul hK)).mono (by decide))
  have hs' := clog_le ((ho.pow 3).div hβ).hi
  have hs : Mag b 7 s := Mag.dyadic (by omega)
  have hτ : Mag b 2514 τ :=
    (((cn 1 0 (by decide) (by decide)).div ((cn 16 4 (by decide) (by decide)).mul ho)).mono
      (by decide)).min ((hs.mul hd').div ((cn 256 8 (by decide) (by decide)).mul hG))
  have hinner : ceilLog (8 * K / τ) ≤ 2585 * b :=
    clog_le (((cn 8 3 (by decide) (by decide)).mul hK).div hτ).hi
  have hreal : (ceilLog (8 * K / τ) : ℚ) ≤ 2 ^ (2585 * b) := by
    exact_mod_cast hinner.trans (Nat.lt_two_pow_self.le)
  refine ⟨hdepth, clog_le ?_⟩
  have houter := ((cn 162 8 (by decide) (by decide)).div hmargin).hi
  calc
    _ ≤ 2 ^ (759 * b) * 2 ^ (2585 * b) :=
      mul_le_mul houter hreal (by positivity) (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- Both runtime caps selected from rational requests grow at most linearly in the input
bit lengths. The constants are uniform over the whole admitted domain. -/
theorem schedule_caps_le {n : ℕ} {δ p : ℚ} {s : Schedule} (hs : schedule? n δ p = some s) :
    s.depth ≤ 1480 * requestBits n δ p ∧ s.steps ≤ 3344 * requestBits n δ p := by
  unfold schedule? at hs
  split at hs
  next h =>
    cases hs
    let b := requestBits n δ p
    have hb : 1 ≤ b := by dsimp [b, requestBits]; omega
    have hn := Nat.le_pow_clog (by decide : 1 < 2) n
    apply bits_caps _ _ _ _ hb h.1
    · exact hn.trans (Nat.pow_le_pow_right (by decide) (by dsimp [b, requestBits]; omega))
    · dsimp [b, requestBits]; omega
    · dsimp [b, requestBits]; omega
  next => cases hs

private theorem work_le_bits {n L c b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (hL : L ≤ 1480 * b) (hc : c ≤ 3344 * b) :
    classicalWorkBound n L c ≤ 6906603958 * n ^ 3 * b ^ 2 := by
  have hn2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by decide)
  have hn1 : n ≤ n ^ 3 := Nat.le_self_pow (by decide) _
  have hn0 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  have hfirst : 300 * n ^ 3 + 978 * n ^ 2 + 117 * n ≤ 1395 * n ^ 3 := by omega
  have hlevel : 194 * n ^ 3 + 708 * n ^ 2 + 612 * n + 230 ≤ 1744 * n ^ 3 := by omega
  have hsetup : 166 * n ^ 2 + 29 * n + 243 ≤ 438 * n ^ 3 := by omega
  have hb1 : b ≤ b ^ 2 := Nat.le_self_pow (by decide) _
  have hb0 : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ hb
  calc
    classicalWorkBound n L c = L * c * (300 * n ^ 3 + 978 * n ^ 2 + 117 * n) +
        L * (194 * n ^ 3 + 708 * n ^ 2 + 612 * n + 230) + (166 * n ^ 2 + 29 * n + 243) := by
          unfold classicalWorkBound; ring
    _ ≤ (1480*b)*(3344*b)*(1395*n^3) + (1480*b)*(1744*n^3) + 438*n^3 := by gcongr
    _ ≤ _ := by
      nlinarith only [Nat.mul_le_mul_left (1480*1744*n^3) hb1,
        Nat.mul_le_mul_left (438*n^3) hb0]

/-- **Cubic work at a requested tolerance.** Given the order $n$, tolerance
$0<\delta<1/2$ and failure budget $0<p<1/2$, put
$$B=1+\lceil\log_2 n\rceil+\lceil\log_2(1/\delta)\rceil+\lceil\log_2(1/p)\rceil.$$
With the caps returned by the native selector and matrix kernels costing at most
$\kappa(1+k^3)$ at largest dimension $k$, every returned execution of
$\mathsf{schurProgram}(\mathbf{A},L,c)$ costs at most $6906603958\,\kappa n^3B^2$.
This covers fallbacks and counts the subdivision separately from the exact output check.
No printed source.
Result: spectral-subdivision-scheduled-work -/
theorem schurProgram_work_le_of_schedule {K : Type} {n : ℕ} {δ p : ℚ} {s : Schedule}
    (hs : schedule? n δ p = some s) (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    (matrixWork workspace : MatrixOp → List ℕ → ℕ) (κ : ℕ) (hκ : 1 ≤ κ)
    (hwork : ∀ o ds, matrixWork o ds ≤ κ * (1 + (ds.foldr max 0) ^ 3))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {formats : Fin 5 → StorageFormat}
    {m : Mem K} {st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) K}
    (hr : exec schurProgram I R formats τ ![n, s.depth, s.steps] m = some st) :
    (Dense.resources matrixWork workspace).work st.cost ≤
      κ * (6906603958 * n ^ 3 * requestBits n δ p ^ 2) := by
  have hcaps := schedule_caps_le hs
  have hn : 0 < n := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp [schedule?] at hs
  have hb : 0 < requestBits n δ p := by unfold requestBits; omega
  exact (schurProgram_work_le R matrixWork workspace κ hκ hwork hr).trans
    (Nat.mul_le_mul_left _ (work_le_bits hn hb hcaps.1 hcaps.2))

/-- The dyadic scale dominates the order, both inverse requests, and the number of
levels chosen by the conservative schedule. -/
theorem conservativeSchedule_scale_bounds {n : ℕ} (hn : 0 < n) {δ p : ℚ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2) :
    let s : ℝ := 2 ^ schedule?.ceilLog (64 * n / (δ * p))
    256 ≤ s ∧ (n : ℝ) ≤ s ∧ 128 * (n : ℝ) ≤ s * p ∧ 128 * (n : ℝ) ≤ s * δ ∧
      (conservativeSchedule n δ p).depth ≤ s ^ 2 := by
  let b := schedule?.ceilLog (64 * n / (δ * p))
  intro s
  have hbase := (div_le_iff₀ (mul_pos hδ hp)).mp (le_two_pow_clog (64 * n / (δ * p)))
  have hbase' : 64 * (n : ℝ) ≤ s * ((δ : ℝ) * (p : ℝ)) := by
    change 64 * (n : ℚ) ≤ 2 ^ b * (δ * p) at hbase
    simpa [s] using (Rat.cast_le (K := ℝ)).mpr hbase
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδr : (δ : ℝ) < 1/2 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hδ'
  have hpr : (p : ℝ) < 1/2 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hp'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hsp : (128 : ℝ) * n ≤ s * p := by
    nlinarith only [hbase', mul_nonneg hs0.le (mul_nonneg (sub_nonneg.mpr hδr.le) hp0.le)]
  have hs : 256 ≤ s := by nlinarith only [hsp, hn', mul_nonneg hs0.le (sub_nonneg.mpr hpr.le)]
  have hb : (b : ℝ) ≤ s := by
    change (b : ℝ) ≤ (2 : ℝ) ^ b
    exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  have hdepth : ((conservativeSchedule n δ p).depth : ℝ) ≤ s ^ 2 := by
    change ((204 * b : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith only [hb, mul_nonneg hs0.le (show 0 ≤ s - 204 by linarith)]
  have hδ0 : (0 : ℝ) ≤ δ := by exact_mod_cast hδ.le
  refine ⟨hs, ?_, hsp, ?_, hdepth⟩
  · nlinarith only [hsp, hn', mul_nonneg hs0.le (sub_nonneg.mpr hpr.le)]
  · nlinarith only [hbase', mul_nonneg hs0.le (mul_nonneg hδ0 (sub_nonneg.mpr hpr.le))]

/-- With the conservative selector the two root tails, grid exception, and one sketch
exception per possible visit fit inside the requested failure probability.
[Colbrook2026, Section 8], with the conservative subdivision schedule. -/
theorem conservativeSchedule_failure_budget {n : ℕ} (hn : 0 < n) {δ p : ℚ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2) :
    let b := schedule?.ceilLog (64 * n / (δ * p))
    let s : ℝ := 2 ^ b
    (p : ℝ) / 8 + 2 / s ^ 40 + n / s ^ 3 + (conservativeSchedule n δ p).depth * n / s ^ 6
      ≤ p := by
  intro b s
  obtain ⟨hs, _, hsp, _, hdepth⟩ := conservativeSchedule_scale_bounds hn hδ hδ' hp hp'
  change 256 ≤ s at hs
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  change 128 * (n : ℝ) ≤ s * p at hsp
  change ((conservativeSchedule n δ p).depth : ℝ) ≤ s ^ 2 at hdepth
  have hpow (k : ℕ) : s ≤ s ^ (k + 1) := by
    rw [pow_succ]; exact le_mul_of_one_le_left hs0.le (one_le_pow₀ hs1)
  have hroot : 2 / s ^ 40 ≤ 2 * n / s := by
    apply (div_le_div_of_nonneg_left (by norm_num) hs0 (hpow 39)).trans
    exact div_le_div_of_nonneg_right (by linarith) hs0.le
  have hgrid : (n : ℝ) / s ^ 3 ≤ n / s :=
    div_le_div_of_nonneg_left (by positivity) hs0 (hpow 2)
  have hcuts : ((conservativeSchedule n δ p).depth : ℝ) * n / s ^ 6 ≤ n / s := by
    rw [div_le_div_iff₀ (by positivity) hs0]
    calc
      _ ≤ s ^ 2 * n * s := by gcongr
      _ = n * s ^ 3 := by ring
      _ ≤ n * s ^ 6 := by gcongr; norm_num
  have hnp : (n : ℝ) / s ≤ p / 128 := by
    rw [div_le_div_iff₀ hs0 (by norm_num)]
    linarith
  rw [mul_div_assoc] at hroot
  linarith only [hroot, hgrid, hcuts, hnp, hp0]

/-- The conservative subdivision selector uses logarithmic depth and a logarithmic
Newton cap. The native work bound therefore covers its executions, including fallback,
at cubic kernel prices. [Colbrook2026, Section 9], with conservative caps. -/
theorem schurProgram_work_le_of_conservativeSchedule {K : Type} {n : ℕ} (hn : 0 < n) (δ p : ℚ)
    (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) (matrixWork workspace : MatrixOp → List ℕ → ℕ)
    (κ : ℕ) (hκ : 1 ≤ κ) (hwork : ∀ o ds, matrixWork o ds ≤ κ * (1 + (ds.foldr max 0) ^ 3))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {formats : Fin 5 → StorageFormat}
    {m : Mem K} {st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) K}
    (hr : exec schurProgram I R formats τ
      ![n, (conservativeSchedule n δ p).depth, (conservativeSchedule n δ p).steps] m = some st) :
    let b := schedule?.ceilLog (64 * n / (δ * p))
    (Dense.resources matrixWork workspace).work st.cost ≤
      κ * (6906603958 * n ^ 3 * (b + 1) ^ 2) := by
  intro b
  apply (schurProgram_work_le R matrixWork workspace κ hκ hwork hr).trans
  apply Nat.mul_le_mul_left
  change classicalWorkBound n (204 * b) (110 * b) ≤ _
  exact work_le_bits hn (by omega) (by omega) (by omega)

end NLAlib.SpectralSubdivision
