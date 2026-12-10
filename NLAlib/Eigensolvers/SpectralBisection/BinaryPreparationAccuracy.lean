/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryStoredScaling
public import NLAlib.Eigensolvers.SpectralBisection.BinaryPreparationExecution
public import NLAlib.Eigensolvers.SpectralBisection.BinaryNormExecution

/-!
# Constructing a successful normalization from the stored input

The positive component scan is the input to the deterministic branch. Exponent capacity
concerns only a finite interval of integer values used by that branch.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.exists_preparation` supplies the stored
  normalized matrix, its radius, the checked norm and the retained exponent.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

variable {K : Type} [Inhabited K]

omit [Inhabited K] in
private theorem exactRound (F : WordFormat K) {x : ℝ} (hx : x ∈ Set.range F.decode) :
    F.round x = some (F.nearest x) ∧ F.decode (F.nearest x) = x := by
  obtain ⟨w, rfl⟩ := hx
  have ht := F.nearest_le (F.decode w) w
  rw [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at ht
  exact ⟨dif_pos ⟨w, le_rfl⟩, ht⟩

omit [Inhabited K] in
private theorem exponent_exact (F : WordFormat K) {x : K} (pos : 0 < F.decode x)
    (cap : (Int.log 2 (F.decode x) : ℝ) ∈ Set.range F.decode) :
    binaryPrimitive F .exponent [x] = some (F.nearest (Int.log 2 (F.decode x))) := by
  have ⟨hr, hd⟩ := exactRound F cap
  change (if F.decode x = 0 then none else F.integer (Int.log 2 |F.decode x|)) = _
  rw [if_neg pos.ne', abs_of_pos pos, WordFormat.integer, hr, Option.bind_some, if_pos hd]

omit [Inhabited K] in
private theorem upper_exact (F : WordFormat K) {x : K} (pos : 0 < F.decode x)
    (two : (2 : ℝ) ∈ Set.range F.decode)
    (cap : (Int.log 2 (F.decode x) : ℝ) ∈ Set.range F.decode)
    (cap' : ((Int.log 2 (F.decode x) + 2 : ℤ) : ℝ) ∈ Set.range F.decode) :
    upperWord F x = some (F.nearest ((Int.log 2 (F.decode x) + 2 : ℤ) : ℝ)) := by
  rw [upperWord, exponent_exact F pos cap]
  simp only [(exactRound F two).1]
  change F.round (F.decode (F.nearest _) + F.decode (F.nearest 2)) = _
  rw [(exactRound F cap).2, (exactRound F two).2]
  simpa only [Int.cast_add, Int.cast_ofNat] using (exactRound F cap').1

omit [Inhabited K] in
private theorem shiftWords (F : WordFormat K) (N : ℕ) (x : ℕ → K) {k : K} {e : ℤ}
    (hk : F.decode k = e) (safe : ∀ q < N, F.inRange (F.decode (x q) * (2 : ℝ) ^ e)) :
    ∃ y : ℕ → K, ∀ q < N, signedScaleWord F (x q) k = some (y q) := by
  classical
  let y (q : ℕ) := (signedScaleWord F (x q) k).getD F.zero
  refine ⟨y, fun q hq => ?_⟩
  obtain ⟨w, h⟩ := signedScaleWord_exists F hk (safe q hq)
  simp [y, h]

private theorem decode_shift_list (F : WordFormat K) {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K))
    {y : ℕ → K} {e : ℤ} {k : K} (hk : F.decode k = -e)
    (hy : ∀ q < 2 * (n * n), signedScaleWord F
      (vec ((EntryCodec.pair K).packFinMatrix A) q) k = some (y q)) :
    let ws := (List.range (2 * (n * n))).map y
    let B := (EntryCodec.pair K).matrix n n ws
    (EntryCodec.pair K).packFinMatrix B = ws ∧
    decodeMatrix F.decode B = prescaled F (decodeMatrix F.decode A) e := by
  let ws := (List.range (2 * (n * n))).map y
  have hl : ws.length = n * n * (EntryCodec.pair K).width := by
    simp [ws, Nat.mul_comm 2]
  have pack := (EntryCodec.pair K).packFinMatrix_matrix n n ws hl
  refine ⟨pack, decode_shifted_matrix F A _ hk (fun q hq => ?_)⟩
  rw [pack, vec_map_range y hq, hy q hq]

/-- The successful normalization consumed by the public nonzero branch. It identifies
the actual normalized packed matrix with its binary shift and supplies the stored
norm's finite arithmetic certificate. -/
structure PreparationCertificate {fmt : Float.Model.Format} (he : 2 ≤ fmt.exponentBits)
    [Inhabited (Computation.BinaryFloat fmt)] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Computation.BinaryFloat fmt × Computation.BinaryFloat fmt))
    (peak : Computation.BinaryFloat fmt) where
  /-- Values of the finite scalar computations in the preparation program. -/
  prep : MatrixPreparation (BinaryFinite.wordFormat fmt he) (2 * (n * n))
    (vec ((EntryCodec.pair _).packFinMatrix A)) peak
  /-- Stored input to the normalized solver. -/
  B : Matrix (Fin n) (Fin n) (Computation.BinaryFloat fmt × Computation.BinaryFloat fmt)
  /-- The combined exact power-of-two exponent used by normalization and output. -/
  e : ℤ
  /-- The retained word decodes to this exponent. -/
  exponent_eq : prep.exponent.val = e
  /-- The normalized memory contains exactly the solver input. -/
  packed : (List.range (2 * (n * n))).map prep.normalized = (EntryCodec.pair _).packFinMatrix B
  /-- The decoded solver input is the signed shift of the stored original matrix. -/
  decoded : decodeMatrix Subtype.val B =
    prescaled (BinaryFinite.wordFormat fmt he) (decodeMatrix Subtype.val A) e
  /-- Unit radius suffices for the actual matrix. -/
  radius : specNorm (decodeMatrix Subtype.val B) ≤ 1
  /-- Bound on converting normalized residuals back to physical units. -/
  scale : (2 : ℝ) ^ e ≤ 6 * √(n : ℝ) * specNorm (decodeMatrix Subtype.val A)
  /-- Normalization error in solver units. -/
  input_error : specNorm (decodeMatrix Subtype.val B -
    FrobeniusScaling.normalized ((2 : ℝ) ^ e) (decodeMatrix Subtype.val A)) ≤
    2 * n * (2 * (2 : ℝ)⁻¹ ^ fmt.mantissaBits + (2 : ℝ) ^ fmt.minExponent / 2)
  /-- Checked norm on the actual first-shift buffer for either binary interpreter. -/
  norm_eval : ∀ {O : Type} (I : Interp O ScalarIndex.Queries (Computation.BinaryFloat fmt))
    (T : Table AutomaticOp O ScalarIndex.Queries),
    (let F := BinaryFinite.wordFormat fmt he;
      IsGuardedScalar F.machine F.decode F.inRange (I.link T)) →
    ∀ (τ : Tape (Computation.BinaryFloat fmt)) (t : Mem (Computation.BinaryFloat fmt)),
      t.store.length = 10 → 4 ≤ t.store.len 9 →
      t.store.readBlock 8 0 (2 * (n * n)) = some ((List.range (2 * (n * n))).map prep.first) →
      eval I τ ((Schur.frobNormStage (O := AutomaticOp)).link T)
        (Env.frame [n] [(8, 0), (9, 2)]) t = some (t.upd (9, 2) prep.norm)

/-- Input conditions on the bounded format. The correction exponent interval uses the
proved upper and lower Frobenius bounds, so these are tests on dimensions, precision
and the initial component magnitude. -/
structure PreparationLimits (fmt : Float.Model.Format) (n : ℕ) (m : ℝ) : Prop where
  /-- The unit and the exponent safety offset are represented. -/
  one : Computation.IsBinaryRep fmt 1
  /-- Two is represented exactly. -/
  two : Computation.IsBinaryRep fmt 2
  /-- The first exponent word is exact. -/
  leading : Computation.IsBinaryRep fmt (Int.log 2 m)
  /-- Every possible norm correction and combined exponent can be stored exactly. -/
  exponents : ∀ j : ℤ, Int.log 2 (3 / 4 : ℝ) ≤ j → j ≤ Int.log 2 (5 * (n : ℝ)) →
    Computation.IsBinaryRep fmt j ∧ Computation.IsBinaryRep fmt (j + 2 : ℤ) ∧
      Computation.IsBinaryRep fmt (Int.log 2 m + (j + 2) : ℤ)
  /-- Room for intermediate sums of squares. -/
  range : 2 * (4 * (n : ℝ)) ^ 2 + 1 ≤ fmt.maxFinite
  /-- Dimension-dependent norm rounding budget, including subnormals. -/
  precision : let N := 2 * (n * n)
    let u := (2 : ℝ)⁻¹ ^ fmt.mantissaBits
    let η := (2 : ℝ) ^ fmt.minExponent / 2
    u ≤ 1 / 32 ∧ η ≤ 1 / 32 ∧ (1 + u) ^ (2 * N) ≤ 17 / 16 ∧
    N * (1 + u) ^ (2 * N) * (2 + u) * η ≤ 1 / 16
  /-- Accuracy budget for the two signed shifts in normalized units. -/
  shift : 2 * n * (2 * (2 : ℝ)⁻¹ ^ fmt.mantissaBits + (2 : ℝ) ^ fmt.minExponent / 2) ≤ 1 / 8

private theorem shifted_in_range {fmt : Float.Model.Format} (he : 2 ≤ fmt.exponentBits)
    {x m : ℝ} {d : ℤ} (room : (2 : ℝ) ≤ fmt.maxFinite) (hx : |x| ≤ m)
    (hd : (2 : ℝ) ^ Int.log 2 m ≤ 2 ^ d) :
    (BinaryFinite.wordFormat fmt he).inRange (x * (2 : ℝ) ^ (-d)) := by
  apply BinaryFinite.inRange_of_abs_le he
  have hh : m < (2 : ℝ) ^ (Int.log 2 m + 1) := by
    exact_mod_cast Int.lt_zpow_succ_log_self one_lt_two m
  rw [zpow_add_one₀ two_ne_zero] at hh
  rw [zpow_neg, ← div_eq_mul_inv, abs_div, abs_of_pos (zpow_pos (two_pos : (0 : ℝ) < 2) d)]
  exact ((div_le_iff₀ (zpow_pos two_pos _)).2 (by linarith)).trans room

private theorem stored_norm_bounds {fmt : Float.Model.Format} (he : 2 ≤ fmt.exponentBits)
    [Inhabited (Computation.BinaryFloat fmt)] {n : ℕ} {m f : ℝ} (lim : PreparationLimits fmt n m)
    (xs : List (Computation.BinaryFloat fmt)) (lf : 1 ≤ f) (uf : f ≤ 4 * n)
    (sum : ∑ q ∈ Finset.range (2 * (n * n)), (vec xs q).val * (vec xs q).val = f ^ 2) :
    let z := storedNorm (BinaryFinite.wordFormat fmt he) xs (2 * (n * n))
    3 / 4 * f ≤ z.val ∧ z.val ≤ 5 / 4 * f := by
  let F := BinaryFinite.wordFormat fmt he
  have zero₀ := F.nearest_le 0 F.zero
  simp only [F.decode_zero, sub_self, sub_zero, abs_zero, abs_nonpos_iff] at zero₀
  have zero : F.decode (F.machine.lit 0) = 0 := by
    simpa only [WordFormat.machine, Rat.cast_zero] using zero₀
  obtain ⟨pu, pf, pg, pd⟩ := lim.precision
  exact (binaryNorm_word_conditions F.machine F.decode (BinaryFinite.machine_mixed fmt he)
    zero (vec xs) lf uf sum lim.range pu pf pg pd).2.2.2

private theorem correction_scale_le {z : ℝ} (zl : 3 / 4 ≤ z) (e : ℤ) :
    (2 : ℝ) ^ e ≤ 2 ^ (e + (Int.log 2 z + 2)) := by
  let j := Int.log 2 z
  have hzlt : z < (2 : ℝ) ^ (j + 1) := by
    exact_mod_cast Int.lt_zpow_succ_log_self one_lt_two z
  have h : 1 ≤ (2 : ℝ) ^ (j + 2) := by
    rw [show j + 2 = (j + 1) + 1 by ring, zpow_add_one₀ two_ne_zero]
    linarith
  rw [zpow_add₀ two_ne_zero]
  exact le_mul_of_one_le_right (zpow_pos two_pos _).le h

/-- The positive scan result, layout limits and stored input construct the nonzero
branch certificate. No condition refers to a successful run or a returned value. -/
theorem exists_preparation (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits)
    [Inhabited (Computation.BinaryFloat fmt)] {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) (Computation.BinaryFloat fmt × Computation.BinaryFloat fmt))
    (peak : Computation.BinaryFloat fmt) (hm : 0 < peak.val)
    (maximum : peak.val = ‖fun q : Fin (2 * (n * n)) =>
      (vec ((EntryCodec.pair _).packFinMatrix A) q.val).val‖)
    (limits : PreparationLimits fmt n peak.val) : Nonempty (PreparationCertificate he A peak) := by
  let F := BinaryFinite.wordFormat fmt he
  let N := 2 * (n * n)
  let C := EntryCodec.pair (Computation.BinaryFloat fmt)
  let x := vec (C.packFinMatrix A)
  let e := Int.log 2 peak.val
  have rep {a : ℝ} (h : Computation.IsBinaryRep fmt a) : a ∈ Set.range F.decode := ⟨⟨a, h⟩, rfl⟩
  have cap := rep limits.leading
  let lead := F.nearest e
  have hlead : F.decode lead = e := (exactRound F cap).2
  have room : (2 : ℝ) ≤ fmt.maxFinite := by
    simpa only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] using limits.two.abs_le
  have firstSize (q : ℕ) (hq : q < N) : |F.decode (x q)| ≤ peak.val := by
    rw [maximum]
    exact norm_le_pi_norm (fun j : Fin N => F.decode (x j)) ⟨q, hq⟩
  have tgt (d : ℤ) (hd : (2 : ℝ) ^ e ≤ 2 ^ d) (q : ℕ) (hq : q < N) :
      F.inRange (F.decode (x q) * (2 : ℝ) ^ (-d)) :=
    shifted_in_range he room (firstSize q hq) hd
  have negexp (a : Computation.BinaryFloat fmt) (i : ℤ) (ha : F.decode a = i) :
      F.decode (F.neg a) = ((-i : ℤ) : ℝ) := by rw [F.decode_neg, ha, Int.cast_neg]
  obtain ⟨y, hy⟩ := shiftWords F N x (negexp lead e hlead) (tgt e le_rfl)
  let ys := (List.range N).map y
  let Y := C.matrix n n ys
  have ⟨hpack, hY⟩ := decode_shift_list F A (e := e) (by rw [F.decode_neg, hlead]) hy
  have HH := packed_peak F hn A maximum
  have ⟨lf, uf⟩ := prescaled_frobNorm_bounds F (rep limits.one) (rep limits.two)
    (decodeMatrix F.decode A) hm HH.1 HH.2
  let f := frobNorm (decodeMatrix F.decode Y)
  have lf' : 1 ≤ f := by simpa only [f, Y, ys, N, C, hY] using lf
  have uf' : f ≤ 4 * n := by simpa only [f, Y, ys, N, C, hY] using uf
  have sum : ∑ q ∈ Finset.range N, (vec ys q).val * (vec ys q).val = f ^ 2 := by
    have eq := sum_sq_packed_words F.decode Y
    change C.packFinMatrix Y = ys at hpack
    rwa [hpack] at eq
  let z := storedNorm F ys N
  have zb := stored_norm_bounds he limits ys lf' uf' sum
  change 3 / 4 * f ≤ z.val ∧ z.val ≤ 5 / 4 * f at zb
  have zl : 3 / 4 ≤ z.val := by linarith [zb.1]
  have zu : z.val ≤ 5 * n := by linarith [zb.2]
  have zp : 0 < z.val := by linarith
  let j := Int.log 2 z.val
  let d := e + (j + 2)
  have jl : Int.log 2 (3 / 4 : ℝ) ≤ j := Int.log_mono_right (by norm_num) zl
  have ju : j ≤ Int.log 2 (5 * (n : ℝ)) := Int.log_mono_right zp zu
  obtain ⟨cj, cj₂, cd⟩ := limits.exponents j jl ju
  let corr := F.nearest ((j + 2 : ℤ) : ℝ)
  let k := F.nearest (d : ℝ)
  have hk : F.decode k = d := (exactRound F (rep cd)).2
  have hc : F.decode corr = ((j + 2 : ℤ) : ℝ) := (exactRound F (rep cj₂)).2
  have step : (2 : ℝ) ^ e ≤ 2 ^ d := correction_scale_le zl e
  obtain ⟨b, hb⟩ := shiftWords F N x (negexp k d hk) (tgt d step)
  let bs := (List.range N).map b
  let B := C.matrix n n bs
  have ⟨bp, bdec⟩ := decode_shift_list F A (e := d) (by rw [F.decode_neg, hk]) hb
  let v : MatrixPreparation F N x peak := {
    leading := lead, first := y, norm := z, correction := corr, exponent := k, normalized := b
    leading_eq := exponent_exact F hm cap
    first_eq := hy
    correction_eq := upper_exact F zp (rep limits.two) (rep cj) (rep cj₂)
    exponent_eq := by
      change F.round (F.decode lead + F.decode corr) = some k
      rw [hlead, hc, ← Int.cast_add]
      exact (exactRound F (rep cd)).1
    normalized_eq := hb }
  have fY : f = frobNorm (prescaled F (decodeMatrix F.decode A) e) := congrArg frobNorm hY
  have rad := prescaled_binary_radius fmt he room (decodeMatrix F.decode A) HH.1 limits.shift
    (z := z.val) ((congrArg (fun g => 1 ≤ g ∧ 3 / 4 * g ≤ z.val ∧ z.val ≤ 5 / 4 * g) fY).mp
      ⟨lf', zb⟩)
  refine ⟨⟨v, B, d, hk, bp.symm, bdec, ?_, rad.2.1, ?_, ?_⟩⟩
  · change specNorm (decodeMatrix F.decode B) ≤ 1
    rw [show decodeMatrix F.decode B = _ from bdec]
    exact rad.1
  · change specNorm (decodeMatrix F.decode B - _) ≤ _
    rw [show decodeMatrix F.decode B = _ from bdec]
    exact rad.2.2
  · intro O I T guarded τ t len space read
    have hw := (normStage_writes_binary fmt he I T guarded (τ := τ)
      (x := (8, 0)) (z := (9, 2)) (by simp [Mem.Live, len]) read (by dsimp; omega)
      lf' uf' sum limits.range limits.precision).1
    obtain ⟨t', run, rfl⟩ := wp_total_iff.mp hw.wp_eq_upd
    exact run

end NLAlib.SpectralBisection.BinaryPrograms
