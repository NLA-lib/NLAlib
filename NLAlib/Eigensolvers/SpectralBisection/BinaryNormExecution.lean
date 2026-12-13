/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryPrograms
public import NLAlib.Eigensolvers.SpectralBisection.BinaryNormAccuracy
public import NLAlib.Matrix.FinitePrecision.BinaryWordArithmetic

/-!
# The checked binary Frobenius norm pass

The primitive functions can reject a numerical operand outside the selected format.
Each exact result is admitted at the point where the program uses it.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.normStage_writes` runs the linked norm stage
  and identifies the exact stored word.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

variable {K Op Tst : Type} [Has ScalarOp Op] [Inhabited K]

omit [Inhabited K] in
private theorem literal_zero (M : Machine K) {I : Interp Op Tst K}
    {dec : K → ℝ} {safe : ℝ → Prop} (hI : IsGuardedScalar M dec safe I) (hz : safe 0) :
    I.IsFn .total (Has.inj (ScalarOp.lit 0)) (.const (M.lit 0)) AnyOperands := by
  have heq : M.guardedFn dec safe (.lit 0) = BlockFn.const (M.lit 0) := by
    simp [Machine.guardedFn, Machine.fn, hz, BlockFn.const]
  rw [← heq]
  exact hI (.lit 0)

omit [Inhabited K] in
private theorem prodGuarded {M : Machine K} {I : Interp Op Tst K} {dec : K → ℝ}
    {safe : ℝ → Prop} (hI : IsGuardedScalar M dec safe I) {md : Mode}
    {τ : Tape K} {ρ : Env} {n : IExp} {x y t : Operand} {N bx by' bt ox oy : ℕ} {S : Store K}
    {p : ℕ} {a b : ℕ → K} (hn : n.eval ρ.idx = some N)
    (hx : ∀ k, x.eval (ρ.pushIdx k) = some (bx, ox + k))
    (hy : ∀ k, y.eval (ρ.pushIdx k) = some (by', oy + k))
    (ht : ∀ k, t.eval (ρ.pushIdx k) = some (bt, k)) (hxt : bx ≠ bt) (hyt : by' ≠ bt)
    (hlen : N ≤ S.len bt) (ha : ∀ k < N, S.get bx (ox + k) = some (a k))
    (hb : ∀ k < N, S.get by' (oy + k) = some (b k)) {Q : Mem K → Prop}
    (mulSafe : ∀ k < N, safe (dec (a k) * dec (b k)))
    (hQ : ∀ s', S.EqOff (Store.inBuf bt) s' →
      s'.readBlock bt 0 N = some ((List.range N).map fun k => M.mul (a k) (b k)) → Q ⟨s', p⟩) :
    Wp md I τ (prodLoop (Op := Op) n x y t) ρ Q ⟨S, p⟩ := by
  refine wp_loop hn (fun i m' => ∃ s', m' = ⟨s', p⟩ ∧ S.EqOff (Store.inBuf bt) s' ∧
    s'.readBlock bt 0 i = some ((List.range i).map fun k => M.mul (a k) (b k)))
    ⟨S, rfl, Store.EqOff.refl _ _, rfl⟩ ?_ fun m' ⟨s', h1, h2, h3⟩ => h1 ▸ hQ s' h2 h3
  rintro i hi m' ⟨s', rfl, hfr, hr⟩
  refine wp_call_bin (hI .mul) (x := (bx, ox + i)) (y := (by', oy + i)) (z := (bt, i)) rfl
    (by simp [hx, hy]) (by simp [ht]) trivial (a := a i) (b := b i) ?_ ?_
    (if_pos (mulSafe i hi)) ?_ ?_
  · rw [← ha i hi]
    exact hfr.get_eq (by simpa [Store.inBuf] using hxt)
  · rw [← hb i hi]
    exact hfr.get_eq (by simpa [Store.inBuf] using hyt)
  · change i < s'.len bt
    rw [hfr.len_eq]
    omega
  · refine ⟨_, rfl, hfr.upd rfl _, ?_⟩
    rw [List.range_succ, List.map_append]
    exact Store.readBlock_upd_concat_zero hr (by rw [hfr.len_eq]; omega) _

omit [Inhabited K] in
private theorem sumGuarded {M : Machine K} {dec : K → ℝ} {safe : ℝ → Prop}
    {I : Interp Op Tst K} (hI : IsGuardedScalar M dec safe I) (hzero : safe 0) {τ : Tape K}
    {n : ℕ} {m : Mem K} {x z : ℕ × ℕ} {a : ℕ → K} (hdis : x.1 ≠ z.1)
    (hz : z.2 < m.store.len z.1) (hg : ∀ j < n, m.store.get x.1 (x.2 + j) = some (a j))
    (addSafe : ∀ i < n - 1, safe (dec (seqF M a i) + dec (a (1 + i)))) :
    Wp .total I τ sumSeqRoutine.body (Env.frame [n] [x, z])
      (fun out => out = m.upd z (sumSeqF M a n)) m := by
  refine wp_seq (wp_call_const (literal_zero M hI hzero) rfl rfl rfl trivial hz ?_)
  refine wp_seq (wp_ifPos rfl ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [if_neg (lt_irrefl 0)]
    exact wp_loop (k := 0) rfl (fun _ m' => m' = m.upd z (M.lit 0)) rfl
      (fun i hi => absurd hi (by omega)) fun m' h => h
  rw [if_pos hn]
  refine wp_call_un (hI .copy) rfl rfl rfl trivial (a := a 0) ?_ rfl ?_ ?_
  · store_simp [show m.store.get x.1 x.2 = _ from hg 0 hn]
  · store_simp
  refine wp_loop (k := n - 1) rfl (fun i m' => m' = m.upd z (seqF M a i)) (by simp [seqF]) ?_
    fun m' h => by simpa only [sumSeqF, if_neg hn.ne'] using h
  rintro i hi m' rfl
  refine wp_call_bin (hI .add) rfl rfl rfl trivial (a := seqF M a i)
    (b := a (1 + i)) ?_ ?_ (if_pos (addSafe i hi)) ?_ ?_
  · store_simp
  · store_simp [hg (1 + i) (by omega)]
  · store_simp
  · simp [seqF, Nat.add_comm]

private theorem nrm2Guarded {M : Machine K} {dec : K → ℝ} {safe : ℝ → Prop}
    {I : Interp Op Tst K} (hI : IsGuardedScalar M dec safe I) (hzero : safe 0) {τ : Tape K}
    {n : ℕ} {x z : ℕ × ℕ} {m : Mem K} {xs : List K}
    (hl : m.Live [x, z]) (hx : m.store.readBlock x.1 x.2 n = some xs)
    (hz : z.2 < m.store.len z.1) (hsquare : ∀ i < n, safe (dec (vec xs i) * dec (vec xs i)))
    (hsum : ∀ i < n - 1, let q := fun j => M.mul (vec xs j) (vec xs j)
      safe (dec (seqF M q i) + dec (q (1 + i))))
    (hsqrt : let v := sumSeqF M (fun i => M.mul (vec xs i) (vec xs i)) n
      0 ≤ dec v ∧ safe (Real.sqrt (dec v))) :
    Wp .total I τ RoundedScalarBlas.nrm2.body (Env.frame [n] [x, z]) (fun out =>
      out = m.upd z (M.sqrt (sumSeqF M (fun i => M.mul (vec xs i) (vec xs i)) n))) m := by
  obtain ⟨hlx, hlz⟩ : x.1 < m.store.length ∧ z.1 < m.store.length := by simpa using hl
  have hg : ∀ k < n, (m.store.push n).get x.1 (x.2 + k) = some (vec xs k) :=
    fun k hk => by store_simp [Store.get_of_readBlock hx hk default]
  refine wp_frame (d := [n]) (a := [x, z]) rfl rfl hl (wp_alloc rfl (wp_seq
    (prodGuarded hI (a := vec xs) (b := vec xs) rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) hlx.ne hlx.ne (by simp) hg hg hsquare fun s' hfr hr => ?_)))
  have hlen : s'.length = m.store.length + 1 := by rw [hfr.length_eq, Store.length_push]
  have hlenz : s'.len z.1 = m.store.len z.1 := by rw [hfr.len_eq, Store.len_push_of_lt hlz]
  let prod := fun j => M.mul (vec xs j) (vec xs j)
  let v := sumSeqF M prod n
  have read : ∀ k < n, s'.get m.store.length (0 + k) = some (prod k) := by
    intro k hk
    simpa only [vec_map_range _ hk] using Store.get_of_readBlock hr hk default
  have hw := sumGuarded (τ := τ) (m := ⟨s', m.pos⟩) (x := (m.store.length, 0)) (z := z)
    hI hzero hlz.ne' (by rwa [hlenz]) read hsum
  refine wp_seq (wp_frame (d := [n]) (a := [(m.store.length, 0), z]) rfl rfl
    (by simp [Mem.Live, hlen]; omega) (hw.mono ?_))
  rintro μ rfl
  refine wp_call_un (hI .sqrt) (x := z) (z := z) rfl rfl rfl trivial (a := v)
    (Store.get_upd_self (show z.2 < s'.len z.1 by rwa [hlenz]) _) (if_pos hsqrt) ?_ ?_
  · simpa [hlenz] using hz
  · simp only [Mem.upd, Store.upd_upd]
    rw [Store.pop_upd_of_lt (by omega), hfr.pop_eq]

private def scalarCode : ScalarOp → SampledBinary.Operation
  | .lit q => base (.lit q)
  | .add => base .add
  | .sub => base .sub
  | .mul => base .mul
  | .div => base .div
  | .neg => base .neg
  | .sqrt => binOp .sqrt
  | .copy => base .copy

omit [Inhabited K] in
private theorem scalarCode_functions (F : WordFormat K) (q : ScalarOp) :
    SampledBinary.functions F (scalarCode q) =
      F.machine.guardedFn F.decode F.inRange q := by
  classical
  cases q with
  | lit q =>
    by_cases h : ∃ w, |(q : ℝ)| ≤ |F.decode w| <;>
      simp [SampledBinary.functions, scalarCode, base, Family.fn, Family.sum, basic,
        WordFn.toBlockFn, Machine.guardedFn, Machine.fn, WordFormat.machine, WordFormat.round,
        WordFormat.inRange, h, BlockFn.const]
  | div =>
    simp only [scalarCode, SampledBinary.functions, base, Family.fn, Family.sum, basic,
      Sum.elim_inl, WordFn.toBlockFn, Machine.guardedFn, WordFormat.machine, WordFormat.round,
      WordFormat.inRange]
    congr 1
    funext a b
    by_cases hb : F.decode b = 0
    · simp [hb]
    · simp [hb]
  | sqrt =>
    simp only [scalarCode, SampledBinary.functions, binOp, Family.fn, Family.sum, binary,
      Sum.elim_inr, WordFn.toBlockFn, Machine.guardedFn, WordFormat.machine, WordFormat.round,
      WordFormat.inRange]
    congr 1
    funext a
    by_cases h : F.decode a < 0
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h]
  | add | sub | mul | neg | copy => rfl

omit [Inhabited K] in
/-- The norm's scalar calls under the scalar link table are the finite, rejecting
word operations. -/
theorem normScalar_guarded (F : WordFormat K) :
    IsGuardedScalar F.machine F.decode F.inRange
      ((SampledBinary.interp F).link (automaticScalarTable.comp scheduleTable)) := by
  intro q
  rw [← scalarCode_functions F q]
  cases q <;> exact Interp.ofFns_isFn (Tst := ScalarIndex.Queries)
    (SampledBinary.functions F) .total _ AnyOperands

/-- The result of the norm tree on packed words, before the parent program extracts
the binary exponent of that word. -/
noncomputable def storedNorm (F : WordFormat K) (xs : List K) (N : ℕ) : K :=
  let M := F.machine
  M.sqrt (sumSeqF M (fun i => M.mul (vec xs i) (vec xs i)) N)

/-- The actual closed binary norm stage succeeds on its admitted products, sums and
square root. It returns the computed word, consumes no tape, and writes just one cell. -/
private theorem normStageWritesOf (F : WordFormat K) {Lo : Type}
    (I : Interp Lo ScalarIndex.Queries K) (T : Table AutomaticOp Lo ScalarIndex.Queries)
    (guarded : IsGuardedScalar F.machine F.decode F.inRange (I.link T))
    {τ : Tape K} {m : Mem K}
    {n : ℕ} {x z : ℕ × ℕ} {xs : List K} (hl : m.Live [x, z])
    (hx : m.store.readBlock x.1 x.2 (2 * (n * n)) = some xs) (hz : z.2 < m.store.len z.1)
    (hsquare : ∀ i < 2 * (n * n), F.inRange (F.decode (vec xs i) * F.decode (vec xs i)))
    (hsum : ∀ i < 2 * (n * n) - 1, let q := fun j => F.machine.mul (vec xs j) (vec xs j)
      F.inRange (F.decode (seqF F.machine q i) + F.decode (q (1 + i))))
    (hsqrt : let M := F.machine
      let v := sumSeqF M (fun i => M.mul (vec xs i) (vec xs i)) (2 * (n * n))
      0 ≤ F.decode v ∧ F.inRange (Real.sqrt (F.decode v))) :
    Writes .total I τ
      ((Schur.frobNormStage (O := AutomaticOp)).link T)
      (Env.frame [n] [x, z]) (Store.inBlock z.1 z.2 1)
      (fun out => out.pos = m.pos ∧ out.store.get z.1 z.2 =
        some (storedNorm F xs (2 * (n * n)))) m := by
  have h0 : F.inRange 0 := ⟨F.zero, by simp [F.decode_zero]⟩
  apply Writes.link
  have hw : Writes .total (I.link T) τ RoundedScalarBlas.nrm2.body (Env.frame [2 * (n * n)] [x, z])
      (Store.inBlock z.1 z.2 1) (fun out => out.pos = m.pos ∧ out.store.get z.1 z.2 =
        some (storedNorm F xs (2 * (n * n)))) m := by
    refine (nrm2Guarded (τ := τ) guarded h0 hl hx hz hsquare hsum hsqrt).mono ?_
    rintro out rfl
    exact ⟨(Store.EqOff.refl _ _).upd (by simp [Store.inBlock]) _, rfl, Store.get_upd_self hz _⟩
  exact (hw.in_frame rfl rfl hl).in_frame rfl rfl hl

/-- The actual closed binary norm stage succeeds on its admitted products, sums and
square root. It returns the computed word, consumes no tape, and writes just one cell. -/
theorem normStage_writes (F : WordFormat K) {τ : Tape K} {m : Mem K}
    {n : ℕ} {x z : ℕ × ℕ} {xs : List K} (hl : m.Live [x, z])
    (hx : m.store.readBlock x.1 x.2 (2 * (n * n)) = some xs) (hz : z.2 < m.store.len z.1)
    (hsquare : ∀ i < 2 * (n * n), F.inRange (F.decode (vec xs i) * F.decode (vec xs i)))
    (hsum : ∀ i < 2 * (n * n) - 1, let q := fun j => F.machine.mul (vec xs j) (vec xs j)
      F.inRange (F.decode (seqF F.machine q i) + F.decode (q (1 + i))))
    (hsqrt : let M := F.machine
      let v := sumSeqF M (fun i => M.mul (vec xs i) (vec xs i)) (2 * (n * n))
      0 ≤ F.decode v ∧ F.inRange (Real.sqrt (F.decode v))) :
    Writes .total (SampledBinary.interp F) τ
      ((Schur.frobNormStage (O := AutomaticOp)).link (automaticScalarTable.comp scheduleTable))
      (Env.frame [n] [x, z]) (Store.inBlock z.1 z.2 1)
      (fun out => out.pos = m.pos ∧ out.store.get z.1 z.2 =
        some (storedNorm F xs (2 * (n * n)))) m :=
  normStageWritesOf F _ _ (normScalar_guarded F) hl hx hz hsquare hsum hsqrt

/-- Supplied dense kernels use the identical checked scalar norm pass. -/
theorem kernelNormStage_writes (F : WordFormat K) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    {τ : Tape K} {m : Mem K}
    {n : ℕ} {x z : ℕ × ℕ} {xs : List K} (hl : m.Live [x, z])
    (hx : m.store.readBlock x.1 x.2 (2 * (n * n)) = some xs) (hz : z.2 < m.store.len z.1)
    (hsquare : ∀ i < 2 * (n * n), F.inRange (F.decode (vec xs i) * F.decode (vec xs i)))
    (hsum : ∀ i < 2 * (n * n) - 1, let q := fun j => F.machine.mul (vec xs j) (vec xs j)
      F.inRange (F.decode (seqF F.machine q i) + F.decode (q (1 + i))))
    (hsqrt : let M := F.machine
      let v := sumSeqF M (fun i => M.mul (vec xs i) (vec xs i)) (2 * (n * n))
      0 ≤ F.decode v ∧ F.inRange (Real.sqrt (F.decode v))) :
    Writes .total (kernelInterp F mm qr) τ
      ((Schur.frobNormStage (O := AutomaticOp)).link (kernelTable))
      (Env.frame [n] [x, z]) (Store.inBlock z.1 z.2 1)
      (fun out => out.pos = m.pos ∧ out.store.get z.1 z.2 =
        some (storedNorm F xs (2 * (n * n)))) m := by
  apply normStageWritesOf F _ _ _ hl hx hz hsquare hsum hsqrt
  intro q
  cases q <;> exact normScalar_guarded F _

/-- Supplied MM/QR kernels preserve the same checked scalar semantics in the norm pass. -/
theorem kernelNormScalar_guarded (F : WordFormat K)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) :
    IsGuardedScalar F.machine F.decode F.inRange
      ((kernelInterp F mm qr).link kernelTable) := by
  intro q
  cases q <;> exact normScalar_guarded F _

/-- The sum of squares of the packed stored real and imaginary words equals the square
of the Frobenius norm of their decoded matrix. -/
theorem sum_sq_packed_words (dec : K → ℝ) {n : ℕ} (C : Matrix (Fin n) (Fin n) (K × K)) :
    (∑ q ∈ Finset.range (2 * (n * n)), dec (vec ((EntryCodec.pair K).packFinMatrix C) q) *
      dec (vec ((EntryCodec.pair K).packFinMatrix C) q)) =
    frobNorm (NLAlib.decodeMatrix dec C) ^ 2 := by
  have hwords (i j : Fin n) (z : Fin 2) :
      vec ((EntryCodec.pair K).packFinMatrix C) (finProdFinEquiv (finProdFinEquiv (j, i), z)) =
        (EntryCodec.pair K).words (C i j) z := by
    simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using
      (EntryCodec.pair K).vec_packFinMatrix C i j z
  rw [Nat.mul_comm 2, ← Fin.sum_univ_eq_sum_range]
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin (n * n) × Fin 2 ≃ Fin (n * n * 2))]
  rw [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n))]
  simp only [Fintype.sum_prod_type, hwords, Fin.sum_univ_two]
  rw [frobNorm_sq_eq_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  rfl

/-- Input-only finite-format conditions ensure that all the norm-tree instructions
succeed and yield the required two-sided estimate. The packed vector contains the
real and imaginary components of the first-shift matrix, whose Frobenius norm is $f$. -/
theorem normStage_writes_binary (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits)
    {Lo : Type} (I : Interp Lo ScalarIndex.Queries (Computation.BinaryFloat fmt))
    (T : Table AutomaticOp Lo ScalarIndex.Queries)
    (guarded : let F := Ops.BinaryFinite.wordFormat fmt he
      IsGuardedScalar F.machine F.decode F.inRange (I.link T))
    [Inhabited (Computation.BinaryFloat fmt)] {n : ℕ} {xs : List (Computation.BinaryFloat fmt)}
    {τ : Tape (Computation.BinaryFloat fmt)} {m : Mem (Computation.BinaryFloat fmt)}
    {x z : ℕ × ℕ} (hl : m.Live [x, z]) (hx : m.store.readBlock x.1 x.2 (2 * (n * n)) = some xs)
    (hz : z.2 < m.store.len z.1) {f : ℝ} (hlo : 1 ≤ f) (hhi : f ≤ 4 * n)
    (sum : ∑ i ∈ Finset.range (2 * (n * n)), (vec xs i).val * (vec xs i).val = f ^ 2)
    (range : 2 * (4 * (n : ℝ)) ^ 2 + 1 ≤ fmt.maxFinite)
    (precision : let N := 2 * (n * n)
      let u := (2 : ℝ)⁻¹ ^ fmt.mantissaBits
      let η := (2 : ℝ) ^ fmt.minExponent / 2
      u ≤ 1 / 32 ∧ η ≤ 1 / 32 ∧ (1 + u) ^ (2 * N) ≤ 17 / 16 ∧
      N * (1 + u) ^ (2 * N) * (2 + u) * η ≤ 1 / 16) :
    let F := Ops.BinaryFinite.wordFormat fmt he
    let v := storedNorm F xs (2 * (n * n))
    Writes .total I τ ((Schur.frobNormStage (O := AutomaticOp)).link T)
      (Env.frame [n] [x, z]) (Store.inBlock z.1 z.2 1)
      (fun out => out.pos = m.pos ∧ out.store.get z.1 z.2 = some v) m ∧
    3 / 4 * f ≤ v.val ∧ v.val ≤ 5 / 4 * f := by
  let F := Ops.BinaryFinite.wordFormat fmt he
  have hz₀ := F.nearest_le 0 F.zero
  simp only [F.decode_zero, sub_self, sub_zero, abs_zero, abs_nonpos_iff] at hz₀
  have h0 : F.decode (F.machine.lit 0) = 0 := by
    simpa only [WordFormat.machine, Rat.cast_zero] using hz₀
  obtain ⟨hu, hη, hg, hd⟩ := precision
  obtain ⟨hs, ha, ⟨hv, hr⟩, bounds⟩ := binaryNorm_word_conditions F.machine F.decode
    (BinaryFinite.machine_mixed fmt he) h0 (vec xs) hlo hhi sum range hu hη hg hd
  exact ⟨normStageWritesOf F I T guarded hl hx hz
    (fun i hi => BinaryFinite.inRange_of_abs_le he (hs i hi))
    (fun i hi => BinaryFinite.inRange_of_abs_le he (ha i hi))
    ⟨hv, BinaryFinite.inRange_of_abs_le he hr⟩, bounds⟩

end NLAlib.SpectralBisection.BinaryPrograms
