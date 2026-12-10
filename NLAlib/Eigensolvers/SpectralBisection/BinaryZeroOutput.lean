/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryStoredScaling
public import NLAlib.Eigensolvers.SpectralBisection.BinaryZeroExecution
public import NLAlib.Eigensolvers.SpectralBisection.ProbabilityTransfer

/-!
# Exact output on a stored zero matrix

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.packed_peak_zero_iff` characterizes the zero arm.
* `NLAlib.SpectralBisection.BinaryPrograms.zero_stores_exact` proves that its literal
  identity and zero words store an exact eigendecomposition.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

variable {K : Type} [Inhabited K]

/-- The packed-component maximum is zero exactly when the supplied matrix decodes to zero. -/
theorem packed_peak_zero_iff (F : WordFormat K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (K × K)) :
    ‖fun q : Fin (2 * (n * n)) => F.decode (vec ((EntryCodec.pair K).packFinMatrix A) q.val)‖ = 0 ↔
      decodeMatrix F.decode A = 0 := by
  let C := EntryCodec.pair K
  let seq (q : Fin (2 * (n * n))) := F.decode (vec (C.packFinMatrix A) q.val)
  change ‖seq‖ = 0 ↔ _
  rw [norm_eq_zero]
  constructor
  · intro h
    have allq (q : ℕ) (hq : q < n * n * C.width) :
        F.decode (vec (C.packFinMatrix A) q) = 0 :=
      congrFun h ⟨q, by rw [Nat.mul_comm 2]; exact hq⟩
    have cs := (C.forall_vec_packFinMatrix_iff A (fun w => F.decode w = 0)).1 allq
    ext i j : 1
    exact Complex.ext (cs i j ⟨0, by change 0 < 2; omega⟩)
      (cs i j ⟨1, by change 1 < 2; omega⟩)
  · intro h
    have cs (i j : Fin n) (z : Fin C.width) : F.decode (C.words (A i j) z) = 0 := by
      have eq := congrFun (congrFun h i) j
      change Fin 2 at z
      fin_cases z
      · exact congrArg Complex.re eq
      · exact congrArg Complex.im eq
    have vals := (C.forall_vec_packFinMatrix_iff A (fun w => F.decode w = 0)).2 cs
    funext q
    exact vals q.val (by simpa only [Nat.mul_comm 2] using q.isLt)

omit [Inhabited K] in
/-- The literal identity/zero write pattern of the zero branch stores an exact
decomposition of the decoded input. The result covers every matrix order. -/
theorem zero_stores_exact (F : WordFormat K) {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K))
    (hA : decodeMatrix F.decode A = 0) (one : (1 : ℝ) ∈ Set.range F.decode)
    {m : Mem K} {u v : ℕ × ℕ}
    (basis : m.store.readBlock u.1 u.2 (2 * (n * n)) = some ((List.range (2 * (n * n))).map
      fun q => if ∃ j < n, q = 2 * (j * n + j) then F.nearest 1 else F.nearest 0))
    (values : m.store.readBlock v.1 v.2 n = some (List.replicate n (F.nearest 0))) :
    StoresApproxDiagonalization F.decode A 0 0 u v m := by
  let M := F.machine
  have hu : m.store.HoldsVec u.1 u.2 (2 * (n * n))
      (fun q => if ∃ j < n, q = 2 * (j * n + j) then M.lit 1 else M.lit 0) := by
    apply Store.holdsVec_iff_readBlock.mpr
    simpa only [M, WordFormat.machine, Rat.cast_one, Rat.cast_zero] using basis
  have hv : m.store.HoldsVec v.1 v.2 n (fun _ => M.lit 0) := by
    apply Store.holdsVec_iff_readBlock.mpr
    simpa [M, WordFormat.machine] using values
  have hb : BottomOutput M n u v m.store := ⟨PairMatrix.holdsEntries_of_holdsVec hu, hv⟩
  let Q := Matrix.of (fun (i j : Fin n) => (if i = j then M.lit 1 else M.lit 0, M.lit 0))
  have exactlit {a : ℝ} (ha : a ∈ Set.range F.decode) : F.decode (F.nearest a) = a := by
    obtain ⟨w, rfl⟩ := ha
    have hx := F.nearest_le (F.decode w) w
    simpa only [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] using hx
  have zero : F.decode (M.lit 0) = 0 := by
    simpa only [M, WordFormat.machine, Rat.cast_zero] using exactlit ⟨F.zero, F.decode_zero⟩
  have unit : F.decode (M.lit 1) = 1 := by
    simpa only [M, WordFormat.machine, Rat.cast_one] using exactlit one
  have identity : decodeMatrix F.decode Q = 1 := by
    ext i j : 1
    by_cases eq : i = j <;>
      simp [decodeMatrix, decodeComplex, Q, Matrix.one_apply, eq, zero, unit] <;> rfl
  refine ⟨⟨Q, fun _ => M.lit 0⟩, ?_, ?_⟩
  · simpa [StoresResult, resultOperands, resultLengths, Q, List.ofFn_const] using hb.readBlocks 0
  · rw [hA, identity]
    constructor <;> simp [zero]

private theorem zeroDriver {O : Type} (F : WordFormat K)
    (I : Interp O ScalarIndex.Queries K) (embed : SampledBinary.Operation → O)
    (T : Table AutomaticOp O ScalarIndex.Queries) (R : ResourceModel O ScalarIndex.Queries)
    (ht : (rangeSafeDriver embed T).wellTyped R (fun _ => .cell) = true)
    (word : I.link (fun o => .inr (embed o)) = SampledBinary.interp F)
    (lit0 : T (Has.inj (ScalarOp.lit 0)) = .inr (embed (base (.lit 0))))
    (lit1 : T (Has.inj (ScalarOp.lit 1)) = .inr (embed (base (.lit 1))))
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) (hA : decodeMatrix F.decode A = 0)
    (one : (1 : ℝ) ∈ Set.range F.decode) (δ p : K) (τ : Tape K) :
    ∃ st, exec (rangeSafeDriver embed T) I R (fun _ => .cell) τ
      ![n, SampledBinary.requestExponent F, SampledBinary.requestExponent F] (memory A δ p) =
        some st ∧ StoresApproxDiagonalization F.decode A 0 0 (3, 0) (4, 0) st.mem ∧
          st.mem.pos = 0 := by
  have ok : F.round 1 = some (F.nearest 1) := by
    obtain ⟨x, hx⟩ := one
    exact dif_pos ⟨x, by rw [hx]⟩
  obtain ⟨s, run, basis, values, pos⟩ := zeroResult F I embed T R ht word lit0 lit1 ok A δ p
    ((packed_peak_zero_iff F A).2 hA) τ (SampledBinary.requestExponent F)
    (SampledBinary.requestExponent F)
  exact ⟨s, run, zero_stores_exact F A hA one (Store.holdsVec_iff_readBlock.mp basis) values, pos⟩

/-- The public scalar program deterministically returns exact eigenpairs of a stored zero
matrix and consumes no samples. -/
theorem run_zero_exact (F : WordFormat K) {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K))
    (hA : decodeMatrix F.decode A = 0) (one : (1 : ℝ) ∈ Set.range F.decode) (δ p : K)
    (τ : Tape K) : ∃ st, run F A δ p τ = some st ∧
      StoresApproxDiagonalization F.decode A 0 0 (3, 0) (4, 0) st.mem ∧ st.mem.pos = 0 :=
  zeroDriver F (SampledBinary.interp F) id (automaticScalarTable.comp scheduleTable)
    SampledBinary.resources automatic_wellTyped rfl rfl rfl A hA one δ p τ

/-- The supplied-kernel program likewise returns an exact eigendecomposition of zero. -/
theorem kernelRun_zero_exact (F : WordFormat K) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (work space : MatrixOp → List ℕ → ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K))
    (hA : decodeMatrix F.decode A = 0) (one : (1 : ℝ) ∈ Set.range F.decode) (δ p : K)
    (τ : Tape K) : ∃ st, kernelRun F mm qr work space A δ p τ = some st ∧
      StoresApproxDiagonalization F.decode A 0 0 (3, 0) (4, 0) st.mem ∧ st.mem.pos = 0 :=
  zeroDriver F (kernelInterp F mm qr) Sum.inl kernelTable (kernelResources work space)
    (automaticKernels_wellTyped work space) rfl rfl rfl A hA one δ p τ

end NLAlib.SpectralBisection.BinaryPrograms
