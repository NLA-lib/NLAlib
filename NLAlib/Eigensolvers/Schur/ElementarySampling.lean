/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.Schur.EigCertification
public import NLAlib.Eigensolvers.ShiftedQR.RoundedSmallEigCertification
public import NLAlib.Ops.TapeLaw
public import NLAlib.Ops.Tactic
public import NLAlib.Ops.LinkWorkspace
public import NLAlib.Ops.Profiles.ElementaryTape
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Elementary disk sampling for the BGS eigensolvers

The lower programs compute a polar sample from two consecutive uniform tape words. The
phase is doubled by addition. The radius is captured before either output coordinate is
written, including when an output aliases the radius operand.

## Main results

* `NLAlib.Schur.ElementarySampling.stmtCost_disk` counts the lower primitive calls.
-/

@[expose] public section

namespace NLAlib.Schur.ElementarySampling

open Ops SmallEig ShiftedQR RealKernels
open ElementaryTape (Operation)

/-- Embed a scalar call in the elementary arithmetic family. -/
def scalarCall (o : ScalarOp) : Operation := .inl (.inl o)
/-- Embed an elementary function call. -/
def elementaryCall (o : ElementaryOp) : Operation := .inl (.inr o)
/-- Read one word from the indicated tape stream. -/
def drawCall (s : ℕ) : Operation := .inr (.inr (.draw s))

/-- Two uniform tape reads, the scaled radius, and the two Cartesian coordinates. -/
def disk (s : ℕ) : Stmt Operation ShiftedQR.Tst := ops% [] (R) → (Z) {
  let W ← alloc 2;
  call (drawCall s) [] () → (W);
  call (drawCall s) [] () → (W[1]);
  call (scalarCall .sqrt) [] (W) → (W);
  call (scalarCall .mul) [] (R, W) → (W);
  call (scalarCall .add) [] (W[1], W[1]) → (W[1]);
  call (elementaryCall .cosPi) [] (W[1]) → (Z);
  call (elementaryCall .sinPi) [] (W[1]) → (Z[1]);
  call (scalarCall .mul) [] (W, Z) → (Z);
  call (scalarCall .mul) [] (W, Z[1]) → (Z[1])
}

/-- Trigonometric error for a coordinate of the unit direction, including rounded phase
doubling. The stored phase seed is in the unit interval. -/
theorem abs_direction_sub_le {u : ℝ} {M : Machine ℝ} (hM : StdModel u id M)
    (E : ElementaryRounding u) {v : ℝ} (hv : |v| ≤ 1) (f : ℝ → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hlip : ∀ x y, |f x - f y| ≤ |x - y|) :
    |E.round (f (Real.pi * M.add v v)) - f (Real.pi * (v + v))| ≤
      u * (1 + 2 * Real.pi) := by
  have hphase : |M.add v v - (v + v)| ≤ u * 2 := by
    have h := hM.add v v
    change |M.add v v - (v + v)| ≤ u * |v + v| at h
    exact h.trans (mul_le_mul_of_nonneg_left ((abs_add_le v v).trans (by linarith)) E.nonneg)
  calc
    _ ≤ |E.round (f (Real.pi * M.add v v)) - f (Real.pi * M.add v v)| +
        |f (Real.pi * M.add v v) - f (Real.pi * (v + v))| := abs_sub_le _ _ _
    _ ≤ u * 1 + |Real.pi * M.add v v - Real.pi * (v + v)| :=
      add_le_add ((E.relative _).trans (mul_le_mul_of_nonneg_left (hf _) E.nonneg)) (hlip _ _)
    _ ≤ u * 1 + Real.pi * (u * 2) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg Real.pi_pos.le]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hphase Real.pi_pos.le)
    _ = _ := by ring

/-- Absolute error of one Cartesian disk coordinate at the stored uniform words. -/
theorem abs_coordinate_sub_le {u : ℝ} {M : Machine ℝ} (hM : StdModel u id M)
    (E : ElementaryRounding u) (hu : u ≤ 1) (r a v : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hv : |v| ≤ 1) (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hlip : ∀ x y, |f x - f y| ≤ |x - y|) :
    |M.mul (M.mul r (M.sqrt a)) (E.round (f (Real.pi * M.add v v))) -
      r * √a * f (Real.pi * (v + v))| ≤ (15 + 2 * Real.pi) * u * |r| := by
  have hu₀ := E.nonneg
  let q := M.sqrt a
  let b := M.mul r q
  let c := E.round (f (Real.pi * M.add v v))
  have hs : |√a| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt ha'
  have heq : |q - √a| ≤ u := (hM.sqrt a ha).trans (by
    simpa using mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg (Real.sqrt_nonneg a)] using hs :
      √a ≤ 1) E.nonneg)
  have hq : |q| ≤ 2 := by
    have h := abs_sub_le q (√a) 0
    simp only [sub_zero] at h
    linarith
  have heb : |b - r * q| ≤ u * (|r| * 2) := by
    have hm : |b - r * q| ≤ u * |r * q| := hM.mul r q
    exact hm.trans (by rw [abs_mul]; gcongr)
  have hb : |b| ≤ 4 * |r| := by
    have h := abs_sub_le b (r * q) 0
    simp only [sub_zero, abs_mul] at h
    nlinarith [mul_le_mul_of_nonneg_left hq (abs_nonneg r),
      mul_le_mul_of_nonneg_right hu (abs_nonneg r)]
  have hd : |b - r * √a| ≤ 3 * u * |r| := by
    have h := abs_sub_le b (r * q) (r * √a)
    rw [← mul_sub, abs_mul] at h
    nlinarith [mul_le_mul_of_nonneg_left heq (abs_nonneg r)]
  have hc : |c| ≤ 2 := by
    let x := f (Real.pi * M.add v v)
    have hx : |x| ≤ 1 := hf _
    have h₁ : |c - x| ≤ u := (E.relative x).trans (by
      simpa using mul_le_mul_of_nonneg_left hx E.nonneg)
    have h := abs_sub_le c x 0
    simp only [sub_zero] at h
    linarith [hf (Real.pi * M.add v v)]
  have hm : |M.mul b c - b * c| ≤ u * |b * c| := hM.mul b c
  have hz := hm.trans (show u * |b * c| ≤ u * (4 * |r| * 2) by rw [abs_mul]; gcongr)
  have hscale : |b * c - r * √a * c| ≤ 3 * u * |r| * 2 := by
    rw [← sub_mul, abs_mul]; gcongr
  have hphase : |r * √a * c - r * √a * f (Real.pi * (v + v))| ≤
      |r| * 1 * (u * (1 + 2 * Real.pi)) := by
    rw [← mul_sub, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs (abs_nonneg r))
      (abs_direction_sub_le hM E hv f hf hlip) (abs_nonneg _) (by positivity)
  change |M.mul b c - _| ≤ _
  linarith [abs_sub_le (M.mul b c) (b * c) (r * √a * f (Real.pi * (v + v))),
    abs_sub_le (b * c) (r * √a * c) (r * √a * f (Real.pi * (v + v)))]

/-- The complex pair assembled by the elementary sampler from its two tape words. -/
noncomputable def diskValue {u : ℝ} (M : Machine ℝ) (E : ElementaryRounding u)
    (r : ℝ) (x : Fin 2 → ℝ) : ℂ :=
  let b := M.mul r (M.sqrt (x 0))
  let θ := Real.pi * M.add (x 1) (x 1)
  ⟨M.mul b (E.round (Real.cos θ)), M.mul b (E.round (Real.sin θ))⟩

/-- A sampler execution reads exactly two words and writes the rounded Cartesian pair. -/
theorem disk_wp {u : ℝ} {M : Machine ℝ} (E : ElementaryRounding u)
    {I : Interp Operation ShiftedQR.Tst ℝ} (s : ℕ)
    (hdraw : I.IsFn .total (drawCall s) (.draw s) AnyOperands)
    (hscalar : ∀ o, I.IsFn .total (scalarCall o) (M.fn o) AnyOperands)
    (hcos : I.IsFn .total (elementaryCall .cosPi)
      (.un fun t => some (E.round (Real.cos (Real.pi * t)))) AnyOperands)
    (hsin : I.IsFn .total (elementaryCall .sinPi)
      (.un fun t => some (E.round (Real.sin (Real.pi * t)))) AnyOperands)
    (τ : Tape ℝ) (m : Mem ℝ) (a z : ℕ × ℕ) (r : ℝ)
    (hr : m.store.get a.1 a.2 = some r) (hz : z.2 + 2 ≤ m.store.len z.1) :
    Wp .total I τ (disk s) (Env.frame [] [a,z]) (fun m' =>
      let w := diskValue M E r (Tape.windowFn τ s m.pos 2)
      m'.pos = m.pos + 2 ∧ m'.store.get z.1 z.2 = some w.re ∧
      m'.store.get z.1 (z.2 + 1) = some w.im) m := by
  have haLive := Store.lt_length_of_get hr
  have hzLive : z.1 < m.store.length := Store.lt_length_of_lt_len (by omega : z.2 < _)
  let b := m.store.length
  let x := τ m.pos s
  let y := τ (m.pos + 1) s
  let t := M.add y y
  let q := M.mul r (M.sqrt x)
  let c := E.round (Real.cos (Real.pi * t))
  let v := E.round (Real.sin (Real.pi * t))
  refine wp_alloc rfl ?_
  refine wp_seq (wp_call_draw hdraw (z := (b,0)) rfl rfl rfl trivial ?_ ?_)
  · simp [b]
  refine wp_seq (wp_call_draw hdraw (z := (b,1)) rfl rfl rfl trivial ?_ ?_)
  · store_simp [b]
  refine wp_seq (wp_call_un (hscalar .sqrt) (x := (b,0)) (z := (b,0))
    rfl rfl rfl trivial (a := x) ?_ rfl ?_ ?_)
  · store_simp [b, x]
  · store_simp [b]
  refine wp_seq (wp_call_bin (hscalar .mul) (x := a) (y := (b,0)) (z := (b,0))
    rfl rfl rfl trivial (a := r) (b := M.sqrt x) ?_ ?_ rfl ?_ ?_)
  · store_simp [b, hr]
  · store_simp [b, x]
  · store_simp [b]
  refine wp_seq (wp_call_bin (hscalar .add) (x := (b,1)) (y := (b,1)) (z := (b,1))
    rfl rfl rfl trivial (a := y) (b := y) ?_ ?_ rfl ?_ ?_)
  · store_simp [b, y]
  · store_simp [b, y]
  · store_simp [b]
  refine wp_seq (wp_call_un hcos (x := (b,1)) (z := z) rfl rfl rfl trivial
    (a := t) ?_ rfl ?_ ?_)
  · store_simp [b, t]
  · store_simp [b]
  refine wp_seq (wp_call_un hsin (x := (b,1)) (z := (z.1,z.2+1)) rfl rfl rfl trivial
    (a := t) ?_ rfl ?_ ?_)
  · store_simp [b, t]
  · store_simp [b]
  refine wp_seq (wp_call_bin (hscalar .mul) (x := (b,0)) (y := z) (z := z)
    rfl rfl rfl trivial (a := q) (b := c) ?_ ?_ rfl ?_ ?_)
  · store_simp [b, q]
  · store_simp [b, c]
  · store_simp [b]
  refine wp_call_bin (hscalar .mul) (x := (b,0)) (y := (z.1,z.2+1)) (z := (z.1,z.2+1))
    rfl rfl rfl trivial (a := q) (b := v) ?_ ?_ rfl ?_ ?_
  · store_simp [b, q]
  · store_simp [b, v]
  · store_simp [b]
  refine ⟨rfl, ?_, ?_⟩ <;> dsimp only <;>
    store_simp [b, diskValue, q, c, v, t, x, y, Tape.windowFn, Fin.val_zero, Fin.val_one,
      Nat.add_zero]

private theorem roundedFn_un {u : ℝ} (E : ElementaryRounding u) (o : ElementaryOp)
    (f : ℝ → ℝ) (h : o.fn = .un (fun x => some (f x))) :
    o.roundedFn E = .un (fun x => some (E.round (f x))) := by
  unfold ElementaryOp.roundedFn
  rw [h]
  dsimp only [BlockFn.un]
  congr 1
  funext d w xs
  rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · rfl
  · rcases a with _ | ⟨x, _ | ⟨y, a⟩⟩ <;> rfl
  · rcases a with _ | ⟨x, _ | ⟨y, a⟩⟩ <;> rfl

/-- Under the registered arithmetic contracts, the written pair is the rounded disk value
at the next two tape positions. The radius and output buffers may alias. -/
theorem disk_wp_model {r b : ℕ} {P : Problem ℝ r b} {u : ℝ} {M : Machine ℝ}
    {hM : StdModel u id M} {E : ElementaryRounding u} {price : ElementaryOp → ℕ+}
    {d : Fin r → ℕ} {X : P.Input d} {I : Interp Operation ShiftedQR.Tst ℝ}
    (hI : (ElementaryTape.model P M hM E price).contracts d X I) (s : ℕ) (τ : Tape ℝ)
    (m : Mem ℝ) (a z : ℕ × ℕ) (radius : ℝ) (hr : m.store.get a.1 a.2 = some radius)
    (hz : z.2 + 2 ≤ m.store.len z.1) :
    Wp .total I τ (disk s) (Env.frame [] [a,z]) (fun m' =>
      let w := diskValue M E radius (Tape.windowFn τ s m.pos 2)
      m'.pos = m.pos + 2 ∧ m'.store.get z.1 z.2 = some w.re ∧
      m'.store.get z.1 (z.2 + 1) = some w.im) m := by
  apply disk_wp E s (hI.1 (drawCall s)) (fun o => hI.1 (scalarCall o)) _ _ τ m a z radius hr hz
  · have h : I.IsFn .total (elementaryCall .cosPi) (ElementaryOp.cosPi.roundedFn E)
        AnyOperands := hI.1 _
    rwa [roundedFn_un E .cosPi (fun t => Real.cos (Real.pi * t)) rfl] at h
  · have h : I.IsFn .total (elementaryCall .sinPi) (ElementaryOp.sinPi.roundedFn E)
        AnyOperands := hI.1 _
    rwa [roundedFn_un E .sinPi (fun t => Real.sin (Real.pi * t)) rfl] at h

/-- Distance from the uniform polar reference point at the same two unit-interval seeds. -/
theorem norm_diskValue_sub_le {u : ℝ} {M : Machine ℝ} (hM : StdModel u id M)
    (E : ElementaryRounding u) (hu : u ≤ 1) (r : ℝ) (x : Fin 2 → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc 0 1) :
    ‖diskValue M E r x - polarDisk 0 r x‖ ≤ 2 * (15 + 2 * Real.pi) * u * |r| := by
  have hv : |x 1| ≤ 1 := by rw [abs_of_nonneg (hx 1).1]; exact (hx 1).2
  have hc := abs_coordinate_sub_le hM E hu r (x 0) (x 1) (hx 0).1 (hx 0).2 hv
    Real.cos Real.abs_cos_le_one Real.abs_cos_sub_cos_le
  have hs := abs_coordinate_sub_le hM E hu r (x 0) (x 1) (hx 0).1 (hx 0).2 hv
    Real.sin Real.abs_sin_le_one Real.abs_sin_sub_sin_le
  have angle : 2 * Real.pi * x 1 = Real.pi * (x 1 + x 1) := by ring
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [diskValue, polarDisk, zero_add, Complex.sub_re, Complex.sub_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, angle]
  linarith

open MeasureTheory in
/-- The elementary shift inherits the disk avoidance bound with its rounding error added
to the exclusion radius, even if the coordinate errors are correlated. -/
theorem measureReal_diskValue_bad_le {u : ℝ} {M : Machine ℝ} (hM : StdModel u id M)
    (E : ElementaryRounding u) (hu : u ≤ 1) {k N : ℕ} (c : Fin k → ℂ) (e : Fin N → ℂ)
    {r η err : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (he : 2 * (15 + 2 * Real.pi) * u * |r| ≤ err)
    (hsep : ∀ i j, e i ≠ e j → 2 * (η + err + r) ≤ ‖e i - e j‖) :
    (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ).restrict (Set.Icc 0 1)).real
      {x | (∃ j, x j ∉ Set.Icc (0 : ℝ) 1) ∨
        ∃ j i, ‖c j + diskValue M E r x - e i‖ < η} ≤ k * ((η + err) / r) ^ 2 := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := ⟨by simp⟩
  have hu₀ := E.nonneg
  have herr : 0 ≤ err := (by positivity : 0 ≤ 2 * (15 + 2 * Real.pi) * u * |r|).trans he
  refine (measureReal_mono ?_).trans
    (measureReal_polarDisk_bad_le c e hr (add_nonneg hη herr) hsep)
  intro x hx
  by_cases h : ∃ j, x j ∉ Set.Icc (0 : ℝ) 1
  · exact Or.inl h
  · obtain ⟨j, i, hji⟩ := hx.resolve_left h
    have hd := (norm_diskValue_sub_le hM E hu r x (by simpa using h)).trans he
    refine Or.inr ⟨j, i, ?_⟩
    have eqn : c j + polarDisk 0 r x - e i =
        (c j + diskValue M E r x - e i) + (polarDisk 0 r x - diskValue M E r x) := by abel
    rw [eqn]
    exact (norm_add_le _ _).trans_lt
      (add_lt_add_of_lt_of_le hji (by rwa [norm_sub_rev]))

/-- Replace every polar call, retaining the scalar, index and sample operations. -/
def table (s : ℕ) : Table SmallEigOp Operation ShiftedQR.Tst
  | .inl o => .inr (scalarCall o)
  | .inr (.inl o) => .inr (.inr (.inl o))
  | .inr (.inr (.inl (.draw k))) => .inr (drawCall k)
  | .inr (.inr (.inr .polar)) => .inl ⟨0, 1, 1, disk s⟩

/-- SmallEig inverse iteration with elementary sampling at every reached call. -/
def inverseIteration (sU sG : ℕ) := (smallEigProgram sG).link (table sU)

/-- Shifted QR with elementary sampling in the outer iteration and SmallEig leaf. -/
def shiftedQR (sU sG : ℕ) := (shqrSmallEigProgram sG).link (table sU)

/-- Dense Schur with elementary sampling throughout the linked program. -/
def schur (sU sG : ℕ) :=
  (schurPipelineProgram frobNormStage (ginibrePerturb sG) hessenbergReduceQ
    (roundedShQRSchur sG)).link (table sU)

/-- Dense eigendecomposition with elementary sampling in its Schur stage. -/
def eigen (sU sG : ℕ) :=
  (eigSolverProgram (denseSchur sG) triEigvecStage).link (table sU)

-- Kernel reduction traverses the full nested solver including its linked sampling frames.
set_option maxRecDepth 100000 in
/-- The linked program passes the storage and primitive-signature check of the relative model. -/
theorem inverseIteration_wellTyped (sU sG : ℕ) {u : ℝ} (M : Machine ℝ) (hM : StdModel u id M)
    (E : ElementaryRounding u) (price : ElementaryOp → ℕ+) :
    (inverseIteration sU sG).wellTyped
      (ElementaryTape.resources M hM E price) (fun _ => .cell) =
      true := by kernel_rfl

-- Kernel reduction traverses the full nested solver including its linked sampling frames.
set_option maxRecDepth 100000 in
/-- The linked program passes the storage and primitive-signature check of the relative model. -/
theorem shiftedQR_wellTyped (sU sG : ℕ) {u : ℝ} (M : Machine ℝ) (hM : StdModel u id M)
    (E : ElementaryRounding u) (price : ElementaryOp → ℕ+) :
    (shiftedQR sU sG).wellTyped
      (ElementaryTape.resources M hM E price) (fun _ => .cell) =
      true := by kernel_rfl

-- Kernel reduction traverses the full nested solver including its linked sampling frames.
set_option maxRecDepth 100000 in
/-- The linked program passes the storage and primitive-signature check of the relative model. -/
theorem schur_wellTyped (sU sG : ℕ) {u : ℝ} (M : Machine ℝ) (hM : StdModel u id M)
    (E : ElementaryRounding u) (price : ElementaryOp → ℕ+) :
    (schur sU sG).wellTyped
      (ElementaryTape.resources M hM E price) (fun _ => .cell) =
      true := by kernel_rfl

-- Kernel reduction traverses the full nested solver including its linked sampling frames.
set_option maxRecDepth 100000 in
/-- The linked program passes the storage and primitive-signature check of the relative model. -/
theorem eigen_wellTyped (sU sG : ℕ) {u : ℝ} (M : Machine ℝ) (hM : StdModel u id M)
    (E : ElementaryRounding u) (price : ElementaryOp → ℕ+) :
    (eigen sU sG).wellTyped
      (ElementaryTape.resources M hM E price) (fun _ => .cell) =
      true := by kernel_rfl

/-- Primitive call counts per polar sample, independent of the radius and output offsets. -/
theorem stmtCost_disk (s : ℕ) (idx : List ℕ) :
    stmtCost (disk s) idx =
      2 • Count.one (drawCall s) [] + Count.one (scalarCall .sqrt) [] +
      3 • Count.one (scalarCall .mul) [] + Count.one (scalarCall .add) [] +
      Count.one (elementaryCall .cosPi) [] + Count.one (elementaryCall .sinPi) [] := by
  simp [disk, stmtCost, Stmt.alloc, useCost, IExp.evalList, two_nsmul, three_nsmul]
  abel

/-- Work of the sampler's primitive calls at the imported model prices. -/
theorem primitiveWork_disk {u : ℝ} (M : Machine ℝ) (hM : StdModel u id M)
    (E : ElementaryRounding u) (price : ElementaryOp → ℕ+) (s : ℕ) (idx : List ℕ) :
    let L := ElementaryTape.resources M hM E price
    Count.lift (Sum.elim L.operationWork L.queryWork) (stmtCost (disk s) idx) =
      7 + (price .cosPi : ℕ) + (price .sinPi : ℕ) := by
  dsimp only
  rw [stmtCost_disk]
  simp only [map_add, map_nsmul, Count.one, Count.lift_single, one_smul]
  rfl

/-- A whole linked solver needs at most two additional scratch cells at its peak. -/
theorem stmtPeak_link_le (s : ℕ) (p : Stmt SmallEigOp ShiftedQR.Tst) (idx : List ℕ) :
    stmtPeak (fun _ _ => 0) (p.link (table s)) idx ≤ stmtPeak (fun _ _ => 0) p idx + 2 := by
  apply stmtPeak_link_le_zero_add
  intro o impl himpl off
  rcases o with o | (o | (o | o))
  · cases himpl
  · cases himpl
  · cases o; cases himpl
  · cases o
    cases himpl
    simp [disk, stmtPeak, Stmt.alloc, IExp.eval, IExp.evalList,
      StorageFormat.cell, StorageFormat.bytes]

/-- Whole-run resource bounds for any of the linked eigensolvers. Structural instructions
are priced in the lower program, including allocation, addressing and frames. -/
theorem exec_resources {r b : ℕ} (p : Program SmallEigOp ShiftedQR.Tst r b)
    {u : ℝ} (M : Machine ℝ) (hM : StdModel u id M) (E : ElementaryRounding u)
    (price : ElementaryOp → ℕ+) (s : ℕ) (I : Interp Operation ShiftedQR.Tst ℝ)
    (formats : Fin b → StorageFormat) (τ : Tape ℝ) (d : Fin r → ℕ) (m : Mem ℝ)
    (st : St (Operation ⊕ Bookkeeping) ShiftedQR.Tst ℝ)
    (run : exec (p.link (table s)) I
      (ElementaryTape.resources M hM E price)
      formats τ d m = some st) :
    let L := ElementaryTape.resources M hM E price
    L.work st.cost ≤ L.work (staticCost (p.link (table s)) d) ∧
    st.peak ≤ staticPeak smallEigResources p d + 2 := by
  obtain ⟨hc, hp⟩ := exec_static run
  refine ⟨ResourceModel.work_mono _ hc, hp.trans ?_⟩
  rw [staticPeak_eq, staticPeak_eq,
    (ElementaryTape.resources M hM E price).queryReserve_of_zero (fun _ _ => rfl),
    smallEigResources.queryReserve_of_zero (fun _ _ => rfl), Nat.add_zero, Nat.add_zero]
  have hw : (ElementaryTape.family M hM E price).workspace =
      fun _ _ => 0 := by
    funext o ds
    rcases o with (o | o) | (o | o) <;> rfl
  change stmtPeak (ElementaryTape.family M hM E price).workspace _ _ ≤ _
  rw [hw]
  exact stmtPeak_link_le s p.body _

end NLAlib.Schur.ElementarySampling
