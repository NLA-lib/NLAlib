/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.SpectralRoutines
public import NLAlib.Ops.Logic.Allocation
public import NLAlib.Ops.Logic.Loop
public import NLAlib.Ops.Logic.Functional

/-!
# Exact execution of the local spectral kernels

Column-major input and output blocks may start at arbitrary offsets.
The spectral kernel supplies a thin SVD. Every reciprocal, zero test,
transpose and dense product is executed by the program.

## Main results

* `NLAlib.SpectralKernels.transpose_writes` transposes the stored block.
* `NLAlib.SpectralKernels.pseudoinverse_writes` computes the Moore–Penrose inverse.
* `NLAlib.SpectralKernels.truncate_writes` returns the requested truncated SVD.
-/

@[expose] public section

namespace NLAlib.SpectralKernels

open Ops Ops.RealKernels
open scoped Matrix

local notation "C" => EntryCodec.scalar ℝ
local notation "Op" => DenseSpectralOracleOp
local notation "MachineR" => Interp Op CmpTst ℝ

/-- Exact local contracts used by the reconstruction and truncation code. -/
structure ExactLocal (I : MachineR) : Prop where
  /-- Exact scalar instructions. -/
  scalar (o : ScalarOp) :
    I.IsFn .total (Has.inj o) (exactMachine.fn o) AnyOperands
  /-- Dense matrix products. -/
  product : I.IsFn .total (Has.inj ProductOp.mul)
    (matrixMulFn C (fun A B => A * B)) AnyOperands
  /-- Thin SVD of a stored block. -/
  svd : I.IsFn .total (Has.inj SpectralOp.svd) thinSVD AnyOperands
  /-- Exact comparison tests. -/
  cmp : IsCmp id I

variable {m n l p : ℕ} {s t : Mem ℝ} {b o z : ℕ}

/-- Column-major storage of a real matrix at a word offset. -/
def Stored (s : Mem ℝ) (b o : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  s.store.readBlock b o (m * n) = some ((C).packFinMatrix X)

variable {X : Matrix (Fin m) (Fin n) ℝ}

theorem Stored.get (h : Stored s b o X) (i : Fin m) (j : Fin n) :
    s.store.get b (o + (j * m + i)) = some (X i j) := by
  have hi := Idx.add_lt_mul j.isLt i.isLt
  have he := (Store.readBlock_eq_some_iff.mp h).2 _ (by rwa [mul_comm m n] : j * m + i < m * n)
  have hv := (C).vec_packFinMatrix X i j ⟨0, Nat.zero_lt_one⟩
  simp [EntryCodec.scalar, vec, List.getD_eq_getElem?_getD, hi] at hv
  rw [he]
  simpa [EntryCodec.scalar, hi] using congrArg some hv

theorem Stored.of_get (h : ∀ i : Fin m, ∀ j : Fin n,
    s.store.get b (o + (j * m + i)) = some (X i j)) : Stored s b o X := by
  refine Store.readBlock_eq_some_iff.mpr ⟨by simp [EntryCodec.scalar, mul_comm], ?_⟩
  intro k hk
  rw [mul_comm] at hk
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at hk)
  let i : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
  let j : Fin n := ⟨k / m, (Nat.div_lt_iff_lt_mul hm).mpr hk⟩
  have e : k = j.val * m + i.val := by
    rw [mul_comm, add_comm]; exact (Nat.mod_add_div _ _).symm
  rw [e, h]
  have hv := (C).vec_packFinMatrix X i j ⟨0, Nat.zero_lt_one⟩
  have hi := Idx.add_lt_mul j.isLt i.isLt
  simp [EntryCodec.scalar, vec, List.getD_eq_getElem?_getD, hi] at hv
  simpa [EntryCodec.scalar, hi] using congrArg some hv.symm

theorem Stored.keep (h : Stored s b o X) {F : Fp} (e : s.store.EqOff F t.store)
    (hd : ∀ i, ¬F b i) : Stored t b o X := by
  exact Stored.of_get fun i j => (e.get_eq (hd _)).trans (h.get i j)

theorem Stored.extend (h : Stored s b o X) {u : Store ℝ}
    (e : Store.Below s.store.length s.store u) (hb : b < s.store.length) :
    Stored ⟨u, s.pos⟩ b o X :=
  (e.readBlock hb _ _).trans h

variable {I : MachineR} {τ : Tape ℝ} {ρ : Env} {e : IExp} {body : Stmt Op CmpTst}

private theorem fill {N : ℕ} (hn : e.eval ρ.idx = some N) {F : Fp}
    (region : Fin N → Fp) (result : Fin N → Store ℝ → Prop)
    (hsub : ∀ i, region i ≤ F)
    (hdisj : ∀ i j, i ≠ j → Fp.Disj (region i) (region j))
    (hread : ∀ i, Store.ReadsOnly (region i) (result i))
    (step : ∀ i : Fin N, ∀ t : Mem ℝ, s.store.EqOff F t.store →
      Writes .total I τ body (ρ.pushIdx i) (region i)
        (fun u => u.pos = t.pos ∧ result i u.store) t) :
    Writes .total I τ (.loop e body) ρ F
      (fun u => u.pos = s.pos ∧ ∀ i, result i u.store) s := by
  refine (writes_loop hn (fun _ => F) (fun _ _ => le_rfl)
    (fun k t => t.pos = s.pos ∧ ∀ i : Fin N, i.val < k → result i t.store)
    ⟨rfl, by simp⟩ ?_).mono le_rfl (fun _ _ h => ⟨h.1, fun i => h.2 i i.isLt⟩)
  intro k hk t he ht
  refine (step ⟨k, hk⟩ t he).mono (hsub _) ?_
  rintro u hu ⟨hp, hr⟩
  refine ⟨hp.trans ht.1, fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
  · exact hu.keep (hread i) (hdisj _ _ (by simp [Fin.ext_iff]; omega)) (ht.2 i hi)
  · exact (Fin.ext (show k = i.val from hi.symm) : (⟨k, hk⟩ : Fin N) = i) ▸ hr

private def line (b : ℕ) (f : Fin m → ℕ) : Fp :=
  fun b' k => b' = b ∧ ∃ i, k = f i

private def entries (b : ℕ) (f : Fin m → ℕ) (a : Fin m → ℝ) (u : Store ℝ) :=
  ∀ i, u.get b (f i) = some (a i)

private theorem fillLine (hn : e.eval ρ.idx = some m) (f : Fin m → ℕ) (a : Fin m → ℝ)
    (hf : Function.Injective f)
    (step : ∀ i : Fin m, ∀ t : Mem ℝ, s.store.EqOff (line b f) t.store →
      Writes .total I τ body (ρ.pushIdx i) (Store.inBlock b (f i) 1)
        (fun u => u.pos = t.pos ∧ u.store.get b (f i) = some (a i)) t) :
    Writes .total I τ (.loop e body) ρ (line b f)
      (fun u => u.pos = s.pos ∧ entries b f a u.store) s := by
  refine fill hn (fun i => Store.inBlock b (f i) 1)
    (fun i u => u.get b (f i) = some (a i)) ?_ ?_ ?_ step
  · rintro i b' k ⟨rfl, h, h'⟩
    exact ⟨rfl, i, by omega⟩
  · rintro i j hij _ k ⟨_, h, h'⟩ ⟨_, g, g'⟩
    exact hij (hf (by omega))
  · intro i u v he hu
    exact (he _ _ ⟨rfl, le_rfl, by omega⟩).trans hu

private theorem readLine (f : Fin m → ℕ) (a : Fin m → ℝ) :
    Store.ReadsOnly (line b f) (entries b f a) :=
  fun _ _ he h i => (he _ _ ⟨rfl, i, rfl⟩).trans (h i)

/-- Copy the transpose, including a rectangular block at nonzero offsets. -/
theorem transpose_writes (h : ExactLocal I) (hx : Stored s b o X)
    {w : ℕ} (hne : b ≠ z) (hz : w + n * m ≤ s.store.len z) :
    Writes .total I τ transpose.body (Env.frame [m, n] [(b, o), (z, w)])
      (Store.inBlock z w (n * m)) (fun t => t.pos = s.pos ∧ Stored t z w Xᴴ) s := by
  let f := fun (j : Fin n) (i : Fin m) => w + (i.val * n + j.val)
  refine (fill (N := n) (F := Store.inBlock z w (n * m)) (s := s) rfl
    (fun j => line z (f j)) (fun j => entries z (f j) (fun i => X i j))
    ?_ ?_ (fun _ => readLine _ _) ?_).mono le_rfl ?_
  · rintro j _ k ⟨rfl, i, rfl⟩
    have hi := Idx.add_lt_mul i.isLt j.isLt
    rw [mul_comm m n] at hi
    exact ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
  · rintro j k hj _ _ ⟨_, i, rfl⟩ ⟨_, l, he⟩
    have eq := congrArg (· % n) (Nat.add_left_cancel he)
    rw [Idx.mod_add j.isLt, Idx.mod_add k.isLt] at eq
    exact hj (Fin.ext eq)
  · intro j t ht
    refine fillLine rfl (f j) _ ?_ ?_
    · intro i l he
      have eq := congrArg (· / n) (Nat.add_left_cancel he)
      rw [Idx.div_add j.isLt, Idx.div_add j.isLt] at eq
      exact Fin.ext eq
    intro i u hu
    have hg := (hx.keep ht (by simp [Store.inBlock, hne])).keep hu (by simp [line, hne])
    refine writes_call_un (g := fun a => some a) (h.scalar .copy)
      (x := (b, o + (j * m + i))) (z := (z, f j i)) ?_ ?_ trivial (hg.get i j) rfl ?_
    · simp [Operand.evalList, Operand.eval, IExp.eval, Env.frame, Env.pushIdx, add_assoc]
    · simp [Operand.evalList, Operand.eval, IExp.eval, Env.frame, Env.pushIdx, add_assoc, f]
    change f j i < u.store.len z
    rw [hu.len_eq, ht.len_eq]
    have hi := Idx.add_lt_mul i.isLt j.isLt
    rw [mul_comm m n] at hi
    exact lt_of_lt_of_le (Nat.add_lt_add_left hi _) hz
  · intro u _ hu
    exact ⟨hu.1, Stored.of_get fun i j => by simpa [f] using hu.2 i j⟩

/-- The local hypotheses follow from the spectral oracle model at any work prices. -/
theorem exactLocal_of_contracts {r a : ℕ} {D : Inputs ℝ r a}
    {u v : (Fin r → ℕ) → ℕ}
    {A : (d : Fin r → ℕ) → D.Unstored d → Matrix (Fin (u d)) (Fin (v d)) ℝ}
    {cost : Standard.Costing} {vw vs : LevelTwoOp → List ℕ → ℕ}
    {w sc : ProductOp → List ℕ → ℕ} {fw fs : FactorOp → List ℕ → ℕ}
    {sv st : SpectralOp → List ℕ → ℕ} {ow os : BatchedOperatorOp → List ℕ → ℕ}
    {d : Fin r → ℕ} {x : D.problem.Input d}
    (h : (denseSpectralOracle D A cost vw vs w sc fw fs sv st ow os).contracts d x I) :
    ExactLocal I :=
  ⟨fun o => h.1 (Has.inj o), h.1 (Has.inj ProductOp.mul), h.1 (Has.inj SpectralOp.svd),
    Functional.isCmpWithAdm h⟩

variable {ds : List IExp} {ins outs : List Operand}

/-- Exact product of two stored matrices. -/
theorem product_writes (h : ExactLocal I) {B : Matrix (Fin n) (Fin l) ℝ}
    {a u w : ℕ} (hx : Stored s b o X) (hy : Stored s a u B)
    (hd : IExp.evalList ρ.idx ds = some [m, n, l])
    (ha : Operand.evalList ρ ins = some [(b, o), (a, u)])
    (hb : Operand.evalList ρ outs = some [(z, w)])
    (hl : s.Live [(b, o), (a, u), (z, w)]) (hz : w + m * l ≤ s.store.len z) :
    Writes .total I τ (.call (Has.inj ProductOp.mul) ds ins outs) ρ
      (Store.inBlock z w (m * l)) (fun t => t.pos = s.pos ∧ Stored t z w (X * B)) s := by
  unfold Stored at *
  refine writes_call_fn1 h.product (xs := [(C).packFinMatrix X, (C).packFinMatrix B])
    (z := (z, w)) hd ha hb rfl ?_ trivial hl ?_ ?_ ?_ hz
  · simp [matrixMulFn, EntryCodec.scalar, mul_comm]
  · simp only [matrixMulFn, Mem.readBlocks, mul_one,
      mul_comm n m, mul_comm l n, hx, hy]
    rfl
  · simp [matrixMulFn]
  · simp [EntryCodec.scalar, mul_comm]

/-- Thin dimension of a finite matrix. -/
abbrev thin (m n : ℕ) := min (Fintype.card (Fin m)) (Fintype.card (Fin n))

/-- Write $\mathsf{svdU}(\mathbf{X})$, the singular values and
$\mathsf{svdV}(\mathbf{X})$ into three consecutive buffers. -/
theorem svd_writes (h : ExactLocal I) (hx : Stored s b o X)
    (hd : IExp.evalList ρ.idx ds = some [m, n])
    (ha : Operand.evalList ρ ins = some [(b, o)])
    (hb : Operand.evalList ρ outs = some [(z, 0), (z + 1, 0), (z + 2, 0)])
    (hl : b < s.store.length) (hz : z + 2 < s.store.length)
    (hu : m * thin m n ≤ s.store.len z) (hs : thin m n ≤ s.store.len (z + 1))
    (hv : n * thin m n ≤ s.store.len (z + 2)) :
    Writes .total I τ (.call (Has.inj SpectralOp.svd) ds ins outs) ρ (Fp.above z)
      (fun t => t.pos = s.pos ∧ Stored t z 0 (svdU X) ∧
        (∀ i < thin m n, t.store.get (z + 1) i = some (singularValues X i)) ∧
        Stored t (z + 2) 0 (svdV X)) s := by
  unfold Stored at *
  refine (writes_call_fn h.svd (xs := [(C).packFinMatrix X])
    (ys := [(C).packFinMatrix (svdU X), (List.range (min m n)).map (singularValues X),
      (C).packFinMatrix (svdV X)]) hd ha hb rfl trivial ?_ ?_ ?_ ?_ ?_ ?_).mono ?_ ?_
  · simp [thinSVD, Fp.Apart, Fp.blocks, Fp.Disj, Store.inBlock]; grind
  · simp [Mem.Live]; omega
  · simp [thinSVD, Mem.readBlocks, hx]
  · simp [thinSVD]
  · simp [thinSVD, EntryCodec.scalar, mul_comm]
  · simpa [thinSVD, Mem.Room, thin] using And.intro hu (And.intro hs hv)
  · apply Fp.blocks_le_above
    simp
  · rintro t _ ⟨hp, ht⟩
    simp only [thinSVD, Mem.readBlocks_cons_eq_some, List.cons.injEq] at ht
    obtain ⟨_, _, h₁, ⟨_, _, h₂, ⟨_, _, h₃, _, rfl⟩, rfl⟩, rfl, rfl, rfl, _⟩ := ht
    refine ⟨hp, by simpa using h₁, ?_, by simpa using h₃⟩
    intro i hi
    simp only [thin, Fintype.card_fin, lt_min_iff] at hi
    have hi' : i < min m n := lt_min hi.1 hi.2
    simpa [hi'] using (Store.readBlock_eq_some_iff.mp h₂).2 i hi'

private theorem writeColumns (hn : e.eval ρ.idx = some n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (step : ∀ j : Fin n, ∀ t : Mem ℝ, s.store.EqOff (Store.inBlock b 0 (m * n)) t.store →
      Writes .total I τ body (ρ.pushIdx j) (line b (fun i : Fin m => j * m + i))
        (fun u => u.pos = t.pos ∧ entries b (fun i => j * m + i) (fun i => A i j) u.store) t) :
    Writes .total I τ (.loop e body) ρ (Store.inBlock b 0 (m * n))
      (fun u => u.pos = s.pos ∧ Stored u b 0 A) s := by
  refine (fill hn (fun j => line b (fun i : Fin m => j * m + i))
    (fun j => entries b (fun i => j * m + i) (fun i => A i j))
    ?_ ?_ (fun _ => readLine _ _) step).mono le_rfl ?_
  · rintro j _ k ⟨rfl, i, rfl⟩
    exact ⟨rfl, Nat.zero_le _, by simpa [mul_comm] using Idx.add_lt_mul j.isLt i.isLt⟩
  · rintro j k hj _ _ ⟨_, i, rfl⟩ ⟨_, l, he⟩
    have eq := congrArg (· / m) he
    rw [Idx.div_add i.isLt, Idx.div_add l.isLt] at eq
    exact hj (Fin.ext eq)
  · intro u _ hu
    exact ⟨hu.1, Stored.of_get fun i j => by simpa using hu.2 j i⟩

private theorem fillCol (hn : e.eval ρ.idx = some m) (j : ℕ) (a : Fin m → ℝ)
    (step : ∀ i : Fin m, ∀ t : Mem ℝ, s.store.EqOff (line b (fun i : Fin m => j * m + i)) t.store →
      Writes .total I τ body (ρ.pushIdx i) (Store.inBlock b (j * m + i) 1)
        (fun u => u.pos = t.pos ∧ u.store.get b (j * m + i) = some (a i)) t) :
    Writes .total I τ (.loop e body) ρ (line b (fun i : Fin m => j * m + i))
      (fun u => u.pos = s.pos ∧ entries b (fun i => j * m + i) a u.store) s :=
  fillLine hn _ a (fun _ _ he => Fin.ext (Nat.add_left_cancel he)) step

private theorem zeroColumn {out : Operand} (h : ExactLocal I) (j : Fin l)
    (hn : e.eval ρ.idx = some n)
    (ho : ∀ i, Operand.eval (ρ.pushIdx i) out = some (b, j * n + i))
    (hc : n * l ≤ s.store.len b) :
    Writes .total I τ (.loop e (.call (Has.inj (ScalarOp.lit 0)) [] [] [out])) ρ
      (line b (fun i : Fin n => j * n + i))
      (fun u => u.pos = s.pos ∧ entries b (fun i : Fin n => j * n + i) (fun _ => 0) u.store) s := by
  refine fillCol hn j.val _ ?_
  intro i w hw
  have hs : I.IsFn .total (Has.inj (ScalarOp.lit 0)) (.const 0) AnyOperands := by
    simpa [Machine.fn, exactMachine] using h.scalar (.lit 0)
  refine writes_call_const hs (z := (b, j * n + i)) (ho i) trivial ?_
  rw [hw.len_eq]
  rw [mul_comm] at hc
  exact lt_of_lt_of_le (Idx.add_lt_mul j.isLt i.isLt) hc

private theorem minus_min (m n : ℕ) : m - (m - n) = min m n := by omega

/-- Exact execution of the guarded pseudoinverse, with no rank hypothesis. -/
theorem pseudoinverse_writes (h : ExactLocal I) (hx : Stored s b o X)
    (hb : b < s.store.length) (hz : z < s.store.length) (hc : n * m ≤ s.store.len z) :
    Writes .total I τ pseudoinverse.body (Env.frame [m, n] [(b, o), (z, 0)])
      (Store.inBlock z 0 (n * m)) (fun t => t.pos = s.pos ∧ Stored t z 0 (pinv X)) s := by
  let a := s.store.length
  let d := thin m n
  have hd : m - (m - n) = d := by simp [d, thin, minus_min]
  allocs_preserving [m * d, d, n * d, m * d, n * d]
  · simp [IExp.evalList, IExp.eval, hd]
  · intro u v pos he hp
    exact ⟨hp.1, (he.readBlock hz _ _).trans hp.2⟩
  intro u hu hl he
  change u.length = a + 5 at hu
  have h₀ : u.len a = m * d := hl 0 (by simp)
  have h₁ : u.len (a + 1) = d := hl 1 (by simp)
  have h₂ : u.len (a + 2) = n * d := hl 2 (by simp)
  have h₃ : u.len (a + 3) = m * d := hl 3 (by simp)
  have h₄ : u.len (a + 4) = n * d := hl 4 (by simp)
  change b < a at hb
  change z < a at hz
  refine (svd_writes (z := a) h (hx.extend he hb) rfl rfl rfl
    (by change b < u.length; omega) (by change a + 2 < u.length; omega)
    h₀.ge h₁.ge h₂.ge).seq_le le_sup_right ?_
  rintro v hv ⟨hp, hU, hS, hV⟩
  let W : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i j =>
    if singularValues X j = 0 then 0 else svdV X i j / singularValues X j
  refine (writeColumns (b := a + 4) (s := v) (n := d) ?_ W ?_).seq_le
    (Fp.inBlock_le_sup_above (by omega)) ?_
  · exact congrArg some hd
  · intro j t ht
    have hs := hS j j.isLt
    have hs' := (ht.get_eq (by simp [Store.inBlock] : ¬Store.inBlock (a + 4) 0 (n * d)
      (a + 1) j.val)).trans hs
    refine writes_ite (q := CmpTst.isZero) (d := []) (a := [(a + 1, j.val)]) rfl rfl
      (h.cmp.test_isZero (x := (a + 1, j.val)) (m := t) hs') ?_
    by_cases hj : singularValues X j = 0
    · simp only [id_eq, hj, decide_true, if_true]
      simp only [W, Matrix.of_apply, hj, if_true]
      refine zeroColumn h j rfl ?_ ?_
      · intro i
        simp [Operand.eval, IExp.eval, Env.frame, Env.pushIdx, a]
      · simp [ht.len_eq, hv.len_eq, h₄]
    · simp only [id_eq, hj, decide_false, Bool.false_eq_true, if_false]
      refine fillCol rfl j.val _ ?_
      intro i w hw
      have hx' := (hV.keep ht (by simp [Store.inBlock])).keep hw (by simp [line])
      have ha := hx'.get i j
      rw [zero_add] at ha
      have hs'' := (hw.get_eq (by simp [line] : ¬line (a + 4)
        (fun i : Fin n => j * n + i) (a + 1) j.val)).trans hs'
      simp only [W, Matrix.of_apply, hj, if_false]
      refine writes_call_bin (g := fun x y => some (x / y)) (h.scalar .div)
        (x := (a + 2, j * n + i)) (y := (a + 1, j.val)) (z := (a + 4, j * n + i))
        ?_ ?_ trivial ha hs'' rfl ?_
      · simp [Operand.evalList, Operand.eval, IExp.eval, Env.frame, Env.pushIdx, a]
      · simp [Operand.evalList, Operand.eval, IExp.eval, Env.frame, Env.pushIdx, a]
      intro _
      constructor
      · simp [Mem.Live, hw.length_eq, ht.length_eq, hv.length_eq, hu]
      · simp only [hw.len_eq, ht.len_eq, hv.len_eq]
        rw [h₄, mul_comm n d]
        exact Idx.add_lt_mul j.isLt i.isLt
  rintro w hw ⟨hp', hW⟩
  have hu' := hU.keep hw (by simp [Store.inBlock])
  refine (transpose_writes (z := a + 3) (w := 0) h hu' (by omega) ?_).frame_seq_le ?_
    rfl ?_ (Fp.inBlock_le_sup_above (by omega)) ?_
  · simp only [hw.len_eq, hv.len_eq, zero_add]
    rw [h₃, mul_comm]
  · simp [IExp.evalList, IExp.eval, minus_min]
  · simp [Mem.Live, hw.length_eq, hv.length_eq, hu]
  rintro r hr ⟨hp'', hT⟩
  refine (product_writes (z := z) (w := 0) h (hW.keep hr (by simp [Store.inBlock]))
    hT ?_ rfl rfl ?_ ?_).mono le_sup_left ?_
  · simp [IExp.evalList, IExp.eval, d, thin, minus_min]
  · simp [Mem.Live, hr.length_eq, hw.length_eq, hv.length_eq, hu]; omega
  · simp only [hr.len_eq, hw.len_eq, hv.len_eq, zero_add]
    rw [(he z hz).1]
    exact hc
  · rintro _ _ ⟨htp, hB⟩
    exact ⟨htp.trans (hp''.trans (hp'.trans hp)), by
      rwa [← mul_conjTranspose_svdU_eq_pinv]⟩

/-- Exact local rank truncation. The retained width is clipped to both dimensions. -/
theorem truncate_writes (h : ExactLocal I) (k : ℕ) (hx : Stored s b o X)
    (hb : b < s.store.length) (hz : z < s.store.length) (hc : m * n ≤ s.store.len z) :
    Writes .total I τ truncate.body (Env.frame [m, n, k] [(b, o), (z, 0)])
      (Store.inBlock z 0 (m * n)) (fun t => t.pos = s.pos ∧ Stored t z 0 (truncatedSVD X k)) s := by
  let a := s.store.length
  let d := thin m n
  let r := min k d
  let f := Fin.castLE (min_le_right k d)
  have hd : m - (m - n) = d := by simp [d, thin, minus_min]
  have hr : k - (k - (m - (m - n))) = r := by rw [hd, minus_min]
  allocs_preserving [m * d, d, n * d, n * r, m * r]
  · simp [IExp.evalList, IExp.eval, hd, minus_min, r]
  · intro u v pos he hp
    exact ⟨hp.1, (he.readBlock hz _ _).trans hp.2⟩
  intro u hu hl he
  change u.length = a + 5 at hu
  have h₀ : u.len a = m * d := hl 0 (by simp)
  have h₁ : u.len (a + 1) = d := hl 1 (by simp)
  have h₂ : u.len (a + 2) = n * d := hl 2 (by simp)
  have h₃ : u.len (a + 3) = n * r := hl 3 (by simp)
  have h₄ : u.len (a + 4) = m * r := hl 4 (by simp)
  change b < a at hb
  change z < a at hz
  refine (svd_writes (z := a) h (hx.extend he hb) rfl rfl rfl
    (by change b < u.length; omega) (by change a + 2 < u.length; omega)
    h₀.ge h₁.ge h₂.ge).seq_le le_sup_right ?_
  rintro v hv ⟨hp, hU, hS, hV⟩
  let W : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j =>
    svdU X i (f j) * singularValues X (f j)
  refine (writeColumns (b := a + 4) (s := v) (n := r) ?_ W ?_).seq_le
    (Fp.inBlock_le_sup_above (by omega)) ?_
  · exact congrArg some hr
  · intro j t ht
    refine fillCol rfl j.val _ ?_
    intro i w hw
    have hx' := (hU.keep ht (by simp [Store.inBlock])).keep hw (by simp [line])
    have ha := hx'.get i (f j)
    rw [zero_add] at ha
    have hs := hS (f j) (f j).isLt
    have hs' := (ht.get_eq (by simp [Store.inBlock] : ¬Store.inBlock (a + 4) 0 (m * r)
      (a + 1) j.val)).trans hs
    have hs'' := (hw.get_eq (by simp [line] : ¬line (a + 4)
      (fun i : Fin m => j * m + i) (a + 1) j.val)).trans hs'
    refine writes_call_bin (g := fun x y => some (x * y)) (h.scalar .mul)
      (x := (a, j * m + i)) (y := (a + 1, j.val)) (z := (a + 4, j * m + i))
      ?_ ?_ trivial ha hs'' rfl ?_
    · simp [Operand.evalList, Operand.eval, IExp.eval, Env.frame, Env.pushIdx, a]
    · simp [Operand.evalList, Operand.eval, IExp.eval, Env.frame, Env.pushIdx, a]
    intro _
    constructor
    · simp [Mem.Live, hw.length_eq, ht.length_eq, hv.length_eq, hu]
    · simp only [hw.len_eq, ht.len_eq, hv.len_eq]
      rw [h₄, mul_comm m r]
      exact Idx.add_lt_mul j.isLt i.isLt
  rintro w hw ⟨hp', hW⟩
  have hv' : Stored w (a + 2) 0 ((svdV X).submatrix id f) := by
    have hV' := hV.keep hw (by simp [Store.inBlock])
    exact Stored.of_get fun i j => hV'.get i (f j)
  refine (transpose_writes (z := a + 3) (w := 0) h hv' (by omega) ?_).frame_seq_le ?_
    rfl ?_ (Fp.inBlock_le_sup_above (by omega)) ?_
  · simp only [hw.len_eq, hv.len_eq, zero_add]
    rw [h₃, mul_comm]
  · exact congrArg (fun t => some [n, t]) hr
  · simp [Mem.Live, hw.length_eq, hv.length_eq, hu]
  rintro v' hv' ⟨hp'', hT⟩
  refine (product_writes (z := z) (w := 0) h (hW.keep hv' (by simp [Store.inBlock]))
    hT ?_ rfl rfl ?_ ?_).mono le_sup_left ?_
  · exact congrArg (fun t => some [m, t, n]) hr
  · simp [Mem.Live, hv'.length_eq, hw.length_eq, hv.length_eq, hu]; omega
  · simp only [hv'.len_eq, hw.len_eq, hv.len_eq, zero_add]
    rw [(he z hz).1]
    exact hc
  · rintro _ _ ⟨htp, hB⟩
    exact ⟨htp.trans (hp''.trans (hp'.trans hp)), by
      rwa [← mul_conjTranspose_svdV_eq_truncatedSVD]⟩

end NLAlib.SpectralKernels
