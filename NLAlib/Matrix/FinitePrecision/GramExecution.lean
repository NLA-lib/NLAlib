/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.HermitianGram
public import NLAlib.Ops.Blas.Gram
public import NLAlib.Ops.Blas.HermitianMirror
public import NLAlib.Ops.Blas.MatrixCorrect
public import NLAlib.Ops.Logic.Step
public import NLAlib.Ops.Logic.IndependentLoop

/-!
# Execution of the upper columns of the Hermitian Gram product

The strided product in column $j$ computes the first $j+1$ entries of the full
rounded product in their original accumulation order.

## Main results

* `NLAlib.Ops.PairMatrix.rowGram_accuracy` bounds the error of the stored Hermitian result.
* `NLAlib.Ops.PairMatrix.eval_hermitianSquare` identifies the stored result of the square.
-/

@[expose] public section

namespace NLAlib.Ops.PairMatrix

variable {Op Tst : Type} [Has ScalarOp Op]

private theorem adjoint_writes {M : Machine ℝ} {I : Interp Op Tst ℝ} (hS : IsScalar M I)
    {u : ℝ} (hM : StdModel u id M) {τ : Tape ℝ} {μ : Mem ℝ} {n p : ℕ} {x y : ℕ × ℕ}
    (X : Matrix (Fin n) (Fin p) ℂ) (hX : HoldsMatrix x X μ.store) (hl : μ.Live [x, y])
    (hy : y.2 + 2 * (n * p) ≤ μ.store.len y.1) (hxy : x.1 ≠ y.1) :
    Writes .total I τ (conjTranspose (Op := Op) (Tst := Tst)) (Env.frame [n, p] [x, y])
      (Store.inBlock y.1 y.2 (2 * (n * p)))
      (fun μ' => μ'.pos = μ.pos ∧ HoldsMatrix y X.conjTranspose μ'.store) μ := by
  let C := EntryCodec.pair ℝ
  let A := fun i j => C.entry (matrixWords X) (j * n + i)
  have ha : μ.store.HoldsEntries C ⟨x.1, x.2, n, p, n⟩ A :=
    Store.holdsEntries_of_readBlock rfl (by simpa [HoldsMatrix, C, Nat.mul_comm 2] using hX)
  have hfinite : (Matrix.of fun (i : Fin n) (j : Fin p) => A i j) =
      X.map (fun z => (z.re, z.im)) := C.matrix_packFinMatrix _
  refine (conjTranspose_writes hS A hl ha hy (fun _ _ hx hy => hxy (hx.1.symm.trans hy.1))).mono
    le_rfl ?_
  intro μ' _ ⟨hentries, hp⟩
  have hpack := hentries.readBlock_packFinMatrix rfl
  have he : (Matrix.of fun (i : Fin p) (j : Fin n) => ((A j i).1, M.neg (A j i).2)) =
      X.conjTranspose.map (fun z => (z.re, z.im)) := by
    funext i j
    have hij : A j i = ((X j i).re, (X j i).im) := congrFun (congrFun hfinite j) i
    have hn (a : ℝ) : M.neg a = -a := hM.neg a
    simp [Matrix.conjTranspose_apply, hij, hn]
  exact ⟨hp, by simpa only [HoldsMatrix, matrixWords, Nat.mul_comm 2, he] using hpack⟩

/-- The product call in column $j$ of `rowGram` writes exactly the upper column
of the rounded product of the stored input and its stored adjoint. -/
theorem rowGram_column_writes {M : Machine ℝ} {I : Interp Op Tst ℝ} (hS : IsScalar M I)
    {τ : Tape ℝ} {μ : Mem ℝ} {n p : ℕ} (j : Fin n)
    {x y z : ℕ × ℕ} (X : Matrix (Fin n) (Fin p) ℂ) (Y : Matrix (Fin p) (Fin n) ℂ)
    (hX : HoldsMatrix x X μ.store) (hY : HoldsMatrix y Y μ.store)
    (hl : μ.Live [x, y, z]) (hz : z.2 + 2 * (n * n) ≤ μ.store.len z.1)
    (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1) :
    Writes .total I τ (matMulOn (O := Op) (Q := Tst))
      (Env.frame [j + 1, p, 1, n, p, j + 1, 0]
        [x, (y.1, y.2 + 2 * (j * p)), (z.1, z.2 + 2 * (j * n))])
      (Store.inBlock z.1 (z.2 + 2 * (j * n)) (2 * (j + 1)))
      (fun μ' => μ'.pos = μ.pos ∧
        HoldsMatrix (z.1, z.2 + 2 * (j * n))
          (Matrix.of fun (i : Fin (j + 1)) (_ : Fin 1) =>
            matMulWord M X Y (i.castLE j.isLt) j) μ'.store) μ := by
  let A : Matrix (Fin (j + 1)) (Fin p) ℂ := Matrix.of fun i l => X (i.castLE j.isLt) l
  let B : Matrix (Fin p) (Fin 1) ℂ := Matrix.of fun l _ => Y l j
  have room : z.2 + 2 * (j * n) + 2 * (j + 1) ≤ μ.store.len z.1 := by
    have endColumn := Nat.mul_le_mul_right n j.isLt
    have hj := j.isLt
    rw [Nat.succ_mul] at endColumn
    omega
  have hw := matMulOn_writes_view (τ := τ) (x := x) (y := (y.1, y.2 + 2 * (j * p)))
    (z := (z.1, z.2 + 2 * (j * n))) (ldx := n) (ldy := p) hS A B hX
    (fun s hs i l => hs.read_entry (i.castLE j.isLt) l) hY (by
      intro s hs l k
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      simpa [B, Nat.mul_add, Nat.add_assoc] using hs.read_entry l j) (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h | h | h | h <;> rw [h]
      · exact hl x (by simp)
      · exact hl y (by simp)
      · exact hl z (by simp)
      · exact hl x (by simp)
      · exact hl y (by simp)) (by simpa using room)
    (by intro b t h₁ h₂; exact hxz (h₁.1.symm.trans h₂.1))
    (by intro b t h₁ h₂; exact hyz (h₁.1.symm.trans h₂.1))
  have he : matMulWord M A B = Matrix.of fun (i : Fin (j + 1)) (_ : Fin 1) =>
      matMulWord M X Y (i.castLE j.isLt) j := by ext i k : 2; rfl
  simpa only [Nat.mul_one, he] using hw

/-- Word pairs retained in the upper triangle after replacing the diagonal imaginary word. -/
def gramUpperWords {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (i j : ℕ) : ℝ × ℝ :=
  if hi : i < n then
    if hj : j < n then ((P ⟨i, hi⟩ ⟨j, hj⟩).re, if i = j then 0 else (P ⟨i, hi⟩ ⟨j, hj⟩).im)
    else (0, 0)
  else (0, 0)

/-- Column $j$ of the retained upper words, including the zero imaginary diagonal. -/
def gramColumn {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    Matrix (Fin (j + 1)) (Fin 1) ℂ :=
  Matrix.of fun i _ => ⟨(P (i.castLE j.isLt) j).re, if i.val = j.val then 0 else
    (P (i.castLE j.isLt) j).im⟩

/-- The literal-zero write after a column product retains each computed real word and
every strict-upper imaginary word. -/
theorem rowGram_zero_writes {M : Machine ℝ} {I : Interp Op Tst ℝ} (hS : IsScalar M I)
    {u : ℝ} (hM : StdModel u id M) {τ : Tape ℝ} {μ : Mem ℝ} {n : ℕ} {z : ℕ × ℕ}
    (P : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    {ρ : Env} {out : Operand} (hout : out.eval ρ = some (z.1, z.2 + 2 * j + 1))
    (hz : z.2 + 2 * j + 1 < μ.store.len z.1)
    (hP : HoldsMatrix z (Matrix.of fun (i : Fin (j + 1)) (_ : Fin 1) =>
      P (i.castLE j.isLt) j) μ.store) :
    Writes .total I τ (.call (Has.inj (.lit 0 : ScalarOp)) [] [] [out]) ρ
      (Store.inBlock z.1 z.2 (2 * (j + 1)))
      (fun μ' => μ'.pos = μ.pos ∧ HoldsMatrix z (gramColumn P j) μ'.store) μ := by
  have hzero : M.lit 0 = 0 := by simpa using hM.lit 0
  refine (writes_call_const (hS (.lit 0)) hout trivial hz).mono ?_ ?_
  · intro b i ⟨hb, h₁, h₂⟩
    exact ⟨hb, by omega, by omega⟩
  intro μ' hfr ⟨hpos, hdiag⟩
  refine ⟨hpos, HoldsMatrix.of_get ?_ ?_⟩
  · intro i k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, gramColumn, Matrix.of_apply]
    rw [hfr.2 _ _ (by rintro ⟨_, h₁, h₂⟩; omega)]
    simpa using hP.get_re i 0
  · intro i k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, gramColumn, Matrix.of_apply]
    by_cases hij : i.val = j.val
    · simpa only [hij, if_true, hzero] using hdiag
    · rw [if_neg hij, hfr.2 _ _ (by rintro ⟨_, h₁, h₂⟩; omega)]
      simpa using hP.get_im i 0

/-- Running the column loop fills precisely the upper entries used by the subsequent mirror.
The two input buffers are preserved and no tape words are consumed. -/
theorem rowGramUpper_writes {M : Machine ℝ} {I : Interp Op Tst ℝ} (hS : IsScalar M I)
    {u : ℝ} (hM : StdModel u id M) {τ : Tape ℝ} {μ : Mem ℝ} {n p : ℕ} {x y z : ℕ × ℕ}
    (X : Matrix (Fin n) (Fin p) ℂ) (Y : Matrix (Fin p) (Fin n) ℂ)
    (hX : HoldsMatrix x X μ.store) (hY : HoldsMatrix y Y μ.store) (hl : μ.Live [x, y, z])
    (hz : z.2 + 2 * (n * n) ≤ μ.store.len z.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1) :
    Writes .total I τ (rowGramUpper (Op := Op) (Tst := Tst)) (Env.frame [n, p] [x, y, z])
      (Store.inBlock z.1 z.2 (2 * (n * n))) (fun μ' => μ'.pos = μ.pos ∧
        μ'.store.HoldsRowEntries (EntryCodec.pair ℝ) ⟨z.1, z.2, n, n, n⟩
          (fun j => j + 1) (gramUpperWords (matMulWord M X Y))) μ := by
  let reg := fun j => Store.inBlock z.1 (z.2 + 2 * (j * n)) (2 * (j + 1))
  let R := fun j (s : Store ℝ) => ∀ hj : j < n, HoldsMatrix (z.1, z.2 + 2 * (j * n))
    (gramColumn (matMulWord M X Y) ⟨j, hj⟩) s
  have bound {i j : ℕ} (h : i < j) (hi : i < n) : i * n + (i + 1) ≤ j * n := by
    have hs := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at hs
    omega
  apply (writes_loop_disjoint (n := .var 0) (N := n) reg R rfl ?_ ?_ ?_ ?_).mono le_rfl
  · intro m' _ ⟨hp, hcols⟩
    refine ⟨hp, ?_⟩
    intro j hj i hi k
    have hcol := hcols j hj hj
    have hin : i < n := Nat.lt_of_lt_of_le hi hj
    fin_cases k
    · simpa [gramColumn, gramUpperWords, hj, hin, Nat.mul_add, Nat.add_assoc] using
        hcol.get_re ⟨i, hi⟩ 0
    · simpa [gramColumn, gramUpperWords, hj, hin, Nat.mul_add, Nat.add_assoc] using
        hcol.get_im ⟨i, hi⟩ 0
  · intro j hj b t ⟨hb, h₁, h₂⟩
    have he := bound hj hj
    exact ⟨hb, by omega, by omega⟩
  · intro i hi j hj hij b t ⟨_, hi₁, hi₂⟩ ⟨_, hj₁, hj₂⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have := bound h hi; omega
    · have := bound h hj; omega
  · intro j hj s s' hg hs h
    exact (readsOnly_holdsMatrix _ _ _ _ (by simpa [reg] using hg) (hs h))
  · intro j hj m' hfr
    have hX' := hfr.keep (readsOnly_holdsMatrix x X)
      (fun _ _ hz hx => hxz (hx.1.symm.trans hz.1)) hX
    have hY' := hfr.keep (readsOnly_holdsMatrix y Y)
      (fun _ _ hz hy => hyz (hy.1.symm.trans hz.1)) hY
    have hl' : m'.Live [x, y, z] := fun a ha => hfr.length_eq ▸ hl a ha
    have hz' : z.2 + 2 * (n * n) ≤ m'.store.len z.1 := hfr.len_eq _ ▸ hz
    have hc := rowGram_column_writes (τ := τ) hS ⟨j, hj⟩ X Y hX' hY' hl' hz' hxz hyz
    apply (writes_frame (body := matMulOn) rfl rfl (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h | h <;> rw [h]
      · exact hl' x (by simp)
      · exact hl' y (by simp)
      · exact hl' z (by simp)) hc).seq_le le_rfl
    intro m'' hfr' ⟨hp, hcol⟩
    have hroom : z.2 + 2 * (j * n) + 2 * j + 1 < m''.store.len z.1 := by
      rw [hfr'.len_eq]
      have := bound hj hj
      omega
    apply (rowGram_zero_writes hS hM (matMulWord M X Y) ⟨j, hj⟩ (by
      simp [Operand.eval, Env.frame, IExp.eval, Nat.mul_add, Nat.add_assoc]) hroom hcol).mono le_rfl
    intro mout _ ⟨hp', hout⟩
    exact ⟨hp'.trans hp, fun _ => hout⟩

/-- Once the upper columns have been written, the actual mirror loop stores the exact
Hermitian completion. Only exact negation from the relative model is needed at this step. -/
theorem rowGram_mirror_writes {M : Machine ℝ} {I : Interp Op Tst ℝ} (hS : IsScalar M I)
    {u : ℝ} (hM : StdModel u id M) {τ : Tape ℝ} {μ : Mem ℝ} {n : ℕ} {z : ℕ × ℕ}
    (P : Matrix (Fin n) (Fin n) ℂ) (hl : z.1 < μ.store.length)
    (hz : z.2 + 2 * (n * n) ≤ μ.store.len z.1)
    (hu : μ.store.HoldsRowEntries (EntryCodec.pair ℝ) ⟨z.1, z.2, n, n, n⟩
      (fun j => j + 1) (gramUpperWords P)) :
    Writes .total I τ (Hermitian.mirror (Op := Op) (Tst := Tst)) (Env.frame [n] [z, z])
      ((EntryCodec.pair ℝ).regionFp z.1 z.2 n (fun i j => i * n + j) (fun j => j))
      (fun μ' => μ'.pos = μ.pos ∧ HoldsMatrix z (completeGramUpper P) μ'.store) μ := by
  apply (Hermitian.mirror_writes hS (gramUpperWords P) hl hz hu).mono le_rfl
  intro μ' _ ⟨hentries, hpos⟩
  refine ⟨hpos, ?_⟩
  have hpack := hentries.readBlock_packFinMatrix rfl
  have he : (Matrix.of fun (i j : Fin n) => Hermitian.completeUpper M (gramUpperWords P) i j) =
      (completeGramUpper P).map (fun z => (z.re, z.im)) := by
    funext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hv : i.val < j.val := hij
      simp [Hermitian.completeUpper, gramUpperWords, completeGramUpper, hij, hij.asymm, hv.ne]
    · simp [Hermitian.completeUpper, gramUpperWords, completeGramUpper]
    · have hv : j.val < i.val := hji
      have hneg (a : ℝ) : M.neg a = -a := hM.neg a
      simp [Hermitian.completeUpper, gramUpperWords, completeGramUpper, hji,
        hji.asymm, hv.ne, hneg]
  simpa only [HoldsMatrix, matrixWords, he, Nat.mul_comm 2] using hpack

/-- On every stored rectangular input, including overlapping input/output views, the
scalar routine returns the Hermitian completion of the classical rounded Gram product. -/
theorem rowGram_writes {M : Machine ℝ} {I : Interp Op Tst ℝ} (hS : IsScalar M I)
    {u : ℝ} (hM : StdModel u id M) {τ : Tape ℝ} {μ : Mem ℝ} {n p : ℕ} {x g : ℕ × ℕ}
    (X : Matrix (Fin n) (Fin p) ℂ) (hX : HoldsMatrix x X μ.store)
    (hl : μ.Live [x, g]) (hg : g.2 + 2 * (n * n) ≤ μ.store.len g.1) :
    Writes .total I τ (rowGram (Op := Op) (Tst := Tst)).body (Env.frame [n, p] [x, g])
      (Store.inBlock g.1 g.2 (2 * (n * n)))
      (fun μ' => μ'.pos = μ.pos ∧ HoldsMatrix g
        (completeGramUpper (matMulWord M X X.conjTranspose)) μ'.store) μ := by
  apply writes_allocs_readBlock
    (lens := [.const 2 * (.var 0 * .var 1), .const 2 * (.var 0 * .var 0)])
    (ns := [2 * (n * p), 2 * (n * n)]) rfl (hl g (by simp))
  intro s hlength hlens hBelow
  have hx := hl x (by simp)
  have hgl := hl g (by simp)
  have hylen : s.len μ.store.length = 2 * (n * p) := by simpa using hlens 0 (by simp)
  have hzlen : s.len (μ.store.length + 1) = 2 * (n * n) := by simpa using hlens 1 (by simp)
  refine (writes_frame rfl rfl ?_ (adjoint_writes (τ := τ) (y := (μ.store.length, 0)) hS hM X
    (hX.of_below hBelow hx) (by room) (by room) (by omega))).seq_le (by fp_sub) ?_
  · room
  intro m₁ hfr₁ ⟨hp₁, hY⟩
  have hX₁ := hfr₁.keep (readsOnly_holdsMatrix x X) (by disjoint) (hX.of_below hBelow hx)
  refine (writes_frame rfl rfl ?_ (rowGramUpper_writes (τ := τ) (z := (μ.store.length + 1, 0))
    hS hM X X.conjTranspose hX₁ hY (by room) (by room) (by omega) (by omega))).seq_le (by fp_sub) ?_
  · room
  intro m₂ hfr₂ ⟨hp₂, hupper⟩
  refine (writes_frame rfl rfl ?_ (rowGram_mirror_writes (τ := τ) hS hM _ (by room)
    (by room) hupper)).seq_le ?_ ?_
  · room
  · intro b i ⟨c, hc, r, hr, hi⟩
    exact Or.inr (hr ▸ Nat.le_succ _)
  intro m₃ hfr₃ ⟨hp₃, hP⟩
  refine (writes_frame rfl rfl ?_ (copy_writes (τ := τ) (rows := n) (cols := n) hS
    (by room) (by disjoint) hP (by room))).mono le_sup_left ?_
  · room
  intro m₄ _ ⟨hp₄, hout⟩
  exact ⟨hp₄.trans (hp₃.trans (hp₂.trans hp₁)), hout⟩

/-- Under relative scalar arithmetic, the stored output is exactly Hermitian and has
spectral-norm error at most $8\sqrt{2}(p+1)u\|X\|_{\mathsf F}\|X^{\mathsf H}\|_{\mathsf F}$.
Both assertions describe the actual words returned by the scalar routine. -/
theorem rowGram_accuracy {M : Machine ℝ} {I : Interp Op Tst ℝ} (hS : IsScalar M I)
    {u : ℝ} (hM : StdModel u id M) {τ : Tape ℝ} {μ : Mem ℝ} {n p : ℕ} {x g : ℕ × ℕ}
    (hu : 32 * ((p : ℝ) + 1) * u ≤ 1) (X : Matrix (Fin n) (Fin p) ℂ)
    (hX : HoldsMatrix x X μ.store) (hl : μ.Live [x, g]) (hg : g.2 + 2 * (n * n) ≤ μ.store.len g.1) :
    Writes .total I τ (rowGram (Op := Op) (Tst := Tst)).body (Env.frame [n, p] [x, g])
      (Store.inBlock g.1 g.2 (2 * (n * n)))
      (fun μ' => μ'.pos = μ.pos ∧ ∃ G : Matrix (Fin n) (Fin n) ℂ, HoldsMatrix g G μ'.store ∧
        G.IsHermitian ∧ specNorm (G - X * X.conjTranspose) ≤
          Real.sqrt 2 * (8 * (p + 1) * u * (frobNorm X * frobNorm X.conjTranspose))) μ :=
  (rowGram_writes hS hM X hX hl hg).mono le_rfl fun _ _ ⟨hp, hout⟩ =>
    ⟨hp, _, hout, isHermitian_completeGramUpper _,
      hM.specNorm_completeGramUpper_matMulWord_sub_le hu X⟩

/-- Evaluating the scalar Gram body updates exactly its output block. This equality
can be used directly when linking the routine to an abstract Gram table entry. -/
theorem eval_rowGram {M : Machine ℝ} {I : Interp Op Tst ℝ} (hS : IsScalar M I)
    {u : ℝ} (hM : StdModel u id M) {τ : Tape ℝ} {μ : Mem ℝ} {n p : ℕ} {x g : ℕ × ℕ}
    (X : Matrix (Fin n) (Fin p) ℂ) (hX : HoldsMatrix x X μ.store)
    (hl : μ.Live [x, g]) (hg : g.2 + 2 * (n * n) ≤ μ.store.len g.1) :
    eval I τ (rowGram (Op := Op) (Tst := Tst)).body (Env.frame [n, p] [x, g]) μ =
      some (μ.updBlock g (matrixWords (completeGramUpper (matMulWord M X X.conjTranspose)))) := by
  obtain ⟨m, hm, frame, pos, output⟩ := wp_total_iff.mp (rowGram_writes (τ := τ) hS hM X hX hl hg)
  exact hm.trans (congrArg some (congrArg₂ Mem.mk (frame.eq_updBlock output) pos))

/-- The rounded square specialized to a stored Hermitian input reads the same input as
both operands, and always writes the Hermitian completion of its rounded square. -/
theorem eval_hermitianSquare {M : Machine ℝ} {I : Interp Op Tst ℝ} (hS : IsScalar M I)
    {u : ℝ} (hM : StdModel u id M) {τ : Tape ℝ} {μ : Mem ℝ} {n : ℕ} {x g : ℕ × ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : HoldsMatrix x X μ.store)
    (hl : μ.Live [x, g]) (hg : g.2 + 2 * (n * n) ≤ μ.store.len g.1) :
    eval I τ (hermitianSquare (Op := Op) (Tst := Tst)).body (Env.frame [n] [x, g]) μ =
      some (μ.updBlock g (matrixWords (completeGramUpper (matMulWord M X X)))) := by
  suffices h : Writes .total I τ (hermitianSquare (Op := Op) (Tst := Tst)).body
      (Env.frame [n] [x, g]) (Store.inBlock g.1 g.2 (2 * (n * n)))
      (fun μ' => μ'.pos = μ.pos ∧
        HoldsMatrix g (completeGramUpper (matMulWord M X X)) μ'.store) μ by
    obtain ⟨m, hm, frame, pos, output⟩ := wp_total_iff.mp h
    exact hm.trans (congrArg some (congrArg₂ Mem.mk (frame.eq_updBlock output) pos))
  apply writes_allocs_readBlock (lens := [.const 2 * (.var 0 * .var 0)])
    (ns := [2 * (n * n)]) rfl (hl g (by simp))
  intro s hlength hlens hBelow
  have hx := hl x (by simp)
  have hgl := hl g (by simp)
  have hzlen : s.len μ.store.length = 2 * (n * n) := by simpa using hlens 0 (by simp)
  have hX₁ := hX.of_below hBelow hx
  refine (writes_frame rfl rfl ?_ (rowGramUpper_writes (τ := τ) (z := (μ.store.length, 0))
    hS hM X X hX₁ hX₁ (by room) (by room) hx.ne hx.ne)).seq_le (by fp_sub) ?_
  · room
  intro m₁ hfr₁ ⟨hp₁, hupper⟩
  refine (writes_frame rfl rfl ?_ (rowGram_mirror_writes (τ := τ) hS hM _ (by room)
    (by room) hupper)).seq_le ?_ ?_
  · room
  · intro b i ⟨_, _, _, hb, _⟩
    exact Or.inr (hb ▸ le_rfl)
  intro m₂ hfr₂ ⟨hp₂, hP⟩
  refine (writes_frame rfl rfl ?_ (copy_writes (τ := τ) (rows := n) (cols := n) hS
    (by room) (by disjoint) hP (by room))).mono le_sup_left ?_
  · room
  intro m₃ _ ⟨hp₃, hout⟩
  exact ⟨hp₃.trans (hp₂.trans hp₁), hout⟩

end NLAlib.Ops.PairMatrix
