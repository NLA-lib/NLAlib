/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Blas.MatrixSubtract
public import NLAlib.Ops.Blas.MatrixMultiplyExact
public import NLAlib.Ops.Blas.Dot

/-!
# Packed scalar matrix-product corrections

Pack the two rectangular inputs, compute their complete scalar matrix product, and subtract
it from a strided destination. Caller-owned workspaces can be reused across panels. The
operation tree consists of the shared scalar copy, product, and subtraction routines; no
matrix-product primitive or assumed whole-algorithm result enters its contract.

## Main results

* `NLAlib.Ops.ScalarMatrix.updateWithScratch_meets`: the actual packed scalar correction.
-/

@[expose] public section

namespace NLAlib.Ops.ScalarMatrix

open scoped Matrix

variable {K Op Tst : Type} [Has ScalarOp Op]

/-- Compute and subtract a scalar matrix-product correction, reusing three caller-owned
workspaces. Updated and workspace buffers are separate from the read-only input views. -/
def updateWithScratch : Routine Op Tst :=
  routine% [rows, inner, cols, lda, ldb, ldr]
      (A : rows × inner every lda, B : inner × cols every ldb,
        R : rows × cols every ldr) →
      (R, unreported AP : rows * inner, unreported BP : inner * cols,
        unreported C : rows * cols) {
    run copyMatrixRoutine [rows, inner, lda, rows] (A, AP);
    run copyMatrixRoutine [inner, cols, ldb, inner] (B, BP);
    run multiply [rows, inner, cols] (AP, BP, C);
    run subtractMatrixRoutine [rows, cols, ldr] (C, R)
  }

variable [Inhabited K]

/-- The output words subtract the actual scalar product from the original destination
words. Only nonoverlapping logical destination columns are required of the dimensions. -/
def updateSpec (M : Machine K) : Routine.Spec K :=
  spec% [rows, inner, cols, _lda, _ldb, ldr] (as, bs, rs) → (ts)
    requires (0 < cols * rows → rows ≤ ldr) ensures
    ts = (List.range (cols * rows)).map fun i => M.sub (vec rs i)
      (vec ((EntryCodec.scalar K).packFinMatrix (wordMatrix M rows inner cols as bs)) i)

-- The three workspaces are fresh relative to the operands they can overwrite. The
-- original operands themselves may designate different views within one buffer.
private theorem update_scratch_writes {M : Machine K} {I : Interp Op Tst K} (hI : IsScalar M I)
    {rows inner cols lda ldb ldr : ℕ} {A B R AP BP C : ℕ × ℕ} {m : Mem K} {τ : Tape K}
    {as bs rs : List K} (hlive : m.Live [A, B, R, AP, BP, C])
    (hAAP : A.1 ≠ AP.1) (hBAP : B.1 ≠ AP.1) (hRAP : R.1 ≠ AP.1)
    (hBBP : B.1 ≠ BP.1) (hRBP : R.1 ≠ BP.1) (hRC : R.1 ≠ C.1)
    (hAPBP : AP.1 ≠ BP.1) (hAPC : AP.1 ≠ C.1) (hBPC : BP.1 ≠ C.1)
    (has : m.store.readView A.1 A.2 ⟨rows, some (inner, lda)⟩ = some as)
    (hbs : m.store.readView B.1 B.2 ⟨inner, some (cols, ldb)⟩ = some bs)
    (hrs : m.store.readView R.1 R.2 ⟨rows, some (cols, ldr)⟩ = some rs)
    (hpre : 0 < cols * rows → rows ≤ ldr)
    (hroom : (⟨rows, some (cols, ldr)⟩ : View).Fits R.2 (m.store.len R.1) ∧
      AP.2 + rows * inner ≤ m.store.len AP.1 ∧ BP.2 + inner * cols ≤ m.store.len BP.1 ∧
      C.2 + rows * cols ≤ m.store.len C.1) :
    Writes .total I τ (updateWithScratch (Op := Op) (Tst := Tst)).body
      (Env.frame [rows, inner, cols, lda, ldb, ldr] [A, B, R, R, AP, BP, C])
      (Fp.views [R, AP, BP, C] [⟨rows, some (cols, ldr)⟩, View.block (rows*inner),
        View.block (inner*cols), View.block (rows*cols)])
      (fun μ => μ.pos = m.pos ∧ ∃ ys, μ.readViews [R] [⟨rows, some (cols, ldr)⟩] = some ys ∧
        (updateSpec M).post [rows, inner, cols, lda, ldb, ldr]
          (τ.shift m.pos) [as, bs, rs] ys) m := by
  have hl := hlive
  simp only [Mem.live_cons, Mem.live_nil, and_true] at hl
  call (copyMatrixRoutine_meets hI) [rows, inner, lda, rows] (A, AP)
    as m₁ hfr₁ hpos₁ (aps) hcopyA
  case' hcall => exact [as]
  case' hr => exact Mem.readViews_of_cons has rfl
  case' hpre => exact fun _ => le_rfl
  case' hroom =>
    change (⟨rows, some (inner, rows)⟩ : View).Fits AP.2 (m.store.len AP.1) ∧ True
    refine ⟨?_, trivial⟩
    intro q hq
    simp only [View.offset_packedMatrix]
    have hq' : q < inner * rows := hq
    nlinarith [hroom.2.1]
  simp only [Store.readView_packedMatrix] at haps
  simp only [Fp.views, Fp.inView_packedMatrix, sup_bot_eq] at hfr₁
  have hcopyA' : aps = as := hcopyA
  subst aps
  have hbs₁ : m₁.store.readView B.1 B.2 ⟨inner, some (cols, ldb)⟩ = some bs :=
    hfr₁.keep (Store.readsOnly_readView _ _ _ _) (Fp.disj_inView_inBlock_of_ne hBAP).symm hbs
  have hrs₁ : m₁.store.readView R.1 R.2 ⟨rows, some (cols, ldr)⟩ = some rs :=
    hfr₁.keep (Store.readsOnly_readView _ _ _ _) (Fp.disj_inView_inBlock_of_ne hRAP).symm hrs
  call (copyMatrixRoutine_meets hI) [inner, cols, ldb, inner] (B, BP)
    as m₂ hfr₂ hpos₂ (bps) hcopyB
  case' hcall => exact [bs]
  case' hr => exact Mem.readViews_of_cons hbs₁ rfl
  case' hpre => exact fun _ => le_rfl
  case' hroom =>
    change (⟨inner, some (cols, inner)⟩ : View).Fits BP.2 (m₁.store.len BP.1) ∧ True
    refine ⟨?_, trivial⟩
    intro q hq
    simp only [View.offset_packedMatrix]
    rw [hfr₁.len_eq]
    have hq' : q < cols * inner := hq
    nlinarith [hroom.2.2.1]
  simp only [Store.readView_packedMatrix] at hbps
  simp only [Fp.views, Fp.inView_packedMatrix, sup_bot_eq] at hfr₂
  have hcopyB' : bps = bs := hcopyB
  subst bps
  have haps₂ : m₂.store.readBlock AP.1 AP.2 (rows * inner) = some as := by keep
  have hrs₂ : m₂.store.readView R.1 R.2 ⟨rows, some (cols, ldr)⟩ = some rs :=
    hfr₂.keep (Store.readsOnly_readView _ _ _ _) (Fp.disj_inView_inBlock_of_ne hRBP).symm hrs₁
  call (multiply_meets hI) [rows, inner, cols] (AP, BP, C)
    as m₃ hfr₃ hpos₃ (cs) hproduct
  have hp : cs = (EntryCodec.scalar K).packFinMatrix (wordMatrix M rows inner cols as bs) :=
    hproduct
  have hrs₃ : m₃.store.readView R.1 R.2 ⟨rows, some (cols, ldr)⟩ = some rs :=
    hfr₃.keep (Store.readsOnly_readView _ _ _ _)
      (by simpa only [Fp.blocks, sup_bot_eq] using
        (Fp.disj_inView_inBlock_of_ne hRC).symm) hrs₂
  call (subtractMatrixRoutine_meets hI) [rows, cols, ldr] (C, R)
    (pre := hpre) as m₄ hfr₄ hpos₄ (ts) hsubtract
  case' hcall => exact [cs, rs]
  case' hr =>
    change m₃.readViews [C, R] [View.block (rows * cols), ⟨rows, some (cols, ldr)⟩] = some _
    exact Mem.readViews_of_cons (by simpa using hcs) (Mem.readViews_of_cons hrs₃ rfl)
  case' hpre => exact hpre
  refine ⟨by omega, [ts], Mem.readViews_of_cons hts rfl, ?_⟩
  change ts = _
  rw [hsubtract, hp]

/-- The actual scalar packing, multiplication, and subtraction routines satisfy the same
word specification under every scalar machine, including empty shapes. -/
theorem updateWithScratch_meets {M : Machine K} {I : Interp Op Tst K} (hI : IsScalar M I) :
    (updateWithScratch (Op := Op) (Tst := Tst)).Meets I (updateSpec M) := by
  routine_intro [rows, inner, cols, lda, ldb, ldr] (A, B, R, AP, BP, C) reads (as, bs, rs)
  exact update_scratch_writes hI hlive hAAP hBAP hRAP hBBP hRBP hRC hAPBP hAPC hBPC
    has hbs hrs hpre hroom

omit [Has ScalarOp Op] in
/-- Exact decoded arithmetic turns the actual packed scalar correction into the usual
matrix-product update. No list-length, rank, or execution premise is required. -/
theorem updateSpec_decode {M : Machine K} {dec : K → ℝ} (hM : ExactModel dec M)
    {rows inner cols lda ldb ldr : ℕ} {as bs rs ts : List K} {τ : Tape K}
    (hpost : (updateSpec M).post [rows, inner, cols, lda, ldb, ldr] τ [as, bs, rs] [ts]) :
    decodeMatrix dec rows cols ts = decodeMatrix dec rows cols rs -
      decodeMatrix dec rows inner as * decodeMatrix dec inner cols bs := by
  have hts : ts = (List.range (cols * rows)).map fun i => M.sub (vec rs i)
      (vec ((EntryCodec.scalar K).packFinMatrix (wordMatrix M rows inner cols as bs)) i) := hpost
  have hprod : decodeMatrix dec rows cols
      ((EntryCodec.scalar K).packFinMatrix (wordMatrix M rows inner cols as bs)) =
      decodeMatrix dec rows inner as * decodeMatrix dec inner cols bs := by
    rw [decodeMatrix, EntryCodec.matrix_packFinMatrix]
    exact map_wordMatrix hM rows inner cols as bs
  rw [← hprod]
  ext i j
  simp only [Matrix.sub_apply, decodeMatrix_apply, hts,
    vec_map_range _ (Idx.add_lt_mul j.isLt i.isLt), hM.sub]

/-- Compute a matrix-product correction with scoped packed operands and product storage.
Only logical destination cells remain changed after the workspaces are released. -/
def update : Routine Op Tst :=
  routine% [rows, inner, cols, lda, ldb, ldr]
      (A : rows × inner every lda, B : inner × cols every ldb,
        R : rows × cols every ldr) → (R) {
    let AP ← alloc (rows * inner);
    let BP ← alloc (inner * cols);
    let C ← alloc (rows * cols);
    run updateWithScratch [rows, inner, cols, lda, ldb, ldr] (A, B, R, AP, BP, C)
  }

/-- Operand-level execution of the unchanged scalar update tree. Inputs may share their
backing buffer with the destination. Both operands have been packed before the first
destination write. The frame preserves every cell outside the strided destination. -/
theorem update_writes {M : Machine K} {I : Interp Op Tst K} (hI : IsScalar M I)
    {τ : Tape K} {m : Mem K} {rows inner cols lda ldb ldr : ℕ} {A B R : ℕ × ℕ}
    {as bs rs : List K} (hlive : m.Live [A, B, R])
    (has : m.store.readView A.1 A.2 ⟨rows, some (inner, lda)⟩ = some as)
    (hbs : m.store.readView B.1 B.2 ⟨inner, some (cols, ldb)⟩ = some bs)
    (hrs : m.store.readView R.1 R.2 ⟨rows, some (cols, ldr)⟩ = some rs)
    (hpre : 0 < cols * rows → rows ≤ ldr) :
    Writes .total I τ (update (Op := Op) (Tst := Tst)).body
      (Env.frame [rows, inner, cols, lda, ldb, ldr] [A, B, R, R])
      (Fp.inView R.1 R.2 ⟨rows, some (cols, ldr)⟩)
      (fun μ => μ.pos = m.pos ∧ ∃ ts, μ.store.readView R.1 R.2 ⟨rows, some (cols, ldr)⟩ =
        some ts ∧ (updateSpec M).post [rows, inner, cols, lda, ldb, ldr]
          (τ.shift m.pos) [as, bs, rs] [ts]) m := by
  have hl := hlive
  simp only [Mem.live_cons, Mem.live_nil, and_true] at hl
  have hroom : (⟨rows, some (cols, ldr)⟩ : View).Fits R.2 (m.store.len R.1) := by
    intro q hq
    exact Store.fits_of_readView hrs (by omega) q hq
  change Writes .total I τ _ _ _ _ m
  alloc as AP BP C
  have hAAP : A.1 ≠ AP := by change A.1 ≠ m.store.length + 0; omega
  have hBAP : B.1 ≠ AP := by change B.1 ≠ m.store.length + 0; omega
  have hBBP : B.1 ≠ BP := by change B.1 ≠ m.store.length + 1; omega
  have hRAP : R.1 ≠ AP := by change R.1 ≠ m.store.length + 0; omega
  have hRBP : R.1 ≠ BP := by change R.1 ≠ m.store.length + 1; omega
  have hRC : R.1 ≠ C := by change R.1 ≠ m.store.length + 2; omega
  have hAPBP : AP ≠ BP := by change m.store.length + 0 ≠ m.store.length + 1; omega
  have hAPC : AP ≠ C := by change m.store.length + 0 ≠ m.store.length + 2; omega
  have hBPC : BP ≠ C := by change m.store.length + 1 ≠ m.store.length + 2; omega
  have has₀ := Store.Below.readView_of hbelow_AP hl.1 has
  have hbs₀ := Store.Below.readView_of hbelow_AP hl.2.1 hbs
  have hrs₀ := Store.Below.readView_of hbelow_AP hl.2.2 hrs
  have hrroom : (⟨rows, some (cols, ldr)⟩ : View).Fits R.2 (s_AP.len R.1) := by
    rw [(hbelow_AP R.1 hl.2.2).1]
    exact hroom
  have hlwork : (⟨s_AP, m.pos⟩ : Mem K).Live [A, B, R, (AP, 0), (BP, 0), (C, 0)] := by
    simp only [Mem.live_cons, Mem.live_nil, and_true]
    change _ ∧ _ ∧ _ ∧ m.store.length + 0 < _ ∧ m.store.length + 1 < _ ∧ m.store.length + 2 < _
    simp only [List.length_cons, List.length_nil] at hlen_AP
    omega
  have hwork := update_scratch_writes (τ := τ) hI hlwork hAAP hBAP hRAP hBBP hRBP hRC
    hAPBP hAPC hBPC has₀ hbs₀ hrs₀ hpre ⟨hrroom, by simpa only [Nat.zero_add] using hAP.ge,
      by simpa only [Nat.zero_add] using hBP.ge, by simpa only [Nat.zero_add] using hC.ge⟩
  refine (hwork.in_frame rfl rfl ?_).mono ?_ ?_
  · simpa only [Mem.live_cons, Mem.live_nil, and_true] using
      (show (⟨s_AP, m.pos⟩ : Mem K).Live [A, B, R, R, (AP, 0), (BP, 0), (C, 0)] from by
        simp only [Mem.live_cons, Mem.live_nil, and_true] at hlwork ⊢
        exact ⟨hlwork.1, hlwork.2.1, hlwork.2.2.1, hlwork.2.2⟩)
  · fp_sub
  · intro μ _ ⟨hpos, ys, hys, hpost⟩ s₂ hs₂ hbelow
    obtain ⟨ts, _, hts, ht, rfl⟩ := Mem.readViews_cons_eq_some.mp hys
    obtain rfl := Option.some.inj ht
    exact ⟨hpos, ts, Store.Below.readView_of hbelow hl.2.2 hts, hpost⟩

/-- Scoped packing and cleanup preserve the same actual-word correction specification.
The fixed routine consists entirely of scalar kernels and restores every scratch buffer. -/
theorem update_meets {M : Machine K} {I : Interp Op Tst K} (hI : IsScalar M I) :
    (update (Op := Op) (Tst := Tst)).Meets I (updateSpec M) := by
  routine_intro [rows, inner, cols, lda, ldb, ldr] (A, B, R) reads (as, bs, rs)
  refine (update_writes hI hlive has hbs hrs hpre).mono (by fp_sub) ?_
  rintro μ _ ⟨hpos, ts, hts, hpost⟩
  exact ⟨hpos, [ts], Mem.readViews_of_cons hts rfl, hpost⟩

end NLAlib.Ops.ScalarMatrix
