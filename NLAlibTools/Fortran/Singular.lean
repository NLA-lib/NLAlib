/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Scan

/-!
# Singular return of the imported triangular solver

The caller supplies the actual column-major buffers and their offsets, signed integer
dimensions represented by nonnegative values, and the three ASCII flags.
-/

@[expose] public section

namespace NLAlib.Fortran

open Ops

/-- Physical arguments of the DTRTRS pilot. The ten dummy arguments have separate
buffers in ABI order. Array cells may be uninitialized, including padding. -/
structure DtrtrsCall where
  /-- Triangle flag. -/
  uplo : Char
  /-- Transposition flag. -/
  trans : Char
  /-- Diagonal flag. -/
  diag : Char
  /-- Matrix order. -/
  n : Nat
  /-- Number of right-hand sides. -/
  nrhs : Nat
  /-- Leading dimension of A. -/
  lda : Nat
  /-- Leading dimension of B. -/
  ldb : Nat
  /-- Base offset of the first matrix entry. -/
  aOff : Nat
  /-- Base offset of the first right-hand-side entry. -/
  bOff : Nat
  /-- Physical matrix buffer. -/
  a : Buf Value
  /-- Physical right-hand-side buffer. -/
  b : Buf Value

/-- Caller memory, parameterized by the prior contents of INFO and the tape cursor. -/
def DtrtrsCall.memory (x : DtrtrsCall) (info : Option Value) (pos : Nat) : Mem Value :=
  let scalar := fun (v : Value) => [some v]
  ⟨[scalar (.chr (String.singleton x.uplo)), scalar (.chr (String.singleton x.trans)),
    scalar (.chr (String.singleton x.diag)), scalar (.int x.n), scalar (.int x.nrhs),
    x.a, scalar (.int x.lda), x.b, scalar (.int x.ldb), [info]], pos⟩

/-- Procedure frame with caller-supplied capacities and base offsets for A and B. -/
def DtrtrsCall.frame (x : DtrtrsCall) : Env :=
  Env.frame [x.a.length - x.aOff, x.b.length - x.bOff]
    [(0,0), (1,0), (2,0), (3,0), (4,0), (5,x.aOff), (6,0), (7,x.bOff), (8,0), (9,0)]

/-- The finite rational values needed on the visited diagonal, including the first zero.
All unused cells of the buffer, including the unvisited diagonal suffix, are unrestricted. -/
def DtrtrsCall.FirstZero (x : DtrtrsCall) (k : Nat) : Prop :=
  0 < k ∧ k ≤ x.n ∧ ∀ j < k, ∃ v : Rat,
    x.a[x.aOff + (j * x.lda + j)]? = some (some (.real v)) ∧ (v = 0 ↔ j + 1 = k)

private def scopeMem (x : DtrtrsCall) (info : Option Value) (run : Bool) (pos : Nat) : Mem Value :=
  let caller := x.memory info pos
  ⟨caller.store ++ [[some (.real 0)], [some (.real 1)], [some (.logical true)],
    [some (.logical run)]], pos⟩

private def scopeEnv (x : DtrtrsCall) : Env :=
  (((x.frame.pushBuf 10).pushBuf 11).pushBuf 12).pushBuf 13

private abbrev dtrtrsInterp (ext : Externals) := interpretation dtrtrs.toInterface ext

set_option maxRecDepth 10000 in
private theorem scan_physical (x : DtrtrsCall) (k pos : Nat) (tape : Tape Value)
    (external : Externals) (hn : x.n ≤ maxInteger) (hlda : x.n ≤ x.lda)
    (hzero : x.FirstZero k) :
    eval (dtrtrsInterp external) tape (diagonalScan.lower dtrtrs.toInterface dtrtrs.depth)
      (scopeEnv x) (scopeMem x (some (.int 0)) true pos) =
      some (scopeMem x (some (.int k)) false pos) := by
  obtain ⟨hk, hkn, hdiag⟩ := hzero
  apply diagonal_scan_first_zero _ _ _ _ (9,0) (13,0) x.n k hk hkn hn rfl [(3,0)] (by cbv)
  · simp [dtrtrsInterp, interpretation, readAt, readExpr, Expr.refs,
      scopeMem, DtrtrsCall.memory, Store.get]
    rfl
  · intro j hj
    simp only [scanMemory, if_neg (Nat.ne_of_lt hj)]
    split <;> rfl
  · intro j hj
    have hchecked : checkedInteger ((j + 1 : Nat) : Int) = some (.int (j + 1)) := by
      unfold checkedInteger
      have : x.n ≤ 2147483647 := hn
      rw [if_pos (by constructor <;> omega)]
      rfl
    have hw (v : Option Value) :
        eval (dtrtrsInterp external) tape scanIndex (scanEnv (scopeEnv x) x.n j)
          (scopeMem x v true pos) = some (scopeMem x (some (.int (j + 1))) true pos) := by
      apply eval_call_of (dims := [j+1]) (a := []) (b := [(9,0)]) (by rfl) rfl (by rfl)
      · simp [Mem.Live, scopeMem, DtrtrsCall.memory]
      · rfl
      · simp only [dtrtrsInterp, interpretation, hchecked]
        rfl
    simp only [scanMemory, if_neg (Nat.ne_of_lt hj)]
    split <;> exact hw _
  · intro j hj
    obtain ⟨v, hv, hvzero⟩ := hdiag j hj
    have hrow : ((j : Int) + 1) ≤ (x.lda : Int) := by omega
    have hread : readMatrix (scopeMem x (some (.int (j+1))) true pos) (5,x.aOff) (6,0)
        [.int (j+1), .int (j+1)] = some (.real v) := by
      have hidx : ((j : Int) * x.lda + (j + 1)).toNat - 1 = j * x.lda + j := by
        rw [← Int.natCast_mul, ← Int.natCast_succ, ← Int.natCast_add, Int.toNat_natCast]
        omega
      simp [readMatrix, scopeMem, DtrtrsCall.memory, Store.get, hrow, hidx, hv]
    rw [Interp.testAt_eq (d := []) (a := [(5,x.aOff),(6,0),(9,0),(10,0)]) rfl (by cbv)]
    change (dtrtrsInterp external).test (.condition diagonalZero) [] _
      (scopeMem x (some (.int (j+1))) true pos) = _
    simp only [dtrtrsInterp, interpretation, readAt, diagonalZero, readExpr, List.mapM_cons,
      List.mapM_nil]
    have hnames : ([diagonalZero].flatMap (Expr.refs dtrtrs.toInterface)).eraseDups =
        ["A","LDA","INFO","ZERO"] := by cbv
    unfold diagonalZero at hnames
    rw [hnames]
    have ha : (dtrtrs.find? "A").map Decl.shape = some ["LDA", "*"] := by decide
    have he : (dtrtrs.find? ".EQ.").map Decl.shape = none := by decide
    have hinfo : (scopeMem x (some (.int (j+1))) true pos).store.get 9 0 =
        some (.int (j+1)) := rfl
    have hz : (scopeMem x (some (.int (j+1))) true pos).store.get 10 0 =
        some (.real 0) := rfl
    simp only [ha, he, List.zip_cons_cons, List.zip_nil_left, List.lookup_cons,
      beq_self_eq_true, Option.pure_def, Bind.bind, Option.bind_some,
      show ("INFO" == "A") = false by decide, show ("INFO" == "LDA") = false by decide,
      show ("ZERO" == "A") = false by decide, show ("ZERO" == "LDA") = false by decide,
      show ("ZERO" == "INFO") = false by decide, show ("LDA" == "A") = false by decide,
      hinfo, hz, hread]
    change some (v == 0) = some (decide (j + 1 = k))
    by_cases h : j + 1 = k
    · simp [h, hvzero.mpr h]
    · have hvn : v ≠ 0 := fun e => h (hvzero.mp e)
      simp [h, hvn]
  · intro j hj
    subst k
    apply eval_call_of (dims := []) (a := []) (b := [(13,0)]) rfl rfl (by rfl)
    · simp [Mem.Live, scopeMem, DtrtrsCall.memory]
    · rfl
    · rfl
  · rfl

/-- Valid non-unit flags of the ASCII reference profile. -/
def DtrtrsCall.NonunitFlags (x : DtrtrsCall) : Prop :=
  (x.uplo.toUpper = 'U' ∨ x.uplo.toUpper = 'L') ∧
  (x.trans.toUpper = 'N' ∨ x.trans.toUpper = 'T' ∨ x.trans.toUpper = 'C') ∧
  x.diag.toUpper = 'N'

-- Supply a source statement and its continuation with the physical running flag.
private theorem eval_active_seq {I : Interp Op Test Value} {τ : Tape Value} {ρ : Env}
    {m m' out : Mem Value} {a b : Code}
    (ha : eval I τ (a.lower dtrtrs.toInterface dtrtrs.depth) ρ m = some m')
    (hf : I.testAt .running [] [dtrtrs.flag] ρ m' = some true)
    (hb : eval I τ (b.lower dtrtrs.toInterface dtrtrs.depth) ρ m' = some out) :
    eval I τ ((a.seq b).lower dtrtrs.toInterface dtrtrs.depth) ρ m = some out := by
  change (eval I τ _ ρ m).bind _ = _
  rw [ha, Option.bind_some]
  simpa only [eval, Interp.testAt, Option.bind_assoc] using
    (show (I.testAt .running [] [dtrtrs.flag] ρ m').bind (fun f => if f then
      eval I τ (b.lower dtrtrs.toInterface dtrtrs.depth) ρ m' else some m') = some out by
        rw [hf]; exact hb)

private theorem eval_condition_of {I : Interp Op Test Value} {t : Tape Value}
    {ρ : Env} {m result : Mem Value} {c : Expr} {yes no : Code} (b : Bool)
    (h : I.testAt (.condition c) [] (dtrtrs.inputs [c]) ρ m = some b)
    (branch : eval I t ((if b then yes else no).lower dtrtrs.toInterface dtrtrs.depth)
      ρ m = some result) :
    eval I t ((Code.branch c yes no).lower dtrtrs.toInterface dtrtrs.depth) ρ m =
      some result := by
  cases b <;> simpa only [Code.lower, eval, Interp.testAt, Option.bind_assoc] using
    (show (I.testAt (.condition c) [] (dtrtrs.inputs [c]) ρ m).bind (fun v =>
      if v then eval I t (yes.lower dtrtrs.toInterface dtrtrs.depth) ρ m else
        eval I t (no.lower dtrtrs.toInterface dtrtrs.depth) ρ m) = some result by
      rw [h]; exact branch)

private def argCheck : Code :=
  match dtrtrs.body with
  | .seq _ (.seq _ (.seq check _)) => check
  | _ => .skip

private abbrev ready (x : DtrtrsCall) (pos : Nat) := scopeMem x (some (.int 0)) true pos

/-- Evaluate fixed expression metadata separately from the caller’s scalar data. -/
local macro "decode_guard" : tactic => `(tactic|
  (simp only [dtrtrsInterp, interpretation, readAt, readExpr, List.mapM_cons, List.mapM_nil]
   repeat' (conv => pattern List.eraseDups _; cbv)
   repeat' (conv => pattern Option.map Decl.shape _; cbv)
   repeat' (conv => pattern List.lookup _ _; cbv)
   simp only [Bind.bind, Option.pure_def, Option.bind_some]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
-- Resolve every parsed operator and operand of all seven argument checks.
private theorem args_ok (x : DtrtrsCall) (pos : Nat) (tape : Tape Value) (ext : Externals)
    (hf : x.NonunitFlags) (hn : 0 < x.n) (hl : x.n ≤ x.lda) (hb : x.n ≤ x.ldb) :
    eval (dtrtrsInterp ext) tape (argCheck.lower dtrtrs.toInterface dtrtrs.depth)
      (scopeEnv x) (ready x pos) = some (ready x pos) := by
  apply eval_condition_of false
  · rw [Interp.testAt_eq (d := []) (a := [(0,0)]) rfl (by cbv)]
    decode_guard
    have hU : (ready x pos).store.get 0 0 = some (.chr (String.singleton x.uplo)) := rfl
    obtain ⟨h | h, _⟩ := hf <;> simp [hU, applyOperator, h]
  apply eval_condition_of false
  · rw [Interp.testAt_eq (d := []) (a := [(1,0)]) rfl (by cbv)]
    decode_guard
    have ht : (ready x pos).store.get 1 0 = some (.chr (String.singleton x.trans)) := rfl
    obtain ⟨_, h | h | h, _⟩ := hf <;> simp [ht, applyOperator, h]
  apply eval_condition_of false
  · rw [Interp.testAt_eq (d := []) (a := [(12,0),(2,0)]) rfl (by cbv)]
    decode_guard
    have hnu : (ready x pos).store.get 12 0 = some (.logical true) := rfl
    have hd : (ready x pos).store.get 2 0 = some (.chr (String.singleton x.diag)) := rfl
    simp [hnu, hd, applyOperator]
  apply eval_condition_of false
  · rw [Interp.testAt_eq (d := []) (a := [(3,0)]) rfl (by cbv)]
    decode_guard
    have h : (ready x pos).store.get 3 0 = some (.int x.n) := rfl
    simp [h, applyOperator, checkedInteger]
  apply eval_condition_of false
  · rw [Interp.testAt_eq (d := []) (a := [(4,0)]) rfl (by cbv)]
    decode_guard
    have h : (ready x pos).store.get 4 0 = some (.int x.nrhs) := rfl
    simp [h, applyOperator, checkedInteger]
  apply eval_condition_of false
  · rw [Interp.testAt_eq (d := []) (a := [(6,0),(3,0)]) rfl (by cbv)]
    decode_guard
    have ha : (ready x pos).store.get 6 0 = some (.int x.lda) := rfl
    have hn' : (ready x pos).store.get 3 0 = some (.int x.n) := rfl
    have hn1 : (1 : Int) ≤ x.n := by omega
    simp [ha, hn', applyOperator, checkedInteger, max_eq_right hn1, hl]
  apply eval_condition_of false
  · rw [Interp.testAt_eq (d := []) (a := [(8,0),(3,0)]) rfl (by cbv)]
    decode_guard
    have ha : (ready x pos).store.get 8 0 = some (.int x.ldb) := rfl
    have hn' : (ready x pos).store.get 3 0 = some (.int x.n) := rfl
    have hn1 : (1 : Int) ≤ x.n := by omega
    simp [ha, hn', applyOperator, checkedInteger, max_eq_right hn1, hb]
  rfl

private def initialized (x : DtrtrsCall) (info : Option Value) (pos : Nat) : Mem Value :=
  ⟨(x.memory info pos).store ++ [[some (.real 0)], [some (.real 1)], [none],
    [some (.logical true)]], pos⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- Compose the generated nested guards with the physical scan proof.
private theorem source_return (x : DtrtrsCall) (info : Option Value) (pos k : Nat)
    (tape : Tape Value) (ext : Externals) (hf : x.NonunitFlags) (hn : x.n ≤ maxInteger)
    (hl : x.n ≤ x.lda) (hb : x.n ≤ x.ldb) (hz : x.FirstZero k) :
    eval (dtrtrsInterp ext) tape (dtrtrs.body.lower dtrtrs.toInterface dtrtrs.depth)
      (scopeEnv x) (initialized x info pos) = some (scopeMem x (some (.int k)) false pos) := by
  apply eval_active_seq (m' := initialized x (some (.int 0)) pos)
  · apply eval_call_of (dims := []) (a := []) (b := [(9,0)]) rfl (by cbv) (by cbv)
    · simp [Mem.Live, initialized, DtrtrsCall.memory]
    · rfl
    · simp only [dtrtrsInterp, interpretation, readAt, readExpr]
      rfl
  · rfl
  apply eval_active_seq (m' := ready x pos)
  · apply eval_call_of (dims := []) (a := [(2,0)]) (b := [(12,0)]) rfl (by cbv) (by cbv)
    · simp [Mem.Live, initialized, DtrtrsCall.memory]
    · rfl
    · decode_guard
      have hd : (initialized x (some (.int 0)) pos).store.get 2 0 =
          some (.chr (String.singleton x.diag)) := rfl
      simp only [hd, Option.bind_some]
      have he : applyOperator "LSAME" [.chr (String.singleton x.diag), .chr "N"] =
          some (.logical true) := by simp [applyOperator, hf.2.2]
      rw [he]
      rfl
  · rfl
  apply eval_active_seq (m' := ready x pos)
  · exact args_ok x pos tape ext hf (Nat.lt_of_lt_of_le hz.1 hz.2.1) hl hb
  · rfl
  apply eval_active_seq (m' := ready x pos)
  · apply eval_condition_of false
    · rw [Interp.testAt_eq (d := []) (a := [(9,0)]) rfl (by cbv)]
      decode_guard
      rfl
    · rfl
  · rfl
  apply eval_active_seq (m' := ready x pos)
  · apply eval_condition_of false
    · rw [Interp.testAt_eq (d := []) (a := [(3,0)]) rfl (by cbv)]
      decode_guard
      have hN : (ready x pos).store.get 3 0 = some (.int x.n) := rfl
      have hn0 : x.n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hz.1 hz.2.1)
      simp [hN, applyOperator, checkedInteger, hn0]
    · rfl
  · rfl
  have hs : eval (dtrtrsInterp ext) tape
      ((Code.branch (.var "NOUNIT") diagonalScan .skip).lower dtrtrs.toInterface dtrtrs.depth)
      (scopeEnv x) (ready x pos) = some (scopeMem x (some (.int k)) false pos) := by
    apply eval_condition_of true
    · rw [Interp.testAt_eq (d := []) (a := [(12,0)]) rfl (by cbv)]
      decode_guard
      rfl
    · exact scan_physical x k pos tape ext hn hl hz
  change (eval (dtrtrsInterp ext) tape ((Code.branch (.var "NOUNIT") diagonalScan .skip).lower
    dtrtrs.toInterface dtrtrs.depth) (scopeEnv x) (ready x pos)).bind _ = _
  rw [hs, Option.bind_some]
  rfl

private theorem alloc_one {I : Interp Op Test Value} {t : Tape Value} {ρ : Env}
    {m filled : Mem Value} {f : StorageFormat} {body : Tree}
    (h : eval I t body (ρ.pushBuf m.store.length) ⟨m.store.push 1, m.pos⟩ = some filled) :
    eval I t (.allocAs f (.const 1) body) ρ m = some ⟨filled.store.pop, filled.pos⟩ := by
  change (eval I t body _ _).map _ = _
  rw [h]; rfl

private theorem seq_of {I : Interp Op Test Value} {t : Tape Value} {ρ : Env}
    {m middle filled : Mem Value} {s u : Tree}
    (hs : eval I t s ρ m = some middle) (hu : eval I t u ρ middle = some filled) :
    eval I t (.seq s u) ρ m = some filled := by simp [eval, hs, hu]

private def withLocals (x : DtrtrsCall) (info : Option Value) (pos : Nat)
    (tail : List (Buf Value)) : Mem Value := ⟨(x.memory info pos).store ++ tail, pos⟩

set_option maxRecDepth 10000 in
/-- For valid ASCII flags, a non-unit diagonal, N within the signed integer loop bound,
and leading dimensions at least N, execution of the entire generated routine returns
its first zero diagonal index. The physical caller memory changes only in INFO. This
holds for every tape and external handler, including one failing on every call. The
entry frame uses separate argument buffers, arbitrary matrix offsets, and the actual
buffer lengths. Only the visited diagonal prefix is read. -/
theorem dtrtrs_singular (x : DtrtrsCall) (info : Option Value) (pos k : Nat)
    (tape : Tape Value) (ext : Externals) (hf : x.NonunitFlags) (hn : x.n ≤ maxInteger)
    (hl : x.n ≤ x.lda) (hb : x.n ≤ x.ldb) (hz : x.FirstZero k) :
    eval (interpretation dtrtrs.toInterface ext) tape dtrtrs.routine.body
      x.frame (x.memory info pos) =
      some ((x.memory info pos).upd (9,0) (.int k)) := by
  let z : Buf Value := [some (.real 0)]
  let o : Buf Value := [some (.real 1)]
  let nonunit : Buf Value := [some (.logical true)]
  let stopped : Buf Value := [some (.logical false)]
  have noReads (v : String) : dtrtrs.inputs [.real v] = [] := by
    simp [Interface.inputs, Expr.refs]
  let finalInfo := some (Value.int k)
  apply alloc_one (filled := withLocals x finalInfo pos [z])
  apply seq_of (middle := withLocals x info pos [z])
  · apply eval_call_of (dims := []) (a := []) (b := [(10,0)]) rfl (by rw [noReads]; rfl) rfl
    · simp [Mem.Live, Store.push, DtrtrsCall.memory]
    · rfl
    · simp only [interpretation, readAt, readExpr]
      rfl
  apply alloc_one (filled := withLocals x finalInfo pos [z, o])
  apply seq_of (middle := withLocals x info pos [z, o])
  · apply eval_call_of (dims := []) (a := []) (b := [(11,0)]) rfl (by rw [noReads]; rfl) rfl
    · simp [Mem.Live, withLocals, Store.push, DtrtrsCall.memory]
    · rfl
    · simp only [interpretation, readAt, readExpr]
      rfl
  apply alloc_one (filled := withLocals x finalInfo pos [z, o, nonunit])
  apply alloc_one (filled := withLocals x finalInfo pos [z, o, nonunit, stopped])
  apply seq_of (middle := initialized x info pos)
  · apply eval_call_of (dims := []) (a := []) (b := [(13,0)]) rfl rfl (by rfl)
    · simp [Mem.Live, withLocals, Store.push, DtrtrsCall.memory]
    · rfl
    · rfl
  exact source_return x info pos k tape ext hf hn hl hb hz

end NLAlib.Fortran
