/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryPrograms
public import NLAlib.Eigensolvers.SpectralBisection.AutomaticScheduleExecution

/-!
# Checked word execution of the binary schedule

The scalar register trace records each rounded word used in parameter selection.
Value checks on these words suffice to run the schedule inside its allocated driver frame,
with the input buffers intact and with the random tape position unchanged.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.ParameterTrace.compute` evaluates the finite setup.
* `NLAlib.SpectralBisection.BinaryPrograms.schedule_writes` and
  `NLAlib.SpectralBisection.BinaryPrograms.kernelSchedule_writes` give the five words produced.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

variable {K : Type}

/-- Apply a scalar word instruction to a list of operand values. -/
def applyWord : WordFn K → List K → Option K
  | .literal v, [] => v
  | .un g, [x] => g x
  | .bin g, [x, y] => g x y
  | _, _ => none

/-- Evaluate one basic binary operation on its operand words. -/
noncomputable def basicWord (F : WordFormat K) (op : BasicOp) (xs : List K) : Option K :=
  applyWord ((basic F).scalar op) xs

/-- Evaluate a binary extension operation on its operand words. -/
noncomputable def binaryPrimitive (F : WordFormat K) (op : BinaryOp) (xs : List K) :
    Option K := applyWord ((binary F).scalar op) xs

/-- The exponent-plus-two computation, including rounding of its sum. -/
noncomputable def upperWord (F : WordFormat K) (x : K) : Option K := do
  let e ← binaryPrimitive F .exponent [x]
  let two ← F.round 2
  basicWord F .add [e, two]

/-- Checked result of a parameter instruction on its finite input words. Its two log tags
execute the exponent-plus-two routine and its sole exponential expression loads three. -/
noncomputable def parameterWord (F : WordFormat K) : ParameterOp → List K → Option K
  | .constant q, xs => basicWord F (.lit q) xs
  | .unary .sqrt, xs => binaryPrimitive F .sqrt xs
  | .unary .floor, xs => binaryPrimitive F .floor xs
  | .unary .ceil, xs => binaryPrimitive F .ceil xs
  | .unary .log, xs | .unary .logTwo, xs => applyWord (.un (upperWord F)) xs
  | .unary .exp, xs => applyWord (.un (fun _ => F.round 3)) xs
  | .unary .round, xs => basicWord F .copy xs
  | .binary .add, xs => basicWord F .add xs
  | .binary .sub, xs => basicWord F .sub xs
  | .binary .mul, xs => basicWord F .mul xs
  | .binary .div, xs => basicWord F .div xs
  | .binary .min, xs =>
    applyWord (.bin (fun x y => some (if F.decode x ≤ F.decode y then x else y))) xs
  | _, _ => none

private theorem wordCall {Op Tst : Type} {I : Interp Op Tst K} {o : Op} (f : WordFn K)
    (h : I.IsFn .total o f.toBlockFn AnyOperands) : ScalarCall I o (applyWord f) := by
  intro ins z τ m vs v _ hvs hz hv
  apply h.callS_eq (d := []) (ins := ins) (outs := [z]) trivial
  rcases ins with _ | ⟨x, _ | ⟨y, _ | ⟨w, ins⟩⟩⟩
  · obtain rfl := mapM_nil_eq_some.mp hvs
    cases f <;> simp only [applyWord, reduceCtorEq] at hv
    rename_i val
    subst val
    exact BlockFn.apply_const_eq_some_iff.mpr ⟨hz, rfl⟩
  · obtain ⟨u, _, hu, hnil, rfl⟩ := mapM_cons_eq_some.mp hvs
    obtain rfl := mapM_nil_eq_some.mp hnil
    cases f <;> simp only [applyWord, reduceCtorEq] at hv
    exact BlockFn.apply_un_eq_some_iff.mpr ⟨u, _, hu, hv, hz, rfl⟩
  · obtain ⟨u, _, hu, htail, rfl⟩ := mapM_cons_eq_some.mp hvs
    obtain ⟨w, _, hw, hnil, rfl⟩ := mapM_cons_eq_some.mp htail
    obtain rfl := mapM_nil_eq_some.mp hnil
    cases f <;> simp only [applyWord, reduceCtorEq] at hv
    exact BlockFn.apply_bin_eq_some_iff.mpr ⟨u, w, _, hu, hw, hv, hz, rfl⟩
  · obtain ⟨u, _, _, htail, rfl⟩ := mapM_cons_eq_some.mp hvs
    obtain ⟨w, _, _, hrest, rfl⟩ := mapM_cons_eq_some.mp htail
    obtain ⟨v, _, _, _, rfl⟩ := mapM_cons_eq_some.mp hrest
    cases f <;> simp [applyWord] at hv

/-- Binary interpreter meaning of the basic word operations. -/
theorem scalarBasic (F : WordFormat K) (o : BasicOp) :
    ScalarCall (SampledBinary.interp F) (base o) (basicWord F o) :=
  wordCall _ (Interp.ofFns_isFn (Tst := ScalarIndex.Queries)
    (SampledBinary.functions F) .total (base o) AnyOperands)

/-- Binary interpreter meaning of each extension operation. -/
theorem scalarBinary (F : WordFormat K) (o : BinaryOp) :
    ScalarCall (SampledBinary.interp F) (binOp o) (binaryPrimitive F o) :=
  wordCall _ (Interp.ofFns_isFn (Tst := ScalarIndex.Queries)
    (SampledBinary.functions F) .total (binOp o) AnyOperands)

section

variable {Op Q : Type} {I : Interp Op Q K} {o : Op} {f : List K → Option K}
  {m : Mem K} {τ : Tape K} {x y z : ℕ × ℕ} {a b v : K}

private theorem call0 (h : ScalarCall I o f) (hz : z.2 < m.store.len z.1) (hr : f [] = some v) :
    I.callS o [] [] [z] τ m = some (m.upd z v) :=
  h [] z τ m [] v (by simp [Store.lt_length_of_lt_len hz]) rfl hz hr

private theorem call1 (h : ScalarCall I o f) (hx : m.store.get x.1 x.2 = some a)
    (hz : z.2 < m.store.len z.1) (hr : f [a] = some v) :
    I.callS o [] [x] [z] τ m = some (m.upd z v) :=
  h [x] z τ m [a] v (by simp [Store.lt_length_of_get hx, Store.lt_length_of_lt_len hz])
    (by simp [List.mapM_cons, hx]) hz hr

private theorem call2 (h : ScalarCall I o f) (hx : m.store.get x.1 x.2 = some a)
    (hy : m.store.get y.1 y.2 = some b) (hz : z.2 < m.store.len z.1)
    (hr : f [a, b] = some v) : I.callS o [] [x, y] [z] τ m = some (m.upd z v) :=
  h [x, y] z τ m [a, b] v (by
    simp [Store.lt_length_of_get hx, Store.lt_length_of_get hy, Store.lt_length_of_lt_len hz])
    (by simp [List.mapM_cons, hx, hy]) hz hr

end

/-- The exponent-plus-two routine stores its checked word and preserves the rest of memory. -/
theorem upperEval (F : WordFormat K) {m : Mem K} {x z : ℕ × ℕ} {a v : K}
    (τ : Tape K) (hx : m.store.get x.1 x.2 = some a) (hz : z.2 < m.store.len z.1)
    (hv : upperWord F a = some v) :
    eval (SampledBinary.interp F) τ upperLog (Env.frame [] [x, z]) m = some (m.upd z v) := by
  obtain ⟨e, he, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨two, ht, hv⟩ := Option.bind_eq_some_iff.mp hv
  let k := m.store.length
  let s : Mem K := ⟨m.store.push 2, m.pos⟩
  let first := s.upd (k, 0) e
  let second := first.upd (k, 1) two
  have hxl := Store.lt_length_of_get hx
  have hzl := Store.lt_length_of_lt_len hz
  have hstep1 : (SampledBinary.interp F).callS (binOp .exponent) [] [x] [(k, 0)] τ s =
      some first :=
    call1 (scalarBinary F .exponent) (by simpa [s, Store.get_push_of_lt hxl] using hx)
      (by simp [k, s]) he
  have hstep2 : (SampledBinary.interp F).callS (base (.lit 2)) [] [] [(k, 1)] τ first =
      some second := call0 (scalarBasic F (.lit 2)) (by simp [first, s, k]) (by exact ht)
  have hstep3 : (SampledBinary.interp F).callS (base .add) [] [(k, 0), (k, 1)] [z] τ second =
      some (second.upd z v) := by
    apply call2 (scalarBasic F .add) (a := e) (b := two)
    · simp [second, first, s, k, Store.get_upd_of_idx_ne, Store.get_upd_self]
    · simp [second, first, s, k, Store.get_upd_self]
    · simpa [second, first, s, Store.len_push_of_lt hzl] using hz
    · exact hv
  change (( (SampledBinary.interp F).callS (binOp .exponent) [] [x] [(k, 0)] τ s).bind
    (fun s' => ((SampledBinary.interp F).callS (base (.lit 2)) [] [] [(k, 1)] τ s').bind
      (fun s'' => (SampledBinary.interp F).callS (base .add) [] [(k, 0), (k, 1)] [z] τ s''))).map
      (fun out => ⟨out.store.pop, out.pos⟩) = some (m.upd z v)
  rw [hstep1, Option.bind_some, hstep2, Option.bind_some, hstep3, Option.map_some]
  change some (Mem.mk ((((m.store.push 2).upd k 0 e).upd k 1 two).upd z.1 z.2 v).pop m.pos) = _
  rw [Store.pop_upd_of_lt (by simp [k]; omega), Store.pop_upd_top (by simp [k]),
    Store.pop_upd_top (by simp [k]), Store.pop_push]
  rfl

private theorem minimumEval (F : WordFormat K) {m : Mem K} {x y z : ℕ × ℕ} {a b : K}
    (τ : Tape K) (hx : m.store.get x.1 x.2 = some a) (hy : m.store.get y.1 y.2 = some b)
    (hz : z.2 < m.store.len z.1) :
    eval (SampledBinary.interp F) τ minimum (Env.frame [] [x, y, z]) m =
      some (m.upd z (if F.decode a ≤ F.decode b then a else b)) := by
  have hc : IsCmp F.decode (SampledBinary.interp F) := by
    intro q d ins m xs h
    change (m.readBlocks ins q.lens).map (q.fn F.decode) = _
    rw [h]; rfl
  change (((SampledBinary.interp F).test (Has.inj CmpTst.le) [] [x, y] m).bind
    (fun c => if c then (SampledBinary.interp F).callS (base .copy) [] [x] [z] τ m
      else (SampledBinary.interp F).callS (base .copy) [] [y] [z] τ m)) = _
  rw [hc.test_le hx hy, Option.bind_some]
  by_cases hab : F.decode a ≤ F.decode b
  · simpa [hab] using call1 (scalarBasic F .copy) (τ := τ) hx hz (v := a) rfl
  · simpa [hab] using call1 (scalarBasic F .copy) (τ := τ) hy hz (v := b) rfl

private theorem liftBasic {F : WordFormat K} {op : ParameterOp} {b : BasicOp}
    (ht : scheduleTable (.inr op) = .inr (base b)) :
    ScalarCall ((SampledBinary.interp F).link scheduleTable) (.inr op) (basicWord F b) := by
  intro ins z τ m vs v hl hv hz hr
  rw [Interp.link_callS_inr _ ht]
  exact scalarBasic F b ins z τ m vs v hl hv hz hr

private theorem liftBinary {F : WordFormat K} {op : ParameterOp} {b : BinaryOp}
    (ht : scheduleTable (.inr op) = .inr (binOp b)) :
    ScalarCall ((SampledBinary.interp F).link scheduleTable) (.inr op) (binaryPrimitive F b) := by
  intro ins z τ m vs v hl hv hz hr
  rw [Interp.link_callS_inr _ ht]
  exact scalarBinary F b ins z τ m vs v hl hv hz hr

private theorem readLength {A : Type} {f : A → Option K} {xs : List A} {vs : List K}
    (h : xs.mapM f = some vs) : xs.length = vs.length := by
  induction xs generalizing vs with
  | nil => obtain rfl := mapM_nil_eq_some.mp h; rfl
  | cons x xs ih =>
    obtain ⟨v, ws, _, tail, rfl⟩ := mapM_cons_eq_some.mp h
    simp [ih tail]

private theorem liftUnary {F : WordFormat K} {op : ParameterOp} {g : K → Option K}
    {body : Stmt SampledBinary.Operation ScalarIndex.Queries}
    (ht : scheduleTable (.inr op) = .inl ⟨0, 1, 1, body⟩)
    (hrun : ∀ (τ : Tape K) (m : Mem K) (x z : ℕ × ℕ) (a v : K),
      m.store.get x.1 x.2 = some a → z.2 < m.store.len z.1 → g a = some v →
      eval (SampledBinary.interp F) τ body (Env.frame [] [x, z]) m = some (m.upd z v)) :
    ScalarCall ((SampledBinary.interp F).link scheduleTable) (.inr op) (applyWord (.un g)) := by
  intro ins z τ m vs v hl hv hz hr
  have len := readLength hv
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> try contradiction
  rcases List.length_eq_one_iff.mp (show ins.length = 1 by simpa using len) with ⟨x, rfl⟩
  obtain ⟨a', _, hx, hnil, eq⟩ := mapM_cons_eq_some.mp hv
  obtain rfl := mapM_nil_eq_some.mp hnil
  have heq : a = a' := (List.cons.inj eq).1
  subst a'
  rw [Interp.link_callS_inl _ ht, if_pos hl]
  exact hrun τ m x z a v hx hz hr

private theorem liftMinimum (F : WordFormat K) :
    ScalarCall ((SampledBinary.interp F).link scheduleTable) (.inr (.binary .min))
      (applyWord (.bin (fun a b => some (if F.decode a ≤ F.decode b then a else b)))) := by
  intro ins z τ m vs v hl hv hz hr
  have len := readLength hv
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> try contradiction
  rcases ins with _ | ⟨x, _ | ⟨y, _ | ⟨w, ins⟩⟩⟩ <;> simp at len
  obtain ⟨a', _, hx, tail, eq⟩ := mapM_cons_eq_some.mp hv
  obtain ⟨b', _, hy, hnil, eq'⟩ := mapM_cons_eq_some.mp tail
  obtain rfl := mapM_nil_eq_some.mp hnil
  subst_vars
  simp only [List.cons.injEq] at eq
  obtain ⟨rfl, rfl, -⟩ := eq
  change some _ = some v at hr
  cases hr
  rw [Interp.link_callS_inl _ (rfl : scheduleTable (.inr (.binary .min)) = .inl ⟨0, 2, 1, minimum⟩),
    if_pos hl]
  exact minimumEval F τ hx hy hz

/-- Each defined finite register operation is the actual call made by the binary schedule. -/
theorem parameterWord_call (F : WordFormat K) (op : ParameterOp) :
    ScalarCall ((SampledBinary.interp F).link scheduleTable) (.inr op) (parameterWord F op) := by
  cases op with
  | constant q => exact liftBasic (b := .lit q) rfl
  | unary u =>
    cases u with
    | sqrt => exact liftBinary (b := .sqrt) rfl
    | floor => exact liftBinary (b := .floor) rfl
    | ceil => exact liftBinary (b := .ceil) rfl
    | log | logTwo =>
      apply liftUnary (F := F) (op := .unary _) (body := upperLog) (g := upperWord F) rfl
      exact fun τ _ _ _ _ _ => upperEval F τ
    | exp =>
      apply liftUnary (F := F) (op := .unary .exp) (g := fun _ => F.round 3) rfl
      intro τ m x z a v _ hz hv
      exact call0 (scalarBasic F (.lit 3)) hz hv
    | binaryScale =>
      intro ins z τ m vs v _ _ _ hv
      cases vs with
      | nil => contradiction
      | cons a as => cases as <;> contradiction
    | round => exact liftBasic (b := .copy) rfl
  | binary b =>
    cases b with
    | add => exact liftBasic (b := .add) rfl
    | sub => exact liftBasic (b := .sub) rfl
    | mul => exact liftBasic (b := .mul) rfl
    | div => exact liftBasic (b := .div) rfl
    | min => exact liftMinimum F

/-- Locations of the five outputs in the nonzero branch of the range-safe driver. -/
def parameterOutputs : List (ℕ × ℕ) := [(6, 0), (6, 1), (6, 2), (7, 0), (7, 1)]

/-- All cells available for writes during the scoped parameter calculation. -/
def parameterCells : List (ℕ × ℕ) := parameterOutputs ++ (List.range 65).map (fun i => (10, i))

/-- Caller frame for the schedule after the maximum-component pass. -/
def parameterFrame (n : ℕ) := Env.frame [n] [(1, 0), (2, 0), (6, 0), (7, 0), (7, 1)]

/-- A finite schedule trace contains only local operand and result checks on scalar values:
the dimension conversion and the fixed arithmetic block. It can be verified from the input
words without executing bisection or supplying any output matrices. -/
structure ParameterTrace (F : WordFormat K) (n : ℕ) (δ p : K) where
  /-- The unique value at each initialized location in this single-assignment block. -/
  word : ℕ × ℕ → K
  /-- Stored accuracy request. -/
  delta : word (1, 0) = δ
  /-- Stored failure probability. -/
  prob : word (2, 0) = p
  /-- The bounded word conversion of the order succeeds. -/
  order : F.round n = some (word (10, 0))
  /-- Local operations run on the actual binary words of the block, including checked ties,
  reciprocal operands and the outputs. -/
  instructions : scheduleTraceChecks ((parameterFrame n).pushBuf 10) (parameterWord F) word
    parameterOutputs parameterCells [(1, 0), (2, 0), (10, 0)] scheduleParameterInstructions

/-- Independently evaluate the fixed instruction list on the three input words and recover
its trace. The check involves only the scalar setup, including its range checks. -/
noncomputable def ParameterTrace.compute (F : WordFormat K) (n : ℕ) (δ p : K) :
    Option (ParameterTrace F n δ p) := by
  classical
  exact do
    let N ← F.round n
    let initial : ℕ × ℕ → Option K := fun
      | (1, 0) => some δ
      | (2, 0) => some p
      | (10, 0) => some N
      | _ => none
    let writes ← ScalarIns.evalBlock (parameterWord F) ((parameterFrame n).pushBuf 10)
      scheduleParameterInstructions initial
    let V (z : ℕ × ℕ) := ((writes.lookup z).orElse fun _ => initial z).getD F.zero
    if h : V (1, 0) = δ ∧ V (2, 0) = p ∧ F.round n = some (V (10, 0)) ∧
      scheduleTraceChecks ((parameterFrame n).pushBuf 10) (parameterWord F) V
        parameterOutputs parameterCells [(1, 0), (2, 0), (10, 0)] scheduleParameterInstructions then
      some ⟨V, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    else none

private theorem pos_updCells (m : Mem K) (ws : List ((ℕ × ℕ) × K)) :
    (m.updCells ws).pos = m.pos := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih => exact ih _

private theorem dimensionCall (F : WordFormat K) {n : ℕ} {w : K} (hr : F.round n = some w)
    {m : Mem K} {τ : Tape K} (hz : 0 < m.store.len 10) :
    Writes .total ((SampledBinary.interp F).link (automaticScalarTable.comp scheduleTable)) τ
      (.call (Has.inj IndexOp.toScalar) [.var 0] [] [⟨5, .const 0⟩])
      ((parameterFrame n).pushBuf 10) (Store.inBlock 10 0 1)
      (fun t => t.pos = m.pos ∧ t.store.get 10 0 = some w) m := by
  let f := SampledBinary.functions F (.inr (.inr .toScalar))
  have hI : ((SampledBinary.interp F).link (automaticScalarTable.comp scheduleTable)).IsFn
      .total (Has.inj IndexOp.toScalar) f AnyOperands :=
    Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (SampledBinary.functions F) .total
      (.inr (.inr .toScalar)) AnyOperands
  refine (writes_call_cell hI (d := [n]) (a := []) (z := (10, 0)) (k := 0) rfl rfl rfl
    rfl rfl rfl trivial (fun _ => ?_)).mono le_rfl ?_
  · refine ⟨by simpa using Store.lt_length_of_lt_len hz, ⟨[], rfl, [[w]], ?_, rfl⟩, hz⟩
    change (F.round (↑n : ℝ)).map _ = _
    simp [hr]
  · rintro t _ ⟨pos, xs, v, hxs, hout, hrel⟩
    change some [] = some xs at hxs
    obtain rfl := Option.some.inj hxs
    change (F.round (↑n : ℝ)).map _ = _ at hrel
    simp only [hr, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hrel
    exact ⟨by simpa using pos, hrel ▸ hout⟩

/-- The actual linked binary setup reads the three input words, evaluates its arithmetic
trace, and returns unit radius, tolerance, threshold and both caps at the recorded addresses. -/
theorem schedule_writes (F : WordFormat K) {n : ℕ} {δ p : K} (trace : ParameterTrace F n δ p)
    {m : Mem K} (τ : Tape K) (len : m.store.length = 10)
    (hd : m.store.get 1 0 = some δ) (hp : m.store.get 2 0 = some p)
    (hpar : 3 ≤ m.store.len 6) (hlim : 2 ≤ m.store.len 7) :
    Writes .total (SampledBinary.interp F) τ
      ((automaticSchedule (Op := AutomaticOp)).link (automaticScalarTable.comp scheduleTable))
      (parameterFrame n) (Fp.cells parameterOutputs)
      (fun t => t.pos = m.pos ∧ ∀ z ∈ parameterOutputs,
        t.store.cellFn z = some (trace.word z)) m := by
  apply Writes.link
  rw [automaticSchedule_eq_scalarBlock]
  apply writes_allocs_preserving_post (lens := [.const 65]) (ns := [65]) rfl
  · intro s s' pos hbelow h
    refine ⟨h.1, fun z hz => ?_⟩
    have hzlt : z.1 < m.store.length := by
      rw [len]
      simp only [parameterOutputs, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> decide
    exact hbelow.get_of hzlt (h.2 z hz)
  · intro s hs hlen below
    have h65 : s.len 10 = 65 := by simpa [len] using hlen 0 (by decide)
    rw [len]
    apply Writes.seq_le (dimensionCall F trace.order (m := ⟨s, m.pos⟩) (by simp [h65]))
    · rintro b i ⟨rfl, -, -⟩
      exact Or.inr (Nat.le_refl 10)
    · intro t fr post
      have valid : ∀ z ∈ [(1, 0), (2, 0), (10, 0)],
          t.store.cellFn z = some (trace.word z) := by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · rw [trace.delta]
          exact (fr.2 1 0 (by simp [Store.inBlock])).trans (below.get_of (by omega) hd)
        · rw [trace.prob]
          exact (fr.2 2 0 (by simp [Store.inBlock])).trans (below.get_of (by omega) hp)
        · exact post.2
      have room : ∀ z ∈ parameterCells, z.2 < t.store.len z.1 := by
        intro z hz
        rw [fr.len_eq]
        rcases List.mem_append.mp hz with outs | scratch
        · simp only [parameterOutputs, List.mem_cons, List.not_mem_nil, or_false] at outs
          rcases outs with rfl | rfl | rfl | rfl | rfl <;> dsimp <;>
            first | rw [(below 6 (by omega)).1]; omega | rw [(below 7 (by omega)).1]; omega
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp scratch
          simpa [h65] using List.mem_range.mp hi
      obtain ⟨ws, hw, hroom, hout⟩ := scheduleTraceChecks_sound trace.instructions room valid
      have calls (o : ParameterOp) : ScalarCall
          ((SampledBinary.interp F).link (automaticScalarTable.comp scheduleTable))
          (Has.inj o) (parameterWord F o) := by
        rw [← Interp.link_comp]
        intro a b τ m vs v hl hv hz hr
        rw [Interp.link_callS_inr _ (rfl : automaticScalarTable (Has.inj o) = .inr (.inr o))]
        exact parameterWord_call F o a b τ m vs v hl hv hz hr
      refine (writes_scalarBlock_lift calls hw (fun w h => room _ (hroom _ h))).mono ?_ ?_
      · intro b i h
        obtain ⟨w, hw, e⟩ := List.mem_map.mp h
        obtain hout | hs := List.mem_append.mp (hroom w hw)
        · apply Or.inl
          change (b, i) ∈ parameterOutputs
          rwa [← e]
        · obtain ⟨j, _, hj⟩ := List.mem_map.mp hs
          have hb : b = 10 := (congrArg Prod.fst (hj.trans e)).symm
          exact Or.inr (by rw [hb]; exact Nat.le_refl 10)
      · rintro u _ rfl
        exact ⟨(pos_updCells _ _).trans post.1, hout⟩

/-- The supplied-kernel driver executes the same word-level schedule and returns its same
five parameter words. Its matrix kernels are absent throughout the parameter block. -/
theorem kernelSchedule_writes [Inhabited K] (F : WordFormat K) (mm : MatMulMap (K × K))
    (qr : QRMap (K × K)) {n : ℕ} {δ p : K} (trace : ParameterTrace F n δ p)
    {m : Mem K} (τ : Tape K) (len : m.store.length = 10)
    (hd : m.store.get 1 0 = some δ) (hp : m.store.get 2 0 = some p)
    (hpar : 3 ≤ m.store.len 6) (hlim : 2 ≤ m.store.len 7) :
    Writes .total (kernelInterp F mm qr) τ
      ((automaticSchedule (Op := AutomaticOp)).link kernelTable)
      (parameterFrame n) (Fp.cells parameterOutputs)
      (fun t => t.pos = m.pos ∧ ∀ z ∈ parameterOutputs,
        t.store.cellFn z = some (trace.word z)) m := by
  let keep : Table SampledBinary.Operation KernelOperation ScalarIndex.Queries :=
    fun o => .inr (.inl o)
  let s := (automaticSchedule (Op := AutomaticOp) (Tst := ScalarIndex.Queries)).link
    (automaticScalarTable.comp scheduleTable)
  change Writes .total _ _ (s.link keep) _ _ _ m
  apply Writes.link
  have he : (kernelInterp F mm qr).link keep = SampledBinary.interp F := by rfl
  rw [he]
  exact schedule_writes F trace τ len hd hp hpar hlim

end NLAlib.SpectralBisection.BinaryPrograms
