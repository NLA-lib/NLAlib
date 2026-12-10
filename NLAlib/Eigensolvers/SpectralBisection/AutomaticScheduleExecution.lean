/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.AutomaticProgram
public import NLAlib.Eigensolvers.SpectralBisection.AutomaticScheduleValues
public import NLAlib.Ops.Logic.Scalar
public import NLAlib.Ops.Logic.IndexLiteral
public import NLAlib.Ops.Logic.Allocation

/-!
# Execution of the scalar operations in the bisection schedule

## Main results

* `NLAlib.SpectralBisection.automaticSchedule_writes` proves execution of the schedule in its
  caller’s frame and preservation of the random tape position.
* `NLAlib.SpectralBisection.scheduleWord_parameters` identifies the five resulting words.
-/

@[expose] public section

namespace NLAlib.SpectralBisection
open Ops

/-- The scalar value written by a parameter operation on its operand words. -/
noncomputable def ParameterOp.evalWords (round : ℝ → ℝ) (op : ParameterOp)
    (xs : List ℝ) : Option ℝ := do
  let [[y]] ← (op.function round).fn [] [] (xs.map fun x => [x]) | none
  return y

/-- Each elementary parameter operation writes one cell and preserves the rest of the store.
Its output cell may alias an input. -/
theorem ParameterContracts.scalarCall {Op Tst : Type} [Has ParameterOp Op]
    {I : Interp Op Tst ℝ} {round : ℝ → ℝ} (hc : ParameterContracts I round)
    (op : ParameterOp) : ScalarCall I (Has.inj op) (op.evalWords round) := by
  intro ins z τ m vs v _ hvs hz hg
  apply (hc op).callS_eq (d := []) (ins := ins) (outs := [z]) trivial
  rcases ins with _ | ⟨x, _ | ⟨y, _ | ⟨w, ins⟩⟩⟩
  · obtain rfl := mapM_nil_eq_some.mp hvs
    cases op <;> simp only [ParameterOp.evalWords, ParameterOp.function, BlockFn.const,
      BlockFn.un, BlockFn.bin, Option.map_some, List.map_nil, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.some.injEq,
      reduceCtorEq] at hg
    subst v
    exact BlockFn.apply_const_eq_some_iff.mpr ⟨hz, rfl⟩
  · obtain ⟨u, vs', hu, hvs', rfl⟩ := mapM_cons_eq_some.mp hvs
    obtain rfl := mapM_nil_eq_some.mp hvs'
    cases op <;> simp only [ParameterOp.evalWords, ParameterOp.function, BlockFn.const,
      BlockFn.un, BlockFn.bin, Option.map_some, List.map_cons, List.map_nil, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.some.injEq,
      reduceCtorEq] at hg
    subst v
    exact BlockFn.apply_un_eq_some_iff.mpr ⟨u, _, hu, rfl, hz, rfl⟩
  · obtain ⟨u, vs', hu, hvs', rfl⟩ := mapM_cons_eq_some.mp hvs
    obtain ⟨u', vs'', hu', hvs'', rfl⟩ := mapM_cons_eq_some.mp hvs'
    obtain rfl := mapM_nil_eq_some.mp hvs''
    cases op <;> simp only [ParameterOp.evalWords, ParameterOp.function, BlockFn.const,
      BlockFn.un, BlockFn.bin, Option.map_some, List.map_cons, List.map_nil, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.some.injEq,
      reduceCtorEq] at hg
    subst v
    exact BlockFn.apply_bin_eq_some_iff.mpr ⟨u, u', _, hu, hu', rfl, hz, rfl⟩
  · obtain ⟨u, vs', hu, hvs', rfl⟩ := mapM_cons_eq_some.mp hvs
    obtain ⟨u', vs'', hu', hvs'', rfl⟩ := mapM_cons_eq_some.mp hvs'
    obtain ⟨u'', vs''', hu'', hvs''', rfl⟩ := mapM_cons_eq_some.mp hvs''
    cases op <;> simp [ParameterOp.evalWords, ParameterOp.function, BlockFn.const,
      BlockFn.un, BlockFn.bin] at hg

/-- The parameter instructions as a scalar block. The leading dimension conversion uses
the dense index operation and precedes this block. -/
def scheduleParameterInstructions : List (ScalarIns ParameterOp) :=
  let delta : Operand := ⟨0, .var 1⟩
  let prob : Operand := ⟨1, .var 2⟩
  let par (i : ℕ) : Operand := ⟨2, if i = 0 then .var 3 else .var 3 + .const i⟩
  let L : Operand := ⟨3, .var 4⟩
  let cap : Operand := ⟨4, .var 5⟩
  let t (i : ℕ) : Operand := ⟨5, .const i⟩
  [⟨.constant 1, [], par 0⟩,
   ⟨.constant 2, [], t 2⟩,
   ⟨.constant 5, [], t 3⟩,
   ⟨.constant 64, [], t 4⟩,
   ⟨.constant 52, [], t 5⟩,
   ⟨.constant 96, [], t 6⟩,
   ⟨.constant 12, [], t 7⟩,
   ⟨.constant 16, [], t 8⟩,
   ⟨.constant (3/4), [], t 9⟩,
   ⟨.constant (1/32768), [], t 10⟩,
   ⟨.constant (5/2), [], t 11⟩,
   ⟨.unary .sqrt, [t 0], t 12⟩,
   ⟨.unary .floor, [t 12], t 13⟩,
   ⟨.binary .add, [t 13, par 0], t 14⟩,
   ⟨.binary .mul, [t 4, t 14], t 15⟩,
   ⟨.binary .div, [delta, t 15], t 16⟩,
   ⟨.binary .min, [t 10, t 16], par 1⟩,
   ⟨.binary .div, [par 0, par 1], t 18⟩,
   ⟨.unary .logTwo, [t 18], t 19⟩,
   ⟨.unary .ceil, [t 19], t 20⟩,
   ⟨.binary .add, [t 20, t 3], L⟩,
   ⟨.binary .add, [L, par 0], t 22⟩,
   ⟨.binary .min, [t 0, t 22], t 23⟩,
   ⟨.binary .mul, [t 0, t 23], t 24⟩,
   ⟨.unary .exp, [par 0], t 25⟩,
   ⟨.binary .min, [t 0, t 25], t 26⟩,
   ⟨.binary .mul, [t 24, t 26], t 27⟩,
   ⟨.unary .sqrt, [t 27], t 28⟩,
   ⟨.binary .mul, [t 6, t 24], t 29⟩,
   ⟨.binary .div, [t 29, prob], t 30⟩,
   ⟨.unary .log, [t 30], t 31⟩,
   ⟨.unary .sqrt, [t 31], t 32⟩,
   ⟨.unary .sqrt, [t 2], t 33⟩,
   ⟨.binary .mul, [t 2, t 33], t 34⟩,
   ⟨.binary .mul, [t 34, t 12], t 35⟩,
   ⟨.binary .add, [t 35, t 32], t 36⟩,
   ⟨.binary .mul, [L, L], t 37⟩,
   ⟨.binary .mul, [t 5, t 37], t 38⟩,
   ⟨.binary .mul, [t 2, L], t 39⟩,
   ⟨.binary .sub, [t 39, par 0], t 40⟩,
   ⟨.binary .mul, [t 38, t 40], t 41⟩,
   ⟨.binary .mul, [t 41, t 28], t 42⟩,
   ⟨.binary .mul, [t 42, t 36], t 43⟩,
   ⟨.binary .sub, [L, par 0], t 44⟩,
   ⟨.binary .mul, [t 44, t 44], t 45⟩,
   ⟨.binary .mul, [t 45, par 1], t 46⟩,
   ⟨.unary .sqrt, [prob], t 47⟩,
   ⟨.binary .mul, [t 46, t 47], t 48⟩,
   ⟨.binary .div, [t 48, t 43], t 49⟩,
   ⟨.binary .mul, [t 9, t 49], t 50⟩,
   ⟨.unary .round, [t 50], par 2⟩,
   ⟨.binary .mul, [t 7, t 0], t 52⟩,
   ⟨.binary .mul, [t 52, L], t 53⟩,
   ⟨.binary .mul, [t 53, t 22], t 54⟩,
   ⟨.binary .div, [t 54, prob], t 55⟩,
   ⟨.unary .logTwo, [t 55], t 56⟩,
   ⟨.binary .mul, [t 2, t 56], t 57⟩,
   ⟨.binary .mul, [t 8, t 0], t 58⟩,
   ⟨.binary .div, [t 58, par 2], t 59⟩,
   ⟨.unary .logTwo, [t 59], t 60⟩,
   ⟨.unary .logTwo, [t 60], t 61⟩,
   ⟨.binary .add, [t 11, t 57], t 62⟩,
   ⟨.binary .add, [t 62, t 61], t 63⟩,
   ⟨.unary .ceil, [t 63], cap⟩]

/-- The scratch allocation, dimension load and elementary instruction sequence of the
automatic schedule agree with its executable syntax. -/
theorem automaticSchedule_eq_scalarBlock {Op Tst : Type} [Has ParameterOp Op] [Has IndexOp Op] :
    automaticSchedule (Op := Op) (Tst := Tst) = .alloc (.const 65)
      (.seq (.call (Has.inj IndexOp.toScalar) [.var 0] [] [⟨5, .const 0⟩])
        (.scalarBlock (scheduleParameterInstructions.map ScalarIns.lift))) := by
  rfl

/-- The environment after allocating the automatic driver's scratch buffers. -/
def scheduleEnv (n : ℕ) : Env :=
  (Env.frame [n] [(1, 0), (2, 0), (5, 0), (6, 0), (6, 1)]).pushBuf 10

/-- Values after each successive instruction in the parameter schedule. -/
noncomputable def scheduleRegisters (n : ℕ) (δ p : ℝ) (round : ℝ → ℝ) : List ℝ :=
  let v0 : ℝ := (1 : ℚ)
  let v1 : ℝ := (2 : ℚ)
  let v2 : ℝ := (5 : ℚ)
  let v3 : ℝ := (64 : ℚ)
  let v4 : ℝ := (52 : ℚ)
  let v5 : ℝ := (96 : ℚ)
  let v6 : ℝ := (12 : ℚ)
  let v7 : ℝ := (16 : ℚ)
  let v8 : ℝ := ((3/4) : ℚ)
  let v9 : ℝ := ((1/32768) : ℚ)
  let v10 : ℝ := ((5/2) : ℚ)
  let v11 : ℝ := Real.sqrt (n : ℝ)
  let v12 : ℝ := ⌊v11⌋₊
  let v13 : ℝ := v12 + v0
  let v14 : ℝ := v3 * v13
  let v15 : ℝ := δ / v14
  let v16 : ℝ := min v9 v15
  let v17 : ℝ := v0 / v16
  let v18 : ℝ := Real.logb 2 v17
  let v19 : ℝ := ⌈v18⌉₊
  let v20 : ℝ := v19 + v2
  let v21 : ℝ := v20 + v0
  let v22 : ℝ := min (n : ℝ) v21
  let v23 : ℝ := (n : ℝ) * v22
  let v24 : ℝ := Real.exp v0
  let v25 : ℝ := min (n : ℝ) v24
  let v26 : ℝ := v23 * v25
  let v27 : ℝ := Real.sqrt v26
  let v28 : ℝ := v5 * v23
  let v29 : ℝ := v28 / p
  let v30 : ℝ := Real.log v29
  let v31 : ℝ := Real.sqrt v30
  let v32 : ℝ := Real.sqrt v1
  let v33 : ℝ := v1 * v32
  let v34 : ℝ := v33 * v11
  let v35 : ℝ := v34 + v31
  let v36 : ℝ := v20 * v20
  let v37 : ℝ := v4 * v36
  let v38 : ℝ := v1 * v20
  let v39 : ℝ := v38 - v0
  let v40 : ℝ := v37 * v39
  let v41 : ℝ := v40 * v27
  let v42 : ℝ := v41 * v35
  let v43 : ℝ := v20 - v0
  let v44 : ℝ := v43 * v43
  let v45 : ℝ := v44 * v16
  let v46 : ℝ := Real.sqrt p
  let v47 : ℝ := v45 * v46
  let v48 : ℝ := v47 / v42
  let v49 : ℝ := v8 * v48
  let v50 : ℝ := round v49
  let v51 : ℝ := v6 * (n : ℝ)
  let v52 : ℝ := v51 * v20
  let v53 : ℝ := v52 * v21
  let v54 : ℝ := v53 / p
  let v55 : ℝ := Real.logb 2 v54
  let v56 : ℝ := v1 * v55
  let v57 : ℝ := v7 * (n : ℝ)
  let v58 : ℝ := v57 / v50
  let v59 : ℝ := Real.logb 2 v58
  let v60 : ℝ := Real.logb 2 v59
  let v61 : ℝ := v10 + v56
  let v62 : ℝ := v61 + v60
  let v63 : ℝ := ⌈v62⌉₊
  [v0, v1, v2, v3, v4, v5, v6, v7,
   v8, v9, v10, v11, v12, v13, v14, v15,
   v16, v17, v18, v19, v20, v21, v22, v23,
   v24, v25, v26, v27, v28, v29, v30, v31,
   v32, v33, v34, v35, v36, v37, v38, v39,
   v40, v41, v42, v43, v44, v45, v46, v47,
   v48, v49, v50, v51, v52, v53, v54, v55,
   v56, v57, v58, v59, v60, v61, v62, v63]

/-- The mathematical value assigned to each initialized word of the schedule's straight-line
code. The register numbers are physical offsets in its scoped workspace. -/
noncomputable def scheduleWord (n : ℕ) (δ p : ℝ) (round : ℝ → ℝ) :
    ℕ × ℕ → ℝ :=
  let regs := scheduleRegisters n δ p round
  fun
    | (1, 0) => δ
    | (2, 0) => p
    | (10, 0) => (n : ℝ)
    | (5, 0) => regs.getD 0 0
    | (10, 2) => regs.getD 1 0
    | (10, 3) => regs.getD 2 0
    | (10, 4) => regs.getD 3 0
    | (10, 5) => regs.getD 4 0
    | (10, 6) => regs.getD 5 0
    | (10, 7) => regs.getD 6 0
    | (10, 8) => regs.getD 7 0
    | (10, 9) => regs.getD 8 0
    | (10, 10) => regs.getD 9 0
    | (10, 11) => regs.getD 10 0
    | (10, 12) => regs.getD 11 0
    | (10, 13) => regs.getD 12 0
    | (10, 14) => regs.getD 13 0
    | (10, 15) => regs.getD 14 0
    | (10, 16) => regs.getD 15 0
    | (5, 1) => regs.getD 16 0
    | (10, 18) => regs.getD 17 0
    | (10, 19) => regs.getD 18 0
    | (10, 20) => regs.getD 19 0
    | (6, 0) => regs.getD 20 0
    | (10, 22) => regs.getD 21 0
    | (10, 23) => regs.getD 22 0
    | (10, 24) => regs.getD 23 0
    | (10, 25) => regs.getD 24 0
    | (10, 26) => regs.getD 25 0
    | (10, 27) => regs.getD 26 0
    | (10, 28) => regs.getD 27 0
    | (10, 29) => regs.getD 28 0
    | (10, 30) => regs.getD 29 0
    | (10, 31) => regs.getD 30 0
    | (10, 32) => regs.getD 31 0
    | (10, 33) => regs.getD 32 0
    | (10, 34) => regs.getD 33 0
    | (10, 35) => regs.getD 34 0
    | (10, 36) => regs.getD 35 0
    | (10, 37) => regs.getD 36 0
    | (10, 38) => regs.getD 37 0
    | (10, 39) => regs.getD 38 0
    | (10, 40) => regs.getD 39 0
    | (10, 41) => regs.getD 40 0
    | (10, 42) => regs.getD 41 0
    | (10, 43) => regs.getD 42 0
    | (10, 44) => regs.getD 43 0
    | (10, 45) => regs.getD 44 0
    | (10, 46) => regs.getD 45 0
    | (10, 47) => regs.getD 46 0
    | (10, 48) => regs.getD 47 0
    | (10, 49) => regs.getD 48 0
    | (10, 50) => regs.getD 49 0
    | (5, 2) => regs.getD 50 0
    | (10, 52) => regs.getD 51 0
    | (10, 53) => regs.getD 52 0
    | (10, 54) => regs.getD 53 0
    | (10, 55) => regs.getD 54 0
    | (10, 56) => regs.getD 55 0
    | (10, 57) => regs.getD 56 0
    | (10, 58) => regs.getD 57 0
    | (10, 59) => regs.getD 58 0
    | (10, 60) => regs.getD 59 0
    | (10, 61) => regs.getD 60 0
    | (10, 62) => regs.getD 61 0
    | (10, 63) => regs.getD 62 0
    | (6, 1) => regs.getD 63 0
    | _ => 0


/-- A scalar trace checks the address, availability and word result of each parameter operation. -/
def scheduleTraceChecks {K : Type} (ρ : Env) (sem : ParameterOp → List K → Option K)
    (value : (ℕ × ℕ) → K)
    (required allowed : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ScalarIns ParameterOp) → Prop
  | known, [] => required.all known.contains = true
  | known, x :: xs =>
    let ins := (Operand.evalList ρ x.ins).getD []
    let out := (x.out.eval ρ).getD (0, 0)
    Operand.evalList ρ x.ins = some ins ∧ x.out.eval ρ = some out ∧
    ins.all known.contains = true ∧ allowed.contains out = true ∧
    sem x.op (ins.map value) = some (value out) ∧
    scheduleTraceChecks ρ sem value required allowed (out :: known) xs

private theorem readList {K : Type} {f : (ℕ × ℕ) → Option K} {V : (ℕ × ℕ) → K} {xs : List (ℕ × ℕ)}
    (h : ∀ z ∈ xs, f z = some (V z)) : xs.mapM f = some (xs.map V) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, h x (by simp), ih (fun z hz => h z (by simp [hz]))]
    rfl

private theorem updatedCell {K : Type} {m : Mem K} {z : (ℕ × ℕ)} (v : K)
    (hz : z.2 < m.store.len z.1) :
    (m.upd z v).store.cellFn = Function.update m.store.cellFn z (some v) := by
  funext y
  by_cases hy : y = z
  · subst hy
    simp [Store.cellFn, Store.get_upd_self hz]
  · rw [Function.update_of_ne hy]
    simp only [Store.cellFn, Mem.store_upd]
    exact Store.get_upd_of_ne (by
      by_contra hc
      push Not at hc
      exact hy (Prod.ext hc.1 hc.2)) v

/-- A checked data trace gives the actual ordered writes on any stored-word type. -/
theorem scheduleTraceChecks_sound {K : Type} {ρ : Env} {sem : ParameterOp → List K → Option K}
    {V : (ℕ × ℕ) → K}
    {required allowed known : List (ℕ × ℕ)} {xs : List (ScalarIns ParameterOp)}
    (h : scheduleTraceChecks ρ sem V required allowed known xs) {m : Mem K}
    (room : ∀ z ∈ allowed, z.2 < m.store.len z.1)
    (valid : ∀ z ∈ known, m.store.cellFn z = some (V z)) :
    ∃ ws, ScalarIns.evalBlock sem ρ xs m.store.cellFn = some ws ∧
      (∀ w ∈ ws, w.1 ∈ allowed) ∧
      ∀ z ∈ required, (m.updCells ws).store.cellFn z = some (V z) := by
  induction xs generalizing known m with
  | nil =>
    refine ⟨[], rfl, by simp, fun z hz => valid z ?_⟩
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h z hz)
  | cons x xs ih =>
    obtain ⟨hi, ho, hread, hroom, hv, hnext⟩ := h
    let z : (ℕ × ℕ) := (x.out.eval ρ).getD (0, 0)
    have haz : z ∈ allowed := List.contains_iff_mem.mp hroom
    have hcell := updatedCell (V z) (room z haz)
    have hvs := readList fun y hy => valid y (List.contains_iff_mem.mp
      (List.all_eq_true.mp hread y hy))
    obtain ⟨ws, hw, hwroom, hfinal⟩ := ih hnext (m := m.upd z (V z))
      (fun y hy => by simpa using room y hy) (by
        intro y hy
        rw [hcell]
        by_cases h : y = z
        · subst y; simp
        · rw [Function.update_of_ne h]
          exact valid y ((List.mem_cons.mp hy).resolve_left h))
    refine ⟨(z, V z) :: ws, ?_, ?_, hfinal⟩
    · rw [hcell] at hw
      rw [ScalarIns.evalBlock, hi, Option.bind_some, hvs, Option.bind_some, ho,
        Option.bind_some, hv, Option.bind_some, hw]
      rfl
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact haz
      · exact hwroom _ hw

/-- Radius, tolerance, threshold, depth and sign cap in the allocated driver frame. -/
def scheduleOutputs : List (ℕ × ℕ) := [(5, 0), (5, 1), (5, 2), (6, 0), (6, 1)]
/-- The five outputs and the scalar scratch of the parameter block. -/
def scheduleWrites : List (ℕ × ℕ) :=
  scheduleOutputs ++ (List.range 65).map fun i => (10, i)

/-- Each actual schedule instruction reads initialized words and produces the scalar value
at its destination. All addresses and def-use relations are checked on the compiled block. -/
private theorem scheduleChecks (n : ℕ) (δ p : ℝ) (round : ℝ → ℝ) :
    scheduleTraceChecks (scheduleEnv n) (ParameterOp.evalWords round) (scheduleWord n δ p round)
      scheduleOutputs scheduleWrites
      [(1, 0), (2, 0), (10, 0)] scheduleParameterInstructions := by
  repeat' first | exact rfl | apply And.intro

private theorem updCells_pos {K : Type} (m : Mem K) (ws : List ((ℕ × ℕ) × K)) :
    (m.updCells ws).pos = m.pos := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    change ((m.upd w.1 w.2).updCells ws).pos = m.pos
    exact ih _

/-- Running the arithmetic part of the schedule at its actual frame writes all five
outputs and preserves every cell outside the scoped workspace and parameter outputs. -/
theorem scheduleTrace_arithmetic_writes {K Op Tst : Type} [Has ParameterOp Op]
    {I : Interp Op Tst K} {τ : Tape K} {sem : ParameterOp → List K → Option K}
    (calls : ∀ op, ScalarCall I (Has.inj op) (sem op)) (n : ℕ) {V : (ℕ × ℕ) → K} {m : Mem K}
    (trace : scheduleTraceChecks (scheduleEnv n) sem V scheduleOutputs scheduleWrites
      [(1, 0), (2, 0), (10, 0)] scheduleParameterInstructions)
    (hn : m.store.get 10 0 = some (V (10, 0))) (hδ : m.store.get 1 0 = some (V (1, 0)))
    (hp : m.store.get 2 0 = some (V (2, 0)))
    (hpar : 3 ≤ m.store.len 5) (hlim : 2 ≤ m.store.len 6) (hs : 65 ≤ m.store.len 10) :
    Writes .total I τ (Stmt.scalarBlock (scheduleParameterInstructions.map ScalarIns.lift))
      (scheduleEnv n) (Fp.cells scheduleWrites)
      (fun t => t.pos = m.pos ∧ ∀ z ∈ scheduleOutputs,
        t.store.cellFn z = some (V z)) m := by
  have hr : ∀ z ∈ scheduleWrites, z.2 < m.store.len z.1 := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · simp only [scheduleOutputs, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> dsimp <;> omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
      exact (List.mem_range.mp hi).trans_le hs
  have hvalid : ∀ z ∈ [(1, 0), (2, 0), (10, 0)], m.store.cellFn z =
      some (V z) := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hδ
    · exact hp
    · exact hn
  obtain ⟨ws, hw, hroom, hfinal⟩ := scheduleTraceChecks_sound trace hr hvalid
  refine (writes_scalarBlock_lift calls hw (fun w h => hr _ (hroom _ h))).mono ?_ ?_
  · intro b i h
    obtain ⟨w, hw, heq⟩ := List.mem_map.mp h
    change (b, i) ∈ scheduleWrites
    rw [← heq]
    exact hroom w hw
  · rintro t _ rfl
    exact ⟨updCells_pos _ _, hfinal⟩

/-- Running the arithmetic part of the schedule at its actual frame writes all five
outputs and preserves every cell outside the scoped workspace and parameter outputs. -/
theorem automaticSchedule_arithmetic_writes {Op Tst : Type} [Has ParameterOp Op]
    {I : Interp Op Tst ℝ} {τ : Tape ℝ} {round : ℝ → ℝ}
    (hc : ParameterContracts I round) (n : ℕ) (δ p : ℝ) {m : Mem ℝ}
    (hn : m.store.get 10 0 = some (n : ℝ)) (hδ : m.store.get 1 0 = some δ)
    (hp : m.store.get 2 0 = some p)
    (hpar : 3 ≤ m.store.len 5) (hlim : 2 ≤ m.store.len 6) (hs : 65 ≤ m.store.len 10) :
    Writes .total I τ (Stmt.scalarBlock (scheduleParameterInstructions.map ScalarIns.lift))
      (scheduleEnv n) (Fp.cells scheduleWrites)
      (fun t => t.pos = m.pos ∧ ∀ z ∈ scheduleOutputs,
        t.store.cellFn z = some (scheduleWord n δ p round z)) m :=
  scheduleTrace_arithmetic_writes hc.scalarCall n (scheduleChecks n δ p round) hn hδ hp hpar hlim hs

/-- The computed parameter words are the radius, working tolerance, stored threshold and
the two actual indices of the automatic mathematical schedule. -/
theorem scheduleWord_parameters (n : ℕ) (δ : ℚ) (p : ℝ) (round : ℝ → ℝ)
    (hn : 0 < n) (hp : 0 < p) (hp1 : p ≤ 1) :
    let W := scheduleWord n δ p round
    let s := relativeBisectionSchedule n δ p round
    W (5, 0) = 1 ∧ W (5, 1) = bisectionTolerance n δ ∧
      W (5, 2) = s.beta ∧ W (6, 0) = s.depth ∧ W (6, 1) = (⌈s.steps⌉₊ : ℝ) := by
  let W := scheduleWord n δ p round
  let ε := bisectionTolerance n δ
  let L := bisectionDepth ε
  have he : W (5, 1) = ε := by
    rw [show ε = _ from bisectionTolerance_eq_parameterWords n δ]
    change min (((1 / 32768 : ℚ) : ℝ)) _ = _
    push_cast
    rfl
  have hL : W (6, 0) = (L : ℝ) := by
    change (⌈Real.logb 2 (((1 : ℚ) : ℝ) / W (5, 1))⌉₊ : ℝ) + ((5 : ℚ) : ℝ) =
      ((bisectionDepth ε : ℕ) : ℝ)
    rw [he, bisectionDepth, Nat.cast_add]
    norm_num
  let B := signThresholdBound n L ε p
  have hB : W (10, 49) = B := by
    change (W (6, 0) - ((1 : ℚ) : ℝ)) * (W (6, 0) - ((1 : ℚ) : ℝ)) * W (5, 1) * √p /
      (((52 : ℚ) : ℝ) * (W (6, 0) * W (6, 0)) * (((2 : ℚ) : ℝ) * W (6, 0) - ((1 : ℚ) : ℝ)) *
        √(n * min (n : ℝ) (W (6, 0) + ((1 : ℚ) : ℝ)) * min (n : ℝ) (Real.exp ((1 : ℚ) : ℝ))) *
        (((2 : ℚ) : ℝ) * √((2 : ℚ) : ℝ) * √(n : ℝ) +
          √(Real.log (((96 : ℚ) : ℝ) * (n * min (n : ℝ) (W (6, 0) + ((1 : ℚ) : ℝ))) / p)))) = B
    rw [he, hL]
    push_cast
    simp only [B, signThresholdBound, pow_two, mul_assoc]
  have hb : W (5, 2) = (relativeBisectionSchedule n δ p round).beta := by
    change round (((3 / 4 : ℚ) : ℝ) * W (10, 49)) = round (3 * B / 4)
    rw [hB]; congr 1; push_cast; ring
  refine ⟨by change ((1 : ℚ) : ℝ) = 1; norm_num, he, hb, hL, ?_⟩
  change (⌈(((5 / 2 : ℚ) : ℝ)) + ((2 : ℚ) : ℝ) * Real.logb 2
    (((12 : ℚ) : ℝ) * n * W (6, 0) * (W (6, 0) + ((1 : ℚ) : ℝ)) / p) +
    Real.logb 2 (Real.logb 2 (((16 : ℚ) : ℝ) * n / W (5, 2)))⌉₊ : ℝ) =
      (⌈newtonSchulzSteps (p / (12 * n * L * (L + 1)))
        ((relativeBisectionSchedule n δ p round).beta / (16 * n))⌉₊ : ℝ)
  have hLpos : 0 < L := by unfold L bisectionDepth; omega
  rw [hL, hb, newtonSchulzSteps_eq_parameterWords hn hLpos hp hp1]
  push_cast
  rfl

/-- With the outer program's allocated buffers, the schedule runs its entire scratch scope
and returns the five computed parameter words without consuming a random draw. -/
theorem automaticSchedule_writes {Op Tst : Type} [Has IndexOp Op] [Has ParameterOp Op]
    {I : Interp Op Tst ℝ} {τ : Tape ℝ} {round : ℝ → ℝ} {M : Machine ℝ}
    (hc : ParameterContracts I round) (hi : IsDimensionCast M I)
    {n : ℕ} (hexact : M.lit (n : ℚ) = n) {δ p : ℝ} {m : Mem ℝ}
    (hm : m.store.length = 10) (hδ : m.store.get 1 0 = some δ) (hp : m.store.get 2 0 = some p)
    (hpar : 3 ≤ m.store.len 5) (hlim : 2 ≤ m.store.len 6) :
    Writes .total I τ automaticSchedule
      (Env.frame [n] [(1, 0), (2, 0), (5, 0), (6, 0), (6, 1)]) (Fp.cells scheduleOutputs)
      (fun t => t.pos = m.pos ∧ ∀ z ∈ scheduleOutputs,
        t.store.cellFn z = some (scheduleWord n δ p round z)) m := by
  rw [automaticSchedule_eq_scalarBlock]
  apply writes_allocs_preserving_post (lens := [.const 65]) (ns := [65]) rfl
  · intro s s' pos hbelow h
    refine ⟨h.1, fun z hz => ?_⟩
    have hzlt : z.1 < m.store.length := by
      rw [hm]
      simp only [scheduleOutputs, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> decide
    exact hbelow.get_of hzlt (h.2 z hz)
  · intro s hs hlen hbelow
    have h65 : s.len 10 = 65 := by simpa [hm] using hlen 0 (by decide)
    rw [hm]
    change Writes .total I τ (.seq _ _) (scheduleEnv n) _ _ _
    refine Writes.seq_le (writes_dimensionFn (z := (10, 0)) (m := ⟨s, m.pos⟩)
      (n := n) hi rfl rfl (by simp [h65])) ?_ ?_
    · rintro b i ⟨rfl, -, -⟩
      exact Or.inr (Nat.le_refl 10)
    · intro t hfr hpost
      have hn : t.store.get 10 0 = some (n : ℝ) := by simpa [hexact] using hpost.2
      have hd₁ : t.store.get 1 0 = some δ := (hfr.2 1 0 (by simp [Store.inBlock])).trans
        (hbelow.get_of (by omega) hδ)
      have hp₁ : t.store.get 2 0 = some p := (hfr.2 2 0 (by simp [Store.inBlock])).trans
        (hbelow.get_of (by omega) hp)
      have room (b : ℕ) (hb : b < 10) : t.store.len b = m.store.len b :=
        (hfr.len_eq b).trans (hbelow b (by omega)).1
      refine (automaticSchedule_arithmetic_writes hc n δ p hn hd₁ hp₁
        (by rw [room 5 (by decide)]; exact hpar)
        (by rw [room 6 (by decide)]; exact hlim)
        (by rw [hfr.len_eq, h65])).mono ?_ ?_
      · intro b i hz
        rcases List.mem_append.mp hz with hout | hscratch
        · exact Or.inl hout
        · obtain ⟨j, _, h⟩ := List.mem_map.mp hscratch
          have hb : b = 10 := (congrArg Prod.fst h).symm
          exact Or.inr (by rw [hb]; exact Nat.le_refl 10)
      · intro u _ hu
        exact ⟨hu.1.trans hpost.1, hu.2⟩

end NLAlib.SpectralBisection
