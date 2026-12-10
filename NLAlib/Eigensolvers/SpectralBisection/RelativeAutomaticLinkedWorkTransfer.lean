/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticLinkedWork
public import NLAlib.Ops.Reference.Equivalence

/-!
# Transferring full work through the scalar kernel expansion

The scalar and supplied-kernel executions have the same stored words. Each framed scalar
kernel call fits the price of its corresponding dense instruction.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.LinkedWork.work_transfer` compares the
  two execution costs with arbitrary caller history.
-/
@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops SpectralSubdivision Reference
namespace LinkedWork

private abbrev S := ScalarOperation
local notation "Q" => ScalarIndex.Queries
private abbrev HS := State DenseOp Q ℝ
private abbrev LS := State S Q ℝ
/-- Per-matrix charge including the frame that enters the scalar kernel. -/
abbrev hiWork (_ : MatrixOp) (d : List ℕ) := scalarKernelPrice (d.foldr max 0)
/-- Dense work charging all three matrix bodies at their verified, dimension-sensitive price. -/
def model := Dense.resources hiWork (fun _ _ => 0)

private structure Covers (a : HS) (l : LS) : Prop where
  mem : l.mem = a.mem
  cur : l.cur ≤ l.peak
  work : resources.work l.cost ≤ model.work a.cost

private theorem core_lo (k : Bookkeeping) (ds : List ℕ) :
    resources.work (core k ds) = 1 := by
  simp [core, ResourceModel.work, Count.one, Count.lift_single, resources, ScalarIndex.resources]
private theorem core_hi (k : Bookkeeping) (ds : List ℕ) :
    model.work (core k ds) = 1 := by
  simp [core, ResourceModel.work, Count.one, Count.lift_single, model, Dense.resources]
private theorem test_lo (q : Q) (ds : List ℕ) : resources.work (Count.test q ds) = 1 := by
  simp [ResourceModel.work, Count.test, Count.lift_single, resources, ScalarIndex.resources]
private theorem test_hi (q : Q) (ds : List ℕ) : model.work (Count.test q ds) = 1 := by
  simp [ResourceModel.work, Count.test, Count.lift_single, model, Dense.resources]
private theorem index_cost (i : IExp) : resources.work (index i) = model.work (index i) := by
  induction i <;> simp only [index, map_add, core_lo, core_hi, *]
private theorem dim_cost (ds : List IExp) :
    resources.work (dimensions ds) = model.work (dimensions ds) := by
  induction ds with
  | nil => simp [dimensions]
  | cons d ds ih =>
    simpa [dimensions, index_cost] using ih
private theorem ops_cost (ds : List Operand) :
    resources.work (operands ds) = model.work (operands ds) := by
  induction ds with
  | nil => simp [operands]
  | cons d ds ih =>
    simpa [operands, index_cost, core_lo, core_hi] using ih

private theorem Covers.charge {a l} (h : Covers a l) {x y} (eq : resources.work x = model.work y) :
    Covers (Reference.charge y a) (Reference.charge x l) :=
  ⟨h.mem, h.cur, by simpa only [Reference.charge, map_add, eq] using
    Nat.add_le_add_right h.work (model.work y)⟩

local macro "pay" : tactic =>
  `(tactic| apply Covers.charge <;> first | assumption |
    simp only [map_add, core_lo, core_hi, test_lo, test_hi, index_cost, ops_cost, dim_cost])

private theorem linkedCall {I : Interp S Q ℝ} {τ : Tape ℝ} {o : DenseOp}
    {ds : List IExp} {ins outs : List Operand} {ρ : Env} {d : List ℕ}
    {xs ys : List (ℕ × ℕ)} {a : HS} {m : Mem ℝ}
    (hd : IExp.evalList ρ.idx ds = some d) (hx : Operand.evalList ρ ins = some xs)
    (hy : Operand.evalList ρ outs = some ys) (hl : a.mem.Live (xs ++ ys))
    (hr : (I.link scalarTable).call o d xs ys τ a.mem = some m)
    (hs : m.store.shape = a.mem.store.shape) (l : LS) (rel : Covers a l) :
    ∃ t, Derives I resources τ ((Stmt.call o ds ins outs).link scalarTable) ρ l t ∧
      Covers (called model o d m
        (Reference.charge (dimensions ds + operands (ins ++ outs)) a)) t := by
  let low := Reference.charge (dimensions ds + operands (ins ++ outs)) l
  have base : Covers (Reference.charge (dimensions ds + operands (ins ++ outs)) a) low := by pay
  cases o with
  | scalar o | index o | sample o =>
    refine ⟨_, Derives.call hd hx hy (rel.mem ▸ hl) (rel.mem ▸ hr) (rel.mem ▸ hs), rfl, ?_, ?_⟩
    · exact rel.cur.trans (le_max_left ..)
    · simpa [called, map_add, ResourceModel.work, Count.one, Count.lift_single,
        Dense.resources, model, resources] using Nat.add_le_add_right base.work 1
  | matrix o =>
    obtain ⟨impl, entry⟩ : ∃ impl, scalarTable (.matrix o) = .inl impl := by
      cases o <;> exact ⟨_, rfl⟩
    simp only [Interp.link, entry] at hr
    split at hr <;> rename_i fit
    · have fits : impl.Fits ds.length ins.length outs.length := by
        rwa [← IExp.length_of_evalList hd, ← Operand.length_of_evalList hx,
          ← Operand.length_of_evalList hy]
      let st := Reference.charge (dimensions ds + operands (ins ++ outs) + core .frame) l
      have live : st.cur ≤ st.peak := rel.cur
      have sem : eval I.instrument τ impl.body.instrument (Env.frame d (xs ++ ys)) st.mem =
          some m := (run_instrument ..).trans (rel.mem ▸ hr)
      obtain ⟨res, ran, mem⟩ := exec_eq_some_of_run sem (instrumentWorkspace resources.workspace)
        st rfl
      have price := scalarKernel_work_le entry fit.1
        (show (xs ++ ys).length = impl.nin + impl.nout by simp [fit.2.1, fit.2.2]) ran
      have body := (derives_iff_instrumented I resources τ _ _ _ _ live).mpr ran
      simp only [Stmt.link, entry, if_pos fits]
      refine ⟨res, Derives.frame hd (by simp [Operand.evalList_append, hx, hy]) (rel.mem ▸ hl)
        body, mem, consistent_of_evalCounted ran live, ?_⟩
      change resources.work res.cost ≤ model.work (_ + Count.one (.inl (.matrix o)) d)
      rw [map_add]
      have primitive : model.work (Count.one (.inl (.matrix o)) d) = scalarKernelPrice
          (d.foldr max 0) := by simp [model, ResourceModel.work, Count.one, Count.lift_single,
            Dense.resources, hiWork]
      rw [primitive]
      have charge : resources.work st.cost = resources.work low.cost + 1 := by
        simp [st, low, Reference.charge, map_add, core_lo, Nat.add_assoc]
      rw [charge] at price
      have bound := base.work
      omega
    · cases hr

private abbrev Sim (a b : HS) (r : LS → LS → Prop) :=
  ∀ l, Covers a l → ∃ t, r l t ∧ Covers b t

private theorem simulate {I : Interp S Q ℝ} {τ : Tape ℝ} {s : Stmt DenseOp Q} {ρ : Env}
    {a b : HS} (h : Derives (I.link scalarTable) model τ s ρ a b) :
    Sim a b (Derives I resources τ (s.link scalarTable) ρ) := by
  induction h using Derives.rec
    (motive_2 := fun s ρ n a b _ => Sim a b (Repeats I resources τ (s.link scalarTable) ρ n))
    (motive_3 := fun q ds xs s ρ n i a j b _ =>
      Sim a b (fun l t => While I resources τ q ds xs (s.link scalarTable) ρ n i l j t)) with
  | skip => exact fun l rel => ⟨_, .skip .., by pay⟩
  | seq _ _ first second =>
    intro l rel
    obtain ⟨t, h₁, mid⟩ := first (Reference.charge (core .sequence) l) (by pay)
    obtain ⟨v, h₂, last⟩ := second t mid
    exact ⟨_, .seq h₁ h₂, last⟩
  | call hd hx hy hl hr hs => exact linkedCall hd hx hy hl hr hs
  | @ite q ds ins s t ρ d xs v a b hd hx hq _ ih =>
    intro l rel
    obtain ⟨t, body, last⟩ := ih
      (Reference.charge (dimensions ds + operands ins + core .branch + Count.test q d) l) (by pay)
    refine ⟨t, .ite hd hx (rel.mem ▸ hq) ?_, last⟩
    split at body <;> rename_i hv <;> simpa [hv] using body
  | @loop n body ρ k a b hn _ ih =>
    intro l rel
    obtain ⟨t, body, last⟩ := ih (Reference.charge (index n + core .loop) l) (by pay)
    exact ⟨_, .loop hn body, last⟩
  | @whileFuel fuel q ds ins body next ρ n j a b c hn _ _ ih ihk =>
    intro l rel
    obtain ⟨mid, hw, cover⟩ := ih (Reference.charge (index fuel + core .loop) l) (by pay)
    obtain ⟨t, hk, last⟩ := ihk
      (Reference.charge (dimensions ds + operands ins + core .exit) mid) (by pay)
    exact ⟨_, .whileFuel hn hw hk, last⟩
  | @bindIdx q ins bound body ρ xs v n a b hx hn hq hv _ ih =>
    intro l rel
    obtain ⟨t, hb, last⟩ := ih
      (Reference.charge (operands ins + index bound + core .bindIdx + Count.test q []) l) (by pay)
    exact ⟨_, .bindIdx hx hn (rel.mem ▸ hq) hv hb, last⟩
  | @allocAs fmt len s ρ n a b hn _ ih =>
    intro l rel
    let enter := allocated fmt n (Reference.charge (index len) l)
    have before : Covers (allocated fmt n (Reference.charge (index len) a)) enter :=
      ⟨by simp [enter, allocated, Reference.charge, rel.mem], le_max_right .., by
        simpa [enter, allocated, Reference.charge, map_add, core_lo, core_hi, index_cost]
          using Nat.add_le_add_right (Nat.add_le_add_right rel.work (model.work (index len))) 1⟩
    obtain ⟨t, body, mid⟩ := ih enter before
    refine ⟨released fmt n l.cur t, .allocAs hn ?_, ?_⟩
    · simpa only [rel.mem] using body
    · exact ⟨by simp [released, mid.mem], by
               exact le_trans (b := t.cur) (by
                 have hp := (derives_iff_instrumented I resources τ _ _ _ _ before.cur).mp body
                 have hg := (exec_within hp).1
                 rw [hg]
                 exact Nat.le_add_right ..) mid.cur,
             by simpa [released, map_add, core_lo, core_hi] using Nat.add_le_add_right mid.work 1⟩
  | @frame ds args body ρ d xs a b hd hx hl _ ih =>
    intro l rel
    obtain ⟨t, hb, last⟩ := ih
      (Reference.charge (dimensions ds + operands args + core .frame) l) (by pay)
    exact ⟨_, .frame hd hx (rel.mem ▸ hl) hb, last⟩
  | note _ ih =>
    intro l rel
    obtain ⟨t, body, last⟩ := ih l rel
    exact ⟨_, .note body, last⟩
  | zero => exact fun l rel => ⟨_, .zero .., rel⟩
  | succ _ _ ih ihb =>
    intro l rel
    obtain ⟨mid, hp, cover⟩ := ih l rel
    obtain ⟨t, hb, last⟩ := ihb (Reference.charge (core .round) mid) (by pay)
    exact ⟨_, .succ hp hb, last⟩
  | cap => exact fun l rel => ⟨_, .cap .., rel⟩
  | stop hd hx hq => exact fun l rel => ⟨_, .stop hd hx (rel.mem ▸ hq), by pay⟩
  | @step q ds ins body ρ n i j d xs a b c hd hx hq _ _ ih iht =>
    intro l rel
    obtain ⟨mid, hb, cover⟩ := ih
      (Reference.charge (Count.test q d + dimensions ds + operands ins + core .round) l) (by pay)
    obtain ⟨t, ht, last⟩ := iht mid cover
    exact ⟨_, .step hd hx (rel.mem ▸ hq) hb ht, last⟩

/-- The scalar execution of any linked statement is dominated by the same execution
priced at its actual kernel shapes. The input history and caller scratch are arbitrary. -/
theorem work_transfer {I : Interp ScalarOperation ScalarIndex.Queries ℝ} {τ : Tape ℝ}
    {s : Stmt DenseOp ScalarIndex.Queries} {ρ : Env}
    {l t : State ScalarOperation ScalarIndex.Queries ℝ} (consistent : l.cur ≤ l.peak)
    (run : instrumented I resources τ (s.link scalarTable) ρ l = some t) :
    ∃ b, instrumented (I.link scalarTable) model τ s ρ (St.init l.mem) = some b ∧
      resources.work t.cost ≤ resources.work l.cost + model.work b.cost := by
  have evalLo := run_of_exec run
  rw [run_instrument, Ops.run_link] at evalLo
  have sem : eval (I.link scalarTable).instrument τ s.instrument ρ l.mem = some t.mem :=
    (run_instrument ..).trans evalLo
  obtain ⟨b, hr, _⟩ := exec_eq_some_of_run sem (instrumentWorkspace model.workspace)
    (St.init l.mem) rfl
  have hd := (derives_iff_instrumented (I.link scalarTable) model τ s ρ (St.init l.mem) b
    (by simp [St.init])).mpr hr
  let fresh : LS := {l with cost := 0}
  have hstart : Covers (St.init l.mem) fresh := ⟨rfl, consistent, by simp [fresh, St.init]⟩
  obtain ⟨z, hder, hz⟩ := simulate hd fresh hstart
  have hist := map_addHistory_exec I.instrument (instrumentWorkspace resources.workspace)
    τ (s.link scalarTable).instrument ρ fresh l.cost 0
  have start : St.addHistory l.cost 0 fresh = l := by simp [St.addHistory, fresh]
  have lrun := (derives_iff_instrumented I resources τ _ ρ fresh z consistent).mp hder
  unfold instrumented at run lrun
  rw [lrun, Option.map_some, start, run, Option.some.injEq] at hist
  refine ⟨b, hr, ?_⟩
  rw [← hist]
  simpa only [St.addHistory, map_add] using Nat.add_le_add_left hz.work (resources.work l.cost)

end LinkedWork
end NLAlib.SpectralBisection.RelativeAutomatic
