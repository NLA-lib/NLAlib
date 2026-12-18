/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Examples.Hutch
public import NLAlib.Ops.FiniteCertificate
public import NLAlib.Ops.Manifest
public import NLAlib.Ops.Profiles.BlasBatches
public import NLAlib.Ops.Profiles.Random
public import NLAlib.Ops.Profiles.SingletonOracle

/-!
# Streaming Girard–Hutchinson in the batched model

Each probe uses scalar reads, one width-one forward batch, a dot product and
one addition. Both the probe length and the number of probes are runtime sizes.

## Main results

* `NLAlib.Ops.Examples.HutchBatches.run_checked` certifies the updated accumulator.
* `NLAlib.Ops.Examples.HutchBatches.routine_oracleCost` counts the streaming passes.
-/

@[expose] public section

namespace NLAlib.Ops.Examples.HutchBatches

open BlasBatches

/-- Keep the local operations of the trace loop and expand its matrix call.
Operations outside the loop's signature are rejected. -/
def table : Table ROp Sampled CmpTst
  | .draw => .inr (Has.inj (SampleOp.draw Stream.gauss))
  | .operator .matvec => .inl BatchedOperatorOp.matvec.impl
  | .dot => .inr (Has.inj Blas1Op.dot)
  | .add => .inr (Has.inj ScalarOp.add)
  | _ => .inl ⟨0, 0, 0, .abort⟩

/-- Expand the vector draw into a loop before routing the calls. -/
def routine : Routine Sampled CmpTst :=
  let R : Routine ROp CmpTst := routine% [N, n] (est : 1) → (est) draws N * n := hutch
  (R.link Rand.gaussTable).link table

variable {I : Interp Sampled CmpTst ℝ}

private theorem add (hs : IsScalar RCLikeBlas.machine I) :
    I.Satisfies .total (Has.inj ScalarOp.add) ((addExRel id).spec AnyOperands) := by
  refine (hs .add).satisfies_rel (fun _ _ _ _ => trivial) rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  intro d w xs m ins outs _ _ _ hr _
  obtain ⟨x, y, xs, ys, rfl, hx, hy, rfl⟩ := Mem.readBlocks_two hr
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (Store.length_of_readBlock hx)
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (Store.length_of_readBlock hy)
  exact ⟨[[a + b]], rfl, rfl, rfl⟩

/-- Every probe is the actual window of the Gaussian stream. -/
theorem routine_meets {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} [ho : IsBatchedOracle I A]
    (hs : IsScalar RCLikeBlas.machine I) (hb : RCLikeBlas.IsExact I) (ht : IsSample I) :
    routine.Meets I (Routine.Spec.ofRel (hutchRel id A) fun d => d.getD 1 0 = n) := by
  have hdraw : (I.link table).IsFn .total .draw (.draw Stream.gauss) AnyOperands :=
    Interp.link_satisfies_kept rfl (ht Stream.gauss)
  have hdot : I.Satisfies .total (Has.inj Blas1Op.dot)
      ((dotExactRel id).spec (OutApart (· = n))) :=
    hb.toExactBlas1.dot.mono
      (fun _ _ _ _ _ h => ⟨h.1, ⟨trivial, h.2.1.2⟩, h.2.2⟩) (fun _ _ _ _ _ _ _ h => h)
  have h := hutchRoutine_meets_of_calls (dec := id) (A := A)
    (J := (I.link table).link Rand.gaussTable)
    (Interp.link_satisfies rfl (Rand.gaussLoopRoutine_satisfies hdraw _))
    (Interp.link_satisfies_kept rfl (Interp.link_satisfies rfl
      (SingletonOracle.satisfies (ho.exact_call .forward))))
    (Interp.link_satisfies_kept rfl (Interp.link_satisfies_kept rfl hdot))
    (Interp.link_satisfies_kept rfl (Interp.link_satisfies_kept rfl (add hs)))
  intro d args τ m xs hd ha hl hsep hr hp hz
  obtain ⟨N, k, rfl⟩ := List.length_eq_two.mp hd
  obtain rfl : k = n := hp.1
  exact h.of_link.of_link _ _ _ _ _ rfl ha hl hsep hr hp hz

/-- One pass per probe, even though the probes themselves are independent of responses. -/
theorem routine_oracleCost (N n x y : ℕ) :
    Count.oracleCost (stmtCost routine.body [N, n, x, y]) = (N, N, 0) := by
  have hd := Count.oracleCost_local (Op := Sampled) (Tst := CmpTst)
    (Has.inj (SampleOp.draw Stream.gauss)) [] rfl
  have hb := Count.oracleCost_local (Op := Sampled) (Tst := CmpTst)
    (Has.inj Blas1Op.dot) [n] rfl
  have hs := Count.oracleCost_local (Op := Sampled) (Tst := CmpTst)
    (Has.inj ScalarOp.add) [] rfl
  simp [routine, Routine.link, hutch, Stmt.link, Rand.gaussTable, Rand.gaussLoopRoutine,
    Rand.gaussLoopTree, table, BatchedOperatorOp.matvec, SingletonOracle.column, Routine.impl,
    routineNF, stmtCost, useCost, Impl.Fits, BatchedOperatorOp.cost, hd, hb, hs]

/-- An unstored square matrix and one supplied accumulator. -/
abbrev inputs : routine.Domain ℝ 2 1 where
  valid _ := True
  In d := Matrix (Fin (d 1)) (Fin (d 1)) ℝ × ℝ
  accepts _ _ := True
  slot _ := ![.stored Codec.scalar Prod.snd]
  Unstored d := Matrix (Fin (d 1)) (Fin (d 1)) ℝ
  unstored _ := Prod.fst
  faithful _ _ _ hu h := Prod.ext hu (Codec.scalar.encode_injective (Option.some.inj (h 0)))
  admitted := ⟨0, trivial⟩
  inhabited _ _ := ⟨(0, 0), trivial⟩
  fits := by domain_fits

variable (p : Prices) (draw : ℕ)

/-- Weighted execution and the sum of quadratic forms on the actual probes. -/
noncomputable def algorithm :
    Algorithm ((model p inputs.toInputs (fun _ A => A)).withSamples draw)
      (inputs.manifest ((model p inputs.toInputs (fun _ A => A)).withSamples draw)
        (fun d x => Routine.Spec.ofRel (hutchRel id x.1) fun v => v.getD 1 0 = d 1)) := by
  refine inputs.algorithmOfMeets _ _ ?_ ?_
  · intro d _ x I h
    obtain ⟨ho, hs, hb, _, ht⟩ := sampled_laws h
    have : IsBatchedOracle I x.val.1.1 := ho
    exact routine_meets hs hb ht
  · intro d _ x _ τ
    exact ⟨rfl, trivial⟩

/-- Sampling and local arithmetic are independent of the hidden input. -/
noncomputable def access :
    inputs.Oracles ((model p inputs.toInputs (fun _ A => A)).withSamples draw) :=
  (oracles p inputs.toInputs (fun _ A => A)).withSamples draw

/-- Total execution including the zero-probe case. -/
theorem run_checked : inputs.ExecutionGuarantees (algorithm p draw) :=
  inputs.executionGuarantees _

end NLAlib.Ops.Examples.HutchBatches
