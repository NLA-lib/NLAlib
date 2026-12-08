/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
import Batteries.Data.Float.Rat
import NLAlib.Eigensolvers.SpectralSubdivision.OutputCheck
import NLAlib.Eigensolvers.SpectralBisection.IntegerMetadata
import NLAlib.Eigensolvers.SpectralSubdivision.Typed
import NLAlib.Eigensolvers.SpectralSubdivision.Scalar
import NLAlib.Eigensolvers.SpectralSubdivision.Schedule
import NLAlib.Ops.Tools.Machines

/-!
# Executing spectral subdivision on stored complex matrices

The diagnostic dense backend supplies complex multiplication, full QR and checked triangular solve.
Every grid decision, similarity update and exceptional return executes the library's Ops tree.
-/

set_option linter.hashCommand false

namespace NLAlibTools.SpectralSubdivisionOpsSmoke

open NLAlib.Ops NLAlib.Ops.Tools NLAlib.SpectralSubdivision

private abbrev Word := Float × Float
private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) Word

private def plus (a b : Word) : Word := (a.1 + b.1, a.2 + b.2)
private def minus (a b : Word) : Word := (a.1 - b.1, a.2 - b.2)
private def times (a b : Word) : Word := (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)
private def conj (a : Word) : Word := (a.1, -a.2)
private def normSq (a : Word) : Float := a.1*a.1 + a.2*a.2

private def multiply {l m n : ℕ} (A : Mat l m) (B : Mat m n) : Mat l n := fun i j =>
  (List.ofFn fun k => times (A i k) (B k j)).foldl plus (0, 0)

private def adjoint {m n : ℕ} (A : Mat m n) : Mat n m := fun i j => conj (A j i)

private def project (basis : List (List Word)) (v : List Word) : List Word :=
  basis.foldl (fun rest q =>
    let c := (List.zipWith (fun x y => times (conj x) y) q rest).foldl plus (0, 0)
    List.zipWith (fun x y => minus x (times y c)) rest q) v

-- Complete a thin QR with coordinate vectors, including at a zero pivot.
private def qr {m n : ℕ} (A : Mat m n) : Mat m m × Mat m n := Id.run do
  let mut columns : List (List Word) := []
  let coords : List (List Word) := List.ofFn fun (k : Fin m) =>
    List.ofFn fun (i : Fin m) => if i == k then (1, 0) else (0, 0)
  for j in [:m] do
    let source := if h : j < n then [List.ofFn fun i => A i ⟨j,h⟩] else []
    for v in source ++ coords do
      let w := project columns v
      let s := (w.map normSq).sum.sqrt
      if s > 1e-12 then
        columns := columns ++ [w.map fun z => (z.1 / s, z.2 / s)]
        break
  let Q : Mat m m := fun i j => (columns.getD j []).getD i (0, 0)
  return (Q, multiply (adjoint Q) A)

-- Word-level dense backend for the same checked right triangular system as the scalar tree.
private def rightSolve : RightUpperSolve Float Word := fun {r n} R B => Id.run do
  let mut rows : Array (Array Word) := #[]
  for i in List.finRange r do
    let mut x : Array Word := #[]
    for j in List.finRange n do
      let pivot := R j j
      if pivot == (0, 0) then return some (B, 1)
      let mut z := B i j
      for k in List.finRange j.val do
        z := minus z (times x[k.val]! (R ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩ j))
      let w := times z (conj pivot)
      x := x.push (w.1 / normSq pivot, w.2 / normSq pivot)
    rows := rows.push x
  return some (fun i j => (rows[i.val]!)[j.val]!, 0)

private def interp : Interp DenseOp Qry Float :=
  withQueries (denseFunctions floatMachine (EntryCodec.pair Float) multiply qr
    (solve := rightSolve))

-- Copy reads the supplied index, while a dimension literal writes the supplied dimension.
#guard Id.run do
  let m : Mem Float := ⟨[vals [37], blank 1], 3⟩
  let τ : Tape Float := fun _ _ => 0
  let some m' := interp.call (.index .copy) [] [(0, 0)] [(1, 0)] τ m | return false
  let some m'' := interp.call (.index .lit) [5] [] [(0, 0)] τ m' | return false
  return m''.store == [vals [5], vals [37]] && m''.pos == 3 &&
    (interp.call (.index .copy) [5] [] [(0, 0)] τ m).isNone

private def runStored (n depth steps : ℕ) (a : List Float) (tape : Tape Float)
    (scales : List Float) : Option (Mem Float × Mem Float) := do
  let initial : Mem Float := ⟨[vals a, vals scales, blank (2*n*n), blank (2*n*n), blank 1], 0⟩
  let env := Program.environment (b := 5) ![n, depth, steps]
  let final ← eval interp tape schurProgram.body env initial
  guard (final.store.length == 5 && (← final.store.readBlock 0 0 a.length) == a)
  return (initial, final)

private def run (n depth steps : ℕ) (a : List Float) (tape : Tape Float)
    (scales : List Float := [0, 0]) : Option (List Float × List Float × Float × ℕ) := do
  let (_, final) ← runStored n depth steps a tape scales
  return (← final.store.readBlock 2 0 (2*n*n), ← final.store.readBlock 3 0 (2*n*n),
    ← final.store.get 4 0, final.pos)

private def fixedTape : Tape Float := fun i s =>
  if s == Stream.unif then 0.25 else Float.ofNat ((i*i + 3*i + 5) % 13) / 7 - 0.5

private def accurate (n : ℕ) (a : List Float) (depth draws : ℕ)
    (scales : List Float := [0, 0]) (steps : ℕ := 8) (tolerance : ℚ := 1 / 10000000) :
    Bool := Id.run do
  let some (initial, final) := runStored n depth steps a fixedTape scales | return false
  return final.pos == draws && checkOutput Float.toRat? n tolerance initial final

-- The identity input with a completed flag and exact factors passes at zero tolerance.
-- Exercise the independent lower triangle, reconstruction, Gram and status checks.
private def checkStored (a q t : List Float) (flag : Float) (δ : ℚ := 0) : Bool :=
  let input : Mem Float := ⟨[vals a], 0⟩
  let output : Mem Float := ⟨[blank 0, blank 0, vals q, vals t, vals [flag]], 0⟩
  checkOutput Float.toRat? 2 δ input output

private def eye : List Float := [1,0,0,0,0,0,1,0]
private def lower : List Float := [1,0,1,0,0,0,1,0]
#guard checkStored eye eye eye 0
#guard !checkStored lower eye lower 0
#guard !checkStored eye eye (List.replicate 8 0) 0
#guard !checkStored (List.replicate 8 0) (List.replicate 8 0) eye 0
#guard !checkStored eye eye eye 1
#guard !checkStored eye eye eye 0 (-1)
#guard !checkStored eye [] eye 0
#guard !checkStored eye eye (List.replicate 8 (0/0)) 0

-- Exact rational preparation rounds 3/20 down to 1/8. Caps and scales are
-- independently calculated from the source schedule for this request.
#guard schedule? 2 (3/20) (1/4) == some ⟨96, 69, 1/2048, 1/35184372088832⟩
#guard (schedule? 0 (1/8) (1/4)).isNone && (schedule? 2 (1/2) (1/4)).isNone &&
  (schedule? 2 (1/8) 0).isNone

-- Published order-1000 example, using the actual selector and the native work bound.
#guard match schedule? 1000 (1/32768) (1/100) with
  | some s => s.depth == 276 && s.steps == 174 &&
      classicalWorkBound 1000 s.depth s.steps == 14507912833812723
  | none => false

-- Exercise the full request-to-output path, with nonzero perturbation amplitude.
#guard match schedule? 2 (3/20) (1/4) with
  | some c => accurate 2 [-0.5,0,0.25,0.125,0,0,0.5,0] c.depth 14
      [ratToFloat c.amplitude, ratToFloat c.spacing] c.steps (1 / 1000)
  | none => false

-- The scalar path preserves both components and draws nothing.
#guard run 1 0 0 [2,-3] fixedTape == some ([1,0], [2,-3], 0, 0)
#guard run 0 0 0 [] fixedTape == some ([], [], 0, 0)

-- The checked entry point builds the five canonical slots from the typed input. This
-- complex, nonnormal matrix takes an interior split. A zero depth exhausts the budget.
private def checkedExample (depth : ℕ) : Bool :=
  let d := ![2, depth, 8]
  let a := (EntryCodec.pair Float).matrix 2 2 [-0.5, 0, 0.25, 0.125, 0, 0, 0.5, 0]
  let x := (inputs (K := Float)).input d (a, ![0, 0]) trivial
  (checkedRun Float.toRat? (1 / 10000000) interp (Dense.resources (fun _ _ => 1)
    (fun _ _ => 0)) fixedTape d x).isSome

#guard checkedExample 1
#guard !checkedExample 0

-- A nonnormal lower triangular input forces a nontrivial similarity. The second input
-- needs the horizontal cut after an empty vertical half.
#guard accurate 2 [-0.5,0, 0.25,0.125, 0,0, 0.5,0] 1 14
#guard accurate 2 [0.25,-0.5, 0.25,0.125, 0,0, 0.25,0.5] 2 14

-- One negative and two positive real parts. On the next level only the positive block
-- splits, while its couplings to the first Schur vector must be updated. Both sampled
-- grid offsets and the initial perturbation are nonzero.
#guard accurate 3 [-0.5,0.1, 0.1,0.1, 0.05,-0.1,
                    0,0, 0.25,-0.5, 0.1,0.05,
                    0,0, 0,0, 0.25,0.5] 2 30 [1e-11, 0.125]

private def equalBlocks : List Float :=
  [-0.5,-0.5, 0,0, 0,0, 0,0,
   0,0, -0.5,0.5, 0,0, 0,0,
   0,0, 0,0, 0.5,-0.5, 0,0,
   0,0, 0,0, 0,0, 0.5,0.5]

-- Two equal-sized interior blocks must each receive one horizontal cut on the next
-- level. Consuming exactly 58 words also detects revisiting a newly created child.
#guard accurate 4 equalBlocks 2 58

-- A zero pivot and an exhausted depth each return the specified pair and failure flag.
private def fallback : Option (List Float × List Float × Float × ℕ) :=
  some ([1,0,0,0,0,0,1,0], List.replicate 8 0, (1 : Float), 10)
#guard run 2 1 4 (List.replicate 8 0) fixedTape == fallback
#guard run 2 0 4 [1,0,0,0,0,0,1,0] fixedTape == fallback

-- With no Newton steps, the projector trace is 1.5 and fails the rank gate.
#guard run 2 1 0 [-0.5,0,0,0,0,0,-0.5,0] fixedTape == fallback

-- The same Schur program executes with binary64 scalar cells and a finite unsigned arena.
private def Value (f : StorageFormat) : Type := if f = .fp64 then Float else Fin 256
private abbrev W := TypedMemory.Word Value
private def boundedProfile : ScalarInteger.Profile Value 8 where
  scalar := .fp64
  scalars := (⟨floatMachine.fn, cmpTest, Float.isFinite, fun _ => 3⟩ : ScalarInteger.Scalars Float)
  unsigned := Equiv.refl _
private def matrices : DenseInteger.Kernels Float where
  operation m :=
    denseFunctions floatMachine (EntryCodec.pair Float) multiply qr (.matrix m) rightSolve
  work _ d := 1 + (d.foldl (· * ·) 1)
  workspace _ _ := 0
  floor := ⟨fun x => if 0 ≤ x ∧ x < 65536 then some x.floor.toUInt64.toNat else none, 5⟩

private def finiteLimits : KernelLimits := ⟨256, 100000, 200000⟩
private def typedTape : Tape W := fun j k => ⟨.fp64, fixedTape j k⟩
private def numbers (xs : List Float) : Buf W := TypedMemory.buffer .fp64 (vals xs)
private def asNumbers (b : Buf W) : Option (List Float) :=
  b.mapM (fun x => x.bind (TypedMemory.read .fp64))
private def asUnsigned (b : Buf W) : Option (List (Fin 256)) :=
  b.mapM (fun x => x.bind (TypedMemory.read (IntegerMemory.indexFormat 8)))

-- The Explorer example uses the same packed input, scales, caps, and tape in both models.
-- The log includes control and addressing, as well as the primitive calls themselves.
private def traceInput : Mem W :=
  ⟨[numbers [-0.5, 0, 0.25, 0.125, 0, 0, 0.5, 0], numbers [0, 0],
    blank 8, blank 8, blank 1], 0⟩

private def acceptsTraceOutput (out : Mem W) : Bool :=
  checkOutput (fun x => TypedMemory.read .fp64 x >>= Float.toRat?) 2 (1 / 10000000)
    traceInput out

#guard match runTyped boundedProfile matrices finiteLimits typedTape 2 1 8 traceInput with
  | .ok out => acceptsTraceOutput out.mem && out.mem.pos == 14 && out.log.length == 7343 &&
      out.log.countP (fun e => e.1 == .inl (.inl (.matrix .trsm))) == 8 &&
      out.log.countP (fun e => e.1 == .inl (.inl (.matrix .qr))) == 9 &&
      out.log.countP (fun e => e.1 == .inl (.inl (.matrix .mul))) == 12
  | .error _ => false

#guard match runScalarTyped boundedProfile finiteLimits typedTape ![2, 1, 8] traceInput with
  | .ok out => acceptsTraceOutput out.mem && out.mem.pos == 14 && out.log.length == 72392 &&
      out.log.countP (fun e => e.1 == .inl (.inl (.inl (.inl .mul)))) == 1679
  | .error _ => false

#guard match runScalarTyped boundedProfile finiteLimits typedTape ![2, 0, 8] traceInput with
  | .ok out => !acceptsTraceOutput out.mem && asNumbers (out.mem.store[4]?.getD []) == some [1]
  | .error _ => false

-- Check reconstruction and all columns of the square basis, including its orthogonal
-- complement for a tall rank-deficient input. Zero columns exercise zero-pair rotations.
private def rectangularQR (m n : ℕ) (a : List Float) : Bool := Id.run do
  let initial : Mem Float := ⟨[vals a, blank (2*m*m), blank (2*m*n)], 0⟩
  let some out := eval interp fixedTape fullGivensQR (Program.environment (b := 3) ![m, n])
      initial | return false
  let codec := EntryCodec.pair Float
  let some u := out.store.readBlock 1 0 (2*m*m) | return false
  let some r := out.store.readBlock 2 0 (2*m*n) | return false
  let U := codec.matrix m m u
  let R := codec.matrix m n r
  let A := codec.matrix m n a
  let qrProduct := multiply U R
  let gram := multiply (adjoint U) U
  return (List.finRange m).all fun i =>
    (List.finRange n).all (fun j => normSq (minus (qrProduct i j) (A i j)) < 1e-20 &&
      (i.val ≤ j.val || R i j == (0, 0))) &&
    (List.finRange m).all (fun j =>
      normSq (minus (gram i j) (if i == j then (1, 0) else (0, 0))) < 1e-20)

#guard rectangularQR 3 2 [1, 2, 0, 0, 3, -1, 2, 4, 0, 0, 6, -2]
#guard rectangularQR 3 2 (List.replicate 12 0)
#guard rectangularQR 2 3 [0, 0, 1, 1, -1, 0, 3, 2, 2, -1, 0, 1]

-- Three complex right-hand sides, overwriting their input. Exercise a zero pivot separately.
private def checkRightSolve (r n : ℕ) (rs bs xs : List Float) (singular : Bool) : Bool := Id.run do
  let initial : Mem Float := ⟨[vals rs, vals bs, blank 1], 0⟩
  let env := (Program.environment (b := 3) ![r, n])
  let body : Stmt DenseOp Qry := ops% [r, n] (R, B) → (bad) {
    run packedRightSolve [r, n] (R, B, B, bad)
  }
  let some linked := eval interp fixedTape body env initial | return false
  let some dense := interp.call (.matrix .trsm) [r,n] [(0,0),(1,0)] [(1,0),(2,0)] fixedTape initial
    | return false
  return [linked,dense].all fun out =>
    out.store.get 2 0 == some (if singular then 1 else 0) &&
      (singular || out.store.readBlock 1 0 xs.length == some xs)

#guard checkRightSolve 3 2 [0,1,0,0,1,0,2,0] [-2,1,0,-1,0,2,5,0,1,6,2,-4]
  [1,2,-1,0,2,0,2,-1,1,3,0,-2] false
#guard checkRightSolve 1 2 [1,0,0,0,1,0,0,0] [1,0,2,0] [] true
#guard checkRightSolve 3 0 [] [] [] false

-- A rectangular product may overwrite one input after all its entries have been read.
#guard Id.run do
  let body : Stmt DenseOp Qry := ops% [] (A, B) → () {
    run packedMultiply [2, 1, 1] (A, B, A)
  }
  let some out := eval interp fixedTape body (Program.environment (b := 2) ![])
      ⟨[vals [1, 2, 3, -1], vals [2, 1]], 0⟩ | return false
  return out.store.readBlock 0 0 4 == some [0, 5, 7, 1]

-- Candidate conversion is priced separately from storing the selected rank. The accepted
-- rank has an unsigned tag even though comparison arithmetic was performed on binary64 cells.
#guard (DenseInteger.resources boundedProfile matrices).operationWork (.index .toScalar) [2] == 3
#guard (DenseInteger.resources boundedProfile matrices).operationWork (.index .lit) [2] == 1
#guard match DenseInteger.run boundedProfile matrices (r := 1) (b := 3) ⟨projectorRank⟩
    ![.fp64, IntegerMemory.indexFormat 8, .fp64] finiteLimits typedTape ![2]
    ⟨[numbers [1, 0, 0, 0, 0, 0, 0, 0], blank 1, blank 1], 0⟩ with
  | .ok st =>
    asUnsigned (st.mem.store[1]?.getD []) == some [1] &&
      asNumbers (st.mem.store[2]?.getD []) == some [0]
  | _ => false

#guard match runTyped boundedProfile matrices finiteLimits typedTape 2 0 0
    ⟨[numbers [1, 0, 0, 0, 0, 0, 2, 0], numbers [0, 0], blank 8, blank 8, blank 1], 0⟩ with
  | .ok st =>
    asNumbers (st.mem.store[2]?.getD []) == some [1, 0, 0, 0, 0, 0, 1, 0] &&
      asNumbers (st.mem.store[3]?.getD []) == some (List.replicate 8 0) &&
      asNumbers (st.mem.store[4]?.getD []) == some [1]
  | _ => false

-- The ranked traversal executes an actual split with unsigned size buffers and returns
-- the same factors and tape position as the numerical reference run.
#guard Id.run do
  let some (q, t, flag, pos) := run 4 2 8 equalBlocks fixedTape | return false
  let limits := {finiteLimits with instructions := CountPoly.eval [4, 2, 8] schurProgram.countPoly}
  let .ok out := runTyped boundedProfile matrices limits typedTape 4 2 8
      ⟨[numbers equalBlocks, numbers [0, 0], blank 32, blank 32, blank 1], 0⟩ | return false
  return flag == 0 && pos == 58 && out.mem.pos == pos &&
    asNumbers (out.mem.store[2]?.getD []) == some q &&
    asNumbers (out.mem.store[3]?.getD []) == some t &&
    asNumbers (out.mem.store[4]?.getD []) == some [flag]

-- The same dense backend distinguishes floor of a numerical scalar from a raw unsigned read.
private def floorResult (b : Buf W) :=
  (DenseInteger.model boundedProfile matrices).machine.abstractInterp.index
    (.inr .scalarFloor) [(0, 0)] ⟨[b], 0⟩

#guard floorResult (numbers [2.75]) == some 2
#guard (floorResult (numbers [-0.25])).isNone && (floorResult (numbers [256])).isNone
#guard (floorResult (TypedMemory.buffer (IntegerMemory.indexFormat 8)
  (vals [(2 : Fin 256)]))).isNone
#guard (DenseInteger.resources boundedProfile matrices).queryWork (.inr .scalarFloor) [] == 5
#guard (DenseInteger.resources boundedProfile matrices).queryWork (.inr .toNat) [] == 1

private def bisectionAgrees (n : ℕ) (entries : List Float) (usesFloor : Bool) : Bool := Id.run do
  let par : List Float := [4, 0.001, 0.25]
  let b := NLAlib.SpectralBisection.bisectionProgram (Op := DenseOp) (Tst := Qry)
  let m : Mem Float := ⟨[vals entries, vals par, blank (2*n*n), blank n], 0⟩
  let some ref := eval interp fixedTape b.body (Program.environment (b := 4) ![n, 1, 1]) m
    | return false
  let .ok native := NLAlib.SpectralBisection.IntegerMetadata.solve boundedProfile matrices
      finiteLimits typedTape n 1 1 ⟨[numbers entries, numbers par, blank (2*n*n), blank n], 0⟩
    | return false
  let sawFloor := native.log.any fun
    | (.inr (.inr .scalarFloor), _) => true
    | _ => false
  return sawFloor == usesFloor && native.mem.pos == ref.pos &&
    asNumbers (native.mem.store[2]?.getD []) == (ref.store[2]?.getD []).mapM id &&
    asNumbers (native.mem.store[3]?.getD []) == (ref.store[3]?.getD []).mapM id

#guard bisectionAgrees 1 [3, 0] false
#guard bisectionAgrees 2 [1, 0, 0, 0, 0, 0, 2, 0] true

end NLAlibTools.SpectralSubdivisionOpsSmoke
