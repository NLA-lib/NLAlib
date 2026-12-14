/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
import NLAlib.LowRank.Structural.OracleAlgorithms
import NLAlib.Ops.Tools.Machines

/-!
# Execution checks for the batched low-rank programs

Run the actual Ops trees on Float buffers with nonzero offsets. The test SVD
accepts only known small inputs and returns their thin decompositions. An
unexpected intermediate matrix or division by zero fails the run. This tests
buffer layout and reconstruction, without assuming a numerical SVD backend.
-/

set_option linter.hashCommand false

open NLAlib.Ops NLAlib.Ops.Tools NLAlib.Ops.RealKernels NLAlib.LowRank.Oracle

namespace NLAlibTools.OracleAlgorithmsSmoke

private abbrev Block := List Float

private def product (m n p : ℕ) (a b : Block) : Block :=
  (List.range p).flatMap fun j => (List.range m).map fun i =>
    ((List.range n).map fun k => a.getD (k * m + i) 0 * b.getD (j * n + k) 0).sum

private def fixture (m n : ℕ) (x : Block) : Option (List Block) := do
  if min m n == 0 then return [[], [], []]
  if m == 1 && n == 1 then
    let a := x.getD 0 0
    guard (a ≥ 0)
    return [[1], [a], [1]]
  if m == 2 && n == 1 && x == [2, 1] then
    let a := Float.sqrt 5
    return [[2 / a, 1 / a], [a], [1]]
  if m == 1 && n == 2 && x == [2, 1] then
    let a := Float.sqrt 5
    return [[1], [a], [2 / a, 1 / a]]
  let e : Block := [1, 0, 0, 1]
  if m == 2 && n == 2 && x == [2, 0, 0, 1] then return [e, [2, 1], e]
  if m == 2 && n == 2 && x == [4, 0, 0, 1] then return [e, [4, 1], e]
  if m == 2 && n == 2 && x == [4, 4, 4, 4] then
    let a := 1 / Float.sqrt 2
    let u := [a, a, -a, a]
    return [u, [8, 0], u]
  if m == 2 && n == 2 && x == [2, 4, 4, 8] then
    let a := 1 / Float.sqrt 5
    let u := [a, 2*a, -2*a, a]
    return [u, [10, 0], u]
  let b := 1 / Float.sqrt 17
  if m == 2 && n == 2 && x == [4, 16, 16, 64] then
    let u := [b, 4*b, -4*b, b]
    return [u, [68, 0], u]
  if m == 3 && n == 3 && x == [1, 0, 0, 0, 4, 16, 0, 16, 64] then
    let u := [0, b, 4*b, 1, 0, 0, 0, -4*b, b]
    return [u, [68, 1, 0], u]
  failure

private def backend (m n : ℕ) (a : Block) : Interp DenseSpectralOracleOp CmpTst Float where
  index _ _ _ := none
  test t _ ins s := (s.readBlocks ins t.lens).bind (cmpTest t)
  call op ds ins outs τ s := do
    if let some o := Has.proj (G := ScalarOp) op then
      if let .div := o then
        let some [_, [v]] := s.readBlocks ins [1, 1] | failure
        guard (v != 0)
      return ← (floatMachine.fn o).apply ds ins outs τ s
    if let some .mul := Has.proj (G := ProductOp) op then
      let [i,j,k] := ds | failure
      let some [x,y] := s.readBlocks ins [i*j,j*k] | failure
      return ← s.writes outs [product i j k x y]
    if let some .svd := Has.proj (G := SpectralOp) op then
      let [i,j] := ds | failure
      let some [x] := s.readBlocks ins [i*j] | failure
      return ← s.writes outs (← fixture i j x)
    let at' := (List.range m).flatMap fun i =>
      (List.range n).map fun j => a.getD (j*m+i) 0
    match Has.proj (G := BatchedOperatorOp) op, ds with
    | some .forward, [l] =>
      let some [x] := s.readBlocks ins [n*l] | failure
      s.writes outs [product m n l a x]
    | some .adjoint, [l] =>
      let some [y] := s.readBlocks ins [m*l] | failure
      s.writes outs [product n m l at' y]
    | some .both, [l,p] =>
      let some [x,y] := s.readBlocks ins [n*l,m*p] | failure
      s.writes outs [product m n l a x, product n m p at' y]
    | _, _ => failure

private def check (r : Routine DenseSpectralOracleOp CmpTst) (ds : List ℕ)
    (xs : List Block) (want : Block) (m n : ℕ) (a : Block) : Bool := Id.run do
  let inputs := xs.map fun x => vals ([73] ++ x ++ [91])
  let output := [some 17] ++ blank want.length ++ [some 29]
  let initial : Mem Float := ⟨inputs ++ [output], 42⟩
  let env := Env.frame ds ((List.range (xs.length + 1)).map fun i => (i, 1))
  let some t := eval (backend m n a) (fun _ _ => 0) r.body env initial | return false
  let some got := t.store.readBlock xs.length 1 want.length | return false
  return t.pos == initial.pos && t.store.shape == initial.store.shape &&
    t.store.take xs.length == inputs && t.store.get xs.length 0 == some 17 &&
    t.store.get xs.length (want.length + 1) == some 29 &&
    (List.zip got want).all fun (u,v) => (u-v).abs < 1e-10

private def rect := check (m := 2) (n := 3) (a := [2,0,0,1,0,0])
private def symm := check (m := 2) (n := 2) (a := [2,0,0,1])

#guard rect generalizedNystrom [2,3,1,2] [[1,1,0],[1,0,0,1]] [1.6,0.8,0.4,0.2,0,0]
#guard rect rsvd [2,3,2] [[1,0,0,1,0,0]] [2,0,0,0,0,0]
#guard rect rsi [2,3,1,1] [[1,0,0]] [2,0,0,0,0,0]
#guard rect rbki [2,3,1,2] [[1,0,0]] [2,0,0,0,0,0]
#guard rect rbki [2,3,1,0] [[1,0,0]] [0,0,0,0,0,0]
#guard rect rbkiSum [2,3,1,1,1,1] [[1,0,0],[0,1,0]] [2,0,0,1,0,0]
#guard symm nystrom [2,1] [[1,0]] [2,0,0,0]
#guard symm nystromBKI [2,1,2] [[1,0]] [2,0,0,0]
#guard symm nystromSI [2,1,2] [[1,0]] [2,0,0,0]
#guard symm truncate [2,2,1] [[2,0,0,1]] [2,0,0,0]
#guard symm truncate [2,2,0] [[2,0,0,1]] [0,0,0,0]
#guard symm truncate [2,2,4] [[2,0,0,1]] [2,0,0,1]

#guard symm truncatedRBKISum [2,2,1,1,1,0,1] [[0,1],[1,0]] [2,0,0,0]
#guard symm pseudoinverse [1,2] [[2,1]] [0.4,0.2]
#guard symm pseudoinverse [2,1] [[2,1]] [0.4,0.2]
#guard symm pseudoinverse [1,1] [[0]] [0]
#guard rect rsi [2,3,1,1] [[1,1,0]] [128/65,16/65,8/65,1/65,0,0]
#guard symm nystromSI [2,1,2] [[1,1]] [64/33,8/33,8/33,1/33]
#guard check rsvd [2,3,1] [[1,0,0]] [1,0,2,0,3,0] 2 3 [1,0,2,1,3,4]
#guard symm nystromBKI [2,1,0] [[1,1]] [0,0,0,0]

end NLAlibTools.OracleAlgorithmsSmoke
