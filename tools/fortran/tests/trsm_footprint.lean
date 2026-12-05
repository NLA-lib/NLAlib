import NLAlibTools.Fortran.TrsmMemory

/-! Check absent triangular entries, padding, degenerate sizes and independent operand slots. -/

open NLAlib NLAlib.Ops NLAlib.Fortran NLAlib.Fortran.Lu NLAlib.Fortran.Lu.Solve

-- Dividing by one deliberately returns a sentinel. Unit triangles must omit the operation.
private def arithmetic : Machine ℚ where
  lit := id
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := fun x y => if y = 1 then 91 else x / y
  neg := Neg.neg
  sqrt := id

private def factor (k : TriKind) : Buf Value :=
  match k with
  | .lower | .lowerTrans =>
    [none, none, none, some (.real 2), none, none, none, none, none]
  | .upper | .upperTrans =>
    [none, none, some (.real 2), none, none, none, none, some (.real 3), some (.real 4)]

private def rhs (a b c d : ℚ) : Buf Value :=
  [some (.chr "prefix"), some (.real a), some (.real b), none, some (.int 99),
    some (.real c), some (.real d), some (.real 71)]

private def fixture (n r : Nat) (hn : n ≤ 2) (hr : r ≤ 2) (k : TriKind) : Call n r where
  trans := 'N'
  lda := 5
  ldb := 4
  offA := 2
  offB := 1
  offP := 1
  aStore := factor k
  pStore := [none, some (.int 2), some (.int 2)]
  bStore := rhs 3 7 5 13
  pos := 17
  hlda := by omega
  hldb := by omega
  hb i j := by
    have hi := i.isLt
    have hj := j.isLt
    change 1 + (j.val * 4 + i.val) < 8
    omega

private def expect (label : String) (x : Call n r) (k : TriKind) (result : Buf Value) :
    IO Unit := do
  let input := x.scope x.bStore (some (.int 0)) (some true) true
  let expected := x.scope result (some (.int 0)) (some true) true
  let some actual := trsmPhysical x arithmetic "DTRSM" k.actuals x.triInputs [(6,x.offB)] input
    | throw (IO.userError s!"{label}: execution failed")
  unless actual.pos == expected.pos && actual.store == expected.store do
    throw (IO.userError s!"{label}: modified words differ from expected")

def main : IO Unit := do
  for k in [TriKind.lower, .upper, .lowerTrans, .upperTrans] do
    let (label, result) := match k with
      | .lower => ("lower",rhs 3 1 5 3)
      | .lowerTrans => ("lower transpose",rhs (-11) 7 (-21) 13)
      | .upper => ("upper",rhs (-9/8) (7/4) (-19/8) (13/4))
      | .upperTrans => ("upper transpose",rhs (3/2) (5/8) (5/2) (11/8))
    expect label (fixture 2 2 (by decide) (by decide) k) k result
    let rowsEmpty := fixture 0 2 (by decide) (by decide) k
    expect s!"{label}, no rows" rowsEmpty k rowsEmpty.bStore
    let rhsEmpty := fixture 2 0 (by decide) (by decide) k
    expect s!"{label}, no RHS" rhsEmpty k rhsEmpty.bStore
  let reals : Blas.Trsm.Codec ℚ ℚ := ⟨fun m a => m.store.get a.1 a.2, id⟩
  let μ : Mem ℚ := ⟨[[none,some 3,some 7], [], [none,none,none,some 2]], 42⟩
  let v : Blas.Trsm.View := ⟨2,(2,2),3,(0,1),4⟩
  let some actual := Blas.Trsm.solveColumns arithmetic reals .lower v μ 1
    | throw (IO.userError "relocated BLAS operands failed")
  unless actual.pos == 42 && actual.store == [[none,some 3,some 1],[],[none,none,none,some 2]] do
    throw (IO.userError "relocated BLAS operands changed incorrect words")
  -- The RHS overwrites an ignored upper entry and an implicit diagonal in the same buffer.
  let shared : Mem ℚ := ⟨[[none,some 2,some 90,none,some 3,some 7,none]], 42⟩
  let overlap : Blas.Trsm.View := ⟨2,(0,0),4,(0,4),3⟩
  let some actual := Blas.Trsm.solveColumns arithmetic reals .lower overlap shared 1
    | throw (IO.userError "disjoint coefficient and RHS cells in a shared buffer failed")
  unless actual.pos == 42 && actual.store == [[none,some 2,some 90,none,some 3,some 1,none]] do
    throw (IO.userError "shared buffer overwrite changed an unrelated word")
  IO.println "TRSM footprint passed for four modes, empty shapes, relocated and shared-buffer views."
