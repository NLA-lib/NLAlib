import NLAlibTools.Fortran.TrsmRoundedRun

/-! Executable regression for the padded, rounded two-RHS factor-and-solve certificate. -/

open NLAlib.Ops NLAlib.Fortran NLAlib.Fortran.Lu NLAlib.Fortran.LuRuntime
open NLAlib.Fortran.Lu.Solve NLAlib.Fortran.Lu.Solve.EighthExample

private def word (x : ℚ) : Option Value := some (.real x)

private def expectedFactor : Buf Value :=
  [some (.int 91), word 3, word (3/4), word (3/8), none,
   word 1, word (-3/4), word (-7/8), some (.int 92), word 2, word (-3/2), word (-1), none]

private def expectedPivots : Buf Value :=
  [some (.int 93), some (.int 2), some (.int 3), some (.int 3), some (.int 94)]

private def solution (normal : Bool) : Rect 3 2 :=
  if normal then !![11/8,1/2; 1,93/8; -3/2,-8] else !![1,-7; 7/8,33/8; -5/4,-1/4]

private def expectedResidual (normal : Bool) : Rect 3 2 :=
  if normal then !![1/8,-1/8; -1/8,-1/8; 1/4,0] else !![-1/8,-7/8; 1/8,-1/8; 1/4,-1/4]

private def expectedRhs (X : Rect 3 2) : Buf Value :=
  [some (.int 95), none, word (X 0 0), word (X 1 0), word (X 2 0), some (.int 96),
   none, word (X 0 1), word (X 1 1), word (X 2 1), some (.int 97)]

private def checkRun (flag : Char) : IO Unit := do
  let rhsFrame := rhs flag
  let priorA := some (Value.int (-17))
  let priorB := some (Value.int (-23))
  let some (μ, ν) := referenceFactorSolve layout priorA eighthOps rhsFrame priorB
      (fun _ _ => .int 0) machine
    | throw (IO.userError s!"rounded factor-and-solve failed for {flag}")
  let factorOutput := (layout.original (some (.int 0))).store
  let expectedA := (factorOutput.set 2 expectedFactor).set 4 expectedPivots
  unless μ.store == expectedA && μ.pos == 7 do
    throw (IO.userError s!"unexpected packed factors or pivot log for {flag}: {repr μ.store}")
  let normal := flag.toUpper == 'N'
  let y := rhsFrame.attachLayout layout μ
  let expectedB := y.memory (expectedRhs (solution normal)) (some (.int 0))
  unless ν.store == expectedB.store && ν.pos == 7 do
    throw (IO.userError s!"unexpected solve output or changed padding for {flag}: {repr ν.store}")
  let cells := fun (i : Fin 3) (j : Fin 2) =>
    getReal ν (6, rhsFrame.offB + (j.val * rhsFrame.ldb + i.val))
  for i in List.finRange 3 do
    for j in List.finRange 2 do
      let mut ax : ℚ := 0
      for k in List.finRange 3 do
        let some x := cells k j | throw (IO.userError "uninitialized output word")
        ax := ax + (if normal then input i k else input k i) * x
      unless right i j - ax == expectedResidual normal i j do
        throw (IO.userError s!"incorrect original-system residual for {flag} at ({i},{j})")

def main : IO Unit := do
  for flag in ['N','T','C'] do checkRun flag
  IO.println "Passed 3 padded rounded factor-and-solve cases, including all returned residual entries."
