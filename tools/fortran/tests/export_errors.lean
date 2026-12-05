import NLAlibTools.Fortran.Export

/-! Checks of the supported emitter domain for source-independent Lean inputs. -/

open NLAlib.Fortran

private def rejects (i : Interface) (c : Code) (why : String) : Bool :=
  let p : Procedure := { toInterface := i, body := c }
  match exportRoutine i p.routine rfl with
  | .error e => e == why
  | .ok _ => false

private def charInterface : Interface where
  name := "CH"
  args := ["VAL"]
  vars := [{ name := "VAL", ty := .character, access := .output }]

private def check (i : Interface) (c : Code) (why : String) : IO Unit := do
  unless rejects i c why do throw (IO.userError s!"expected diagnostic: {why}")

private def realInterface : Interface where
  name := "REALVAL"
  args := ["X"]
  vars := [{ name := "X", ty := .double, access := .output }]

private def aliasInterface : Interface where
  name := "OVERLAP"
  args := ["N", "A"]
  vars := [{ name := "N", ty := .integer, access := .input },
    { name := "A", ty := .double, shape := ["N", "*"], access := .inout }]

private def logicalInterface : Interface where
  name := "FLAGTEST"
  args := ["OUTCOME"]
  vars := [{ name := "OUTCOME", ty := .logical, access := .output }]

private def repeatedFlag : Nat → Expr
  | 0 => .app "LSAME" [.chr "X", .chr "X"]
  | n + 1 => let x := repeatedFlag n; .app ".AND." [x, x]

def main (args : List String) : IO Unit := do
  check signFlagInterface (.assign "INFO" (.var "INFO")) "read before initialization: INFO"
  check signFlagInterface .ret "undefined output on procedure exit: INFO"
  check signFlagInterface (.count "INFO" (.int 1) (.assign "INFO" (.int 1)))
    "assignment to active DO variable INFO"
  check signFlagInterface (.count "INFO" (.int 1) (.count "INFO" (.int 1) .skip))
    "nested reuse of active DO variable INFO"
  check signFlagInterface (.range "INFO" (.int 2) (.var "N") (.int 0) .skip)
    "DO increment must be nonzero"
  check signFlagInterface (.range "INFO" (.int 1) (.var "N") (.int 1) .skip)
    "unit range uses the counted DO form"
  check charInterface (.assign "VAL" (.chr "AB"))
    "CHARACTER scalar assignment requires a single character"
  check logicalInterface (.assign "OUTCOME" (.app "LSAME" [.chr "", .chr "Y"]))
    "LSAME requires nonempty flags"
  check aliasInterface (.invoke "DTRSM" [.chr "L", .chr "U", .chr "N", .chr "N", .var "N",
    .var "N", .real "1D0", .var "A", .var "N", .var "A", .var "N"])
    "DTRSM requires distinct A and B actual arrays"
  check aliasInterface (.invoke "DSWAP" [.var "N", .real "1D0", .int 1, .real "1D0", .int 1])
    "BLAS array argument needs a double matrix element"
  check signFlagInterface (.assign "INFO" (.app "IDAMAX" [.int 1, .real "1D0", .int 1]))
    "IDAMAX needs an array element"
  check logicalInterface (.assign "OUTCOME" (repeatedFlag 10))
    "statement exceeds 255 fixed-form continuation lines"
  for x in ["1D9999999", "2D308", "1D-325", ".D1", "1D+-1"] do
    check realInterface (.assign "X" (.real x)) s!"invalid double precision literal {x}"
  -- Compile the accepted boundary cases in the Python driver with standard conformance enforced.
  let [path] := args | throw (IO.userError "expected a temporary source path")
  let small : Procedure := {
    toInterface := realInterface
    body := .seq (.assign "X" (.real "5D-324")) (.assign "X" (.real "1.7976931348623157D308")) }
  let signed : Procedure := {
    toInterface := signFlagInterface
    body := .assign "INFO" (.app "-" [.int (-2)]) }
  for (i, output) in [(small, path ++ "/bounds.f"), (signed, path ++ "/signed.f")] do
    match exportRoutine i.toInterface i.routine rfl with
    | .ok source => IO.FS.writeFile output source
    | .error e => throw (IO.userError e)
