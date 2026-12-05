/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Basic

/-!
# Fixed-form Fortran export of supported Ops routine trees

The caller supplies the Fortran ABI. The control flow and operations are recovered from the
routine being exported. Tokens stay intact when a statement crosses fixed-form column 72.

## Main results

* `exportRoutine` emits fixed-form source from an Ops tree with a matching ABI.
* `signFlag` is a hand-authored Ops tree for testing independent export.
-/

public section

namespace NLAlib.Fortran

private abbrev Tokens := List String
private abbrev Lines := List Tokens

private def ident (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    'A' ≤ c && c ≤ 'Z' && cs.all (fun x => ('A' ≤ x && x ≤ 'Z') || x.isDigit || x == '_') &&
      s.length ≤ 63

/-- Candidate decimals stay within the finite, nonzero binary64 magnitude range.
The token and exponent limits bound the integer arithmetic of this check. -/
private def doubleLiteral (s : String) : Bool := Id.run do
  if s.length > 66 then return false
  let [mantissa, exponent] := s.toUpper.splitOn "D" | return false
  let expText := if exponent.startsWith "+" then (exponent.drop 1).toString else exponent
  if exponent.startsWith "+-" then return false
  let some exp := expText.toInt? | return false
  let parts := mantissa.splitOn "."
  if parts.length > 2 then return false
  let frac := parts[1]?.getD ""
  let some coeff := (String.join parts).toNat? | return false
  if coeff == 0 then return true
  let scale := exp - Int.ofNat frac.length
  if scale.natAbs > 400 then return false
  let num := coeff * 10 ^ scale.toNat
  let den := 10 ^ (-scale).toNat
  return den ≤ num * 2 ^ 1074 && num ≤ den * (2 ^ 53 - 1) * 2 ^ 971

private def findDecl (i : Interface) (name : String) : Except String Decl :=
  match i.find? name with
  | some d => .ok d
  | none => .error s!"unknown variable {name}"

private def writable (v : Decl) : Bool := v.access != .input && v.value.isNone

private def checkInterface (i : Interface) : Except String Unit := do
  let names := i.vars.map (·.name)
  unless ident i.name && names.all ident && names.Nodup && i.args.Nodup do
    throw "expected distinct uppercase Fortran identifiers"
  let reserved := ["LSAME", "DTRSM", "XERBLA", "MAX", "MIN", "ABS",
    "DLAMCH", "IDAMAX", "DSWAP", "DSCAL", "DGER"]
  if names.contains i.name || reserved.contains i.name || names.any reserved.contains ||
      names.contains "DLASWP" then
    throw "procedure, external and variable names must be distinct"
  for name in i.args do
    let d ← findDecl i name
    if d.access == .local then throw s!"dummy argument {name} has local access"
  for d in i.vars do
    unless i.args.contains d.name == (d.access != .local) do
      throw s!"inconsistent argument access for {d.name}"
    match d.shape with
    | [] => pure ()
    | ["*"] =>
      unless d.access != .local && d.ty == .integer do throw s!"unsupported vector {d.name}"
    | [ld, "*"] =>
      let stride ← findDecl i ld
      unless d.access != .local && d.ty == .double && stride.ty == .integer &&
          stride.shape.isEmpty && stride.access == .input do
        throw s!"unsupported matrix declaration for {d.name}"
    | _ => throw s!"unsupported shape for {d.name}"
    if d.value.isSome && d.access != .local then throw s!"dummy parameter {d.name}"

private structure Rendered where
  ty : FType
  words : Tokens

private def argList (items : List Tokens) : Tokens :=
  ["("] ++ (items.intersperse [","]).flatten ++ [")"]

/-- A scalar subscript can denote the starting address of a BLAS actual argument. -/
private def isMatrixElement (i : Interface) (e : Expr) : Bool :=
  match e with
  | .app n [_, _] =>
    (i.find? n).any fun d => d.ty == .double && d.shape.length == 2
  | _ => false

private def renderExpr (i : Interface) (fuel : Nat) (e : Expr) : Except String Rendered := do
  match fuel with
  | 0 => throw "expression nesting exceeds export limit"
  | fuel + 1 =>
    match e with
    | .int n =>
      unless n.natAbs ≤ maxInteger do throw "integer literal exceeds supported signed range"
      let ws := if n < 0 then ["(", toString n, ")"] else [toString n]
      return ⟨.integer, ws⟩
    | .real token =>
      unless doubleLiteral token do throw s!"invalid double precision literal {token}"
      return ⟨.double, [token]⟩
    | .chr s =>
      unless s.toList.all (fun x => ' ' ≤ x && x ≤ '~') do throw "unsupported character value"
      return ⟨.character, ["'" ++ s.replace "'" "''" ++ "'"]⟩
    | .var name =>
      let d ← findDecl i name
      unless d.shape.isEmpty do throw s!"expected a scalar, found {name}"
      return ⟨d.ty, [name]⟩
    | .app name args =>
      if name == "LSAME" && args.contains (.chr "") then throw "LSAME requires nonempty flags"
      let xs : List Rendered ← args.mapM (renderExpr i fuel)
      let ts : List FType := xs.map (·.ty)
      let ws : List Tokens := xs.map (·.words)
      match name, ts, ws with
      | ".NOT.", [.logical], [x] => return ⟨.logical, ["(", name] ++ x ++ [")"]⟩
      | "-", [t], [x] =>
        unless t == .integer || t == .double do throw "unary minus expects a number"
        return ⟨t, ["(", "-"] ++ x ++ [")"]⟩
      | "ABS", [.double], _ => return ⟨.double, [name] ++ argList ws⟩
      | "DLAMCH", [.character], _ =>
        if args.contains (.chr "") then throw "DLAMCH requires a nonempty flag"
        return ⟨.double, [name] ++ argList ws⟩
      | "IDAMAX", [.integer, .double, .integer], _ =>
        unless args[1]?.any (isMatrixElement i) do throw "IDAMAX needs an array element"
        return ⟨.integer, [name] ++ argList ws⟩
      | ".AND.", [.logical, .logical], [x, y] | ".OR.", [.logical, .logical], [x, y] =>
        return ⟨.logical, ["("] ++ x ++ [name] ++ y ++ [")"]⟩
      | op, [a, b], [x, y] =>
        if ([".LT.", ".GE.", ".EQ.", ".NE."].contains op ||
            (op == ".GT." && a == .integer)) && a == b &&
            (a == .integer || a == .double) then
          return ⟨.logical, ["("] ++ x ++ [name] ++ y ++ [")"]⟩
        if op == "LSAME" && a == .character && b == .character then
          return ⟨.logical, [op] ++ argList ws⟩
        if a == b && ((["+", "-", "*", "/"].contains op && a == .integer) ||
            (op == "/" && a == .double)) then
          return ⟨a, ["("] ++ x ++ [op] ++ y ++ [")"]⟩
        if ["MAX", "MIN"].contains op && a == .integer && b == .integer then
          return ⟨.integer, [op] ++ argList ws⟩
        let d ← findDecl i op
        unless d.shape.length == 2 && a == .integer && b == .integer do
          throw s!"unsupported function or subscript expression {op}"
        return ⟨d.ty, [op] ++ argList ws⟩
      | n, [.integer], _ =>
        let d ← findDecl i n
        unless d.shape == ["*"] do throw s!"expected an assumed-size vector {n}"
        return ⟨d.ty, [n] ++ argList ws⟩
      | _, _, _ => throw s!"unsupported expression or argument types for {name}"

private def exprOf (i : Interface) (e : Expr) (ty : FType) : Except String Tokens := do
  let r ← renderExpr i 512 e
  unless r.ty == ty do throw "expression has the wrong Fortran type"
  return r.words

private def scalarValue (i : Interface) (e : Expr) (ty : FType) : Except String Tokens := do
  if let .chr s := e then
    if s.length != 1 then throw "CHARACTER scalar assignment requires a single character"
  exprOf i e ty

private def actualMatrix (i : Interface) (e : Expr) (write : Bool) : Except String Tokens := do
  let .var name := e | throw "expected a matrix variable at call"
  let d ← findDecl i name
  unless d.ty == .double && d.shape.length == 2 && (!write || writable d) do
    throw s!"unsupported matrix actual argument {name}"
  return [name]

private def arrayElement (i : Interface) (e : Expr) (write : Bool) : Except String Tokens := do
  unless isMatrixElement i e do throw "BLAS array argument needs a double matrix element"
  let some n := e.arrayBase? | throw "missing array name"
  let d ← findDecl i n
  if write && !writable d then throw s!"BLAS writes read-only array {n}"
  exprOf i e .double

private def callArgs (i : Interface) (name : String) (args : List Expr) :
    Except String (List Tokens) := do
  match name, args with
  | "XERBLA", [routine, index] =>
    return [← exprOf i routine .character, ← exprOf i index .integer]
  | "DLASWP", [n, a, lda, lo, hi, ipiv, inc] =>
    if i.name == name then throw "recursive DLASWP calls are outside this profile"
    let .var p := ipiv | throw "DLASWP expects an integer pivot vector"
    let decl ← findDecl i p
    unless decl.ty == .integer && decl.shape == ["*"] do throw "expected an integer pivot vector"
    return [← exprOf i n .integer, ← actualMatrix i a true, ← exprOf i lda .integer,
      ← exprOf i lo .integer, ← exprOf i hi .integer, [p], ← exprOf i inc .integer]
  | "DTRSM", [side, uplo, transFlag, diag, n, nrhs, alpha, a, lda, b, ldb] =>
    if [side, uplo, transFlag, diag].contains (.chr "") then throw "DTRSM requires nonempty flags"
    if a == b then throw "DTRSM requires distinct A and B actual arrays"
    return [← exprOf i side .character, ← exprOf i uplo .character, ← exprOf i transFlag .character,
      ← exprOf i diag .character, ← exprOf i n .integer, ← exprOf i nrhs .integer,
      ← exprOf i alpha .double, ← actualMatrix i a false, ← exprOf i lda .integer,
      ← actualMatrix i b true, ← exprOf i ldb .integer]
  | "DSWAP", [n, x, incx, y, incy] =>
    return [← exprOf i n .integer, ← arrayElement i x true, ← exprOf i incx .integer,
      ← arrayElement i y true, ← exprOf i incy .integer]
  | "DSCAL", [n, alpha, x, incx] =>
    return [← exprOf i n .integer, ← exprOf i alpha .double, ← arrayElement i x true,
      ← exprOf i incx .integer]
  | "DGER", [m, n, alpha, x, incx, y, incy, a, lda] =>
    return [← exprOf i m .integer, ← exprOf i n .integer, ← exprOf i alpha .double,
      ← arrayElement i x false, ← exprOf i incx .integer, ← arrayElement i y false,
      ← exprOf i incy .integer, ← arrayElement i a true, ← exprOf i lda .integer]
  | _, _ => throw s!"unsupported call or arity for {name}"

private def statements (i : Interface) (active : List String) : Code → Except String Lines
  | .skip => pure []
  | .ret => pure [["RETURN"]]
  | .seq a b => return (← statements i active a) ++ (← statements i active b)
  | .assign name e => do
    if active.contains name then throw s!"assignment to active DO variable {name}"
    let d ← findDecl i name
    unless writable d && d.shape.isEmpty do throw s!"cannot assign scalar {name}"
    return [[name, "="] ++ (← scalarValue i e d.ty)]
  | .store name indices e => do
    let d ← findDecl i name
    unless writable d && !d.shape.isEmpty do throw s!"cannot write array {name}"
    return [(← exprOf i (.app name indices) d.ty) ++ ["="] ++ (← scalarValue i e d.ty)]
  | .branch cond yes no => do
    let test ← exprOf i cond .logical
    let positive ← statements i active yes
    let negative ← statements i active no
    return [["IF", "("] ++ test ++ [")", "THEN"]] ++ positive ++
      (if negative.isEmpty then [] else [["ELSE"]] ++ negative) ++ [["END", "IF"]]
  | .count name last body => do
    if active.contains name then throw s!"nested reuse of active DO variable {name}"
    let d ← findDecl i name
    unless writable d && d.shape.isEmpty && d.ty == .integer do throw s!"invalid DO variable {name}"
    return [["DO", name, "=", "1", ","] ++ (← exprOf i last .integer)] ++
      (← statements i (name :: active) body) ++ [["END", "DO"]]
  | .range name first last step body => do
    if step == .int 0 then throw "DO increment must be nonzero"
    if first == .int 1 && step == .int 1 then throw "unit range uses the counted DO form"
    if active.contains name then throw s!"nested reuse of active DO variable {name}"
    let d ← findDecl i name
    unless writable d && d.shape.isEmpty && d.ty == .integer do throw s!"invalid DO variable {name}"
    let triplet ← [first,last,step].mapM (fun e => exprOf i e .integer)
    return [["DO", name, "="] ++ (triplet.intersperse [","]).flatten] ++
      (← statements i (name :: active) body) ++ [["END", "DO"]]
  | .invoke name args => return [["CALL", name] ++ argList (← callArgs i name args)]

private def checkReads (i : Interface) (available : List String) (es : List Expr) :
    Except String Unit := do
  for name in es.flatMap (Expr.refs i) do
    unless available.contains name do throw s!"read before initialization: {name}"

private def checkExit (i : Interface) (available : List String) : Except String Unit := do
  for v in i.vars do
    if v.access == .output && !available.contains v.name then
      throw s!"undefined output on procedure exit: {v.name}"

/-- None denotes an unconditional return. Joins retain variables written on every live path. -/
private def checkFlow (i : Interface) (available : List String) :
    Code → Except String (Option (List String))
  | .skip => pure (some available)
  | .ret => do checkExit i available; return none
  | .assign name e => do
    checkReads i available [e]
    return some (name :: available)
  | .store name indices e => do
    checkReads i available [.app name indices, e]
    return some available
  | .invoke _ args => do
    checkReads i available args
    return some available
  | .seq a b => do
    let some next ← checkFlow i available a | return none
    checkFlow i next b
  | .branch cond yes no => do
    checkReads i available [cond]
    let a ← checkFlow i available yes
    let b ← checkFlow i available no
    match a, b with
    | some xs, some ys => return some (xs.filter ys.contains)
    | _, none => return a
    | none, _ => return b
  | .count name last body => do
    checkReads i available [last]
    let next := name :: available
    let _ ← checkFlow i next body
    return some next
  | .range name first last step body => do
    checkReads i available [first,last,step]
    let next := name :: available
    let _ ← checkFlow i next body
    return some next

private def typeWords : FType → Tokens
  | .integer => ["INTEGER"]
  | .logical => ["LOGICAL"]
  | .character => ["CHARACTER"]
  | .double => ["DOUBLE", "PRECISION"]

private def intent : Mode → Tokens
  | .input => [",", "INTENT(IN)"]
  | .output => [",", "INTENT(OUT)"]
  | .inout => [",", "INTENT(INOUT)"]
  | .local => []

private def declarations (i : Interface) : Except String Lines := do
  let mut out := []
  let vars := i.vars.filter (·.shape.isEmpty) ++ i.vars.filter (fun d => !d.shape.isEmpty)
  for d in vars do
    let dims := if d.shape.isEmpty then [] else argList (d.shape.map fun s => [s])
    out := out ++ [typeWords d.ty ++ intent d.access ++ ["::", d.name] ++ dims]
    if let some e := d.value then
      match e with
      | .real _ | .int _ | .chr _ =>
        out := out ++ [["PARAMETER", "(", d.name, "="] ++ (← scalarValue i e d.ty) ++ [")"]]
      | _ => throw s!"unsupported nonliteral parameter {d.name}"
  return out

private def fixedLine (ws : Tokens) : Except String String := do
  let mut doneLines := []
  let mut row := "      "
  for w in ws do
    if w.length > 66 then throw s!"token exceeds fixed-form line capacity: {w}"
    let space := if row.length == 6 then "" else " "
    if row.length + space.length + w.length > 72 then
      if doneLines.length == 255 then throw "statement exceeds 255 fixed-form continuation lines"
      doneLines := doneLines ++ [row]
      row := "     &" ++ w
    else
      row := row ++ space ++ w
  return String.intercalate "\n" (doneLines ++ [row])

/-- Recover a supported routine tree and emit canonical fixed-form Fortran with the supplied ABI.
The equality checks all port, dimension, and separation metadata of the routine. -/
def exportRoutine (i : Interface) (r : Ops.Routine Op Test) (_abi : i.wrap r.body = r) :
    Except String String := do
  checkInterface i
  let c ← recover i r
  let available := (i.vars.filter fun d => d.value.isSome || d.access == .input ||
    d.access == .inout).map (·.name)
  if let some finalState ← checkFlow i available c then checkExit i finalState
  let body ← statements i [] c
  let words := body.flatten
  let mut externals := []
  if words.contains "LSAME" then
    externals := externals ++ [["LOGICAL", "::", "LSAME"], ["EXTERNAL", "::", "LSAME"]]
  for (name, ty) in [("DLAMCH", FType.double), ("IDAMAX", FType.integer)] do
    if words.contains name then
      externals := externals ++ [typeWords ty ++ ["::", name], ["EXTERNAL", "::", name]]
  for name in ["XERBLA", "DTRSM", "DLASWP", "DSCAL", "DSWAP", "DGER"] do
    if words.contains name then externals := externals ++ [["EXTERNAL", "::", name]]
  let first := ["SUBROUTINE", i.name] ++ argList (i.args.map fun s => [s])
  let lines := [first, ["IMPLICIT", "NONE"]] ++ (← declarations i) ++ externals ++ body ++ [["END"]]
  return String.intercalate "\n" (← lines.mapM fixedLine) ++ "\n"

/-- Scalar ABI of the source-independent sign example. -/
@[expose] def signFlagInterface : Interface where
  name := "SIGNFLAG"
  args := ["N", "INFO"]
  vars := [{ name := "N", ty := .integer, access := .input },
    { name := "INFO", ty := .integer, access := .output }]

/-- A branch authored with Ops constructors. The two leaves write opposite signs to INFO. -/
@[expose] def signFlag : Ops.Routine Op Test :=
  let i := signFlagInterface
  let cond := Expr.app ".LT." [.var "N", .int 0]
  i.wrap <| i.scoped <| .ite (.condition cond) [] (i.inputs [cond])
    (.call (.assign "INFO" (.int (-1))) [] (i.inputs [.int (-1)]) [i.operand "INFO"])
    (.call (.assign "INFO" (.int 1)) [] (i.inputs [.int 1]) [i.operand "INFO"])

end NLAlib.Fortran
