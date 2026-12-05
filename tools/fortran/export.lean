import NLAlibTools.Fortran.Export
import NLAlibTools.Fortran.Dlaswp
import NLAlibTools.Fortran.Dgetrs
import NLAlibTools.Fortran.Dgetf2
import NLAlibTools.Fortran.Dtrtrs

/-! Write a canonical fixed-form file from one of the pilot Ops routine values. -/

open NLAlib.Fortran

def main (args : List String) : IO UInt32 := do
  let [name, path] := args | throw (IO.userError "usage: export.lean ROUTINE OUTPUT.f")
  let result := match name with
    | "DTRTRS" => exportRoutine dtrtrs.toInterface dtrtrs.routine rfl
    | "DGETF2" => exportRoutine dgetf2.toInterface dgetf2.routine rfl
    | "DLASWP" => exportRoutine dlaswp.toInterface dlaswp.routine rfl
    | "DGETRS" => exportRoutine dgetrs.toInterface dgetrs.routine rfl
    | "SIGNFLAG" => exportRoutine signFlagInterface signFlag rfl
    | _ => Except.error s!"unknown example {name}"
  match result with
  | .error msg => throw (IO.userError msg)
  | .ok source => IO.FS.writeFile path source
  return 0
