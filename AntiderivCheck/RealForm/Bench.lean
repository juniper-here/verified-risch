import AntiderivCheck.RealForm.AnswerC
import AntiderivCheck.RealForm.Exact

/-!
# Round-trip test on benchmark rows

`lake env lean --run AntiderivCheck/RealForm/Bench.lean < file`: each line is `id | integrand | answer` in reverse Polish
notation. The reference answer is first turned into complex logs and exponentials (`complexify`), then
the stage has to find a real form again. Output per line: `id | status | answer`. Status: `ok n` with the number of points around which
the answer is proved, with `*` if no choice is printed though it is not proved on every interval, or `none: reason`; `unchecked` means that a form was found and the zero test did not close. The argument `real`
selects the real reading, `plain` the spelling that is multiplied out; `first` shows whether the first candidate passes.
-/

open AntiderivCheck AntiderivCheck.RealForm

def one (c : Conv) (line : String) : String :=
  match (line.splitOn "|").map fun s => (s.splitOn " ").filter (· ≠ "") with
  | [i, f, a] => match ofRPN f, ofRPN a with
    | some f, some a =>
      let A := CExpr.complexify a
      match (if c.real then (Answer.ofRealForm f A 12 c).map fun r => (s!"{r.pts.length}", r.print c)
          else (AnswerC.ofRealForm f A 12 c [a]).map fun r => (s!"{r.pts.length}" ++ if r.every && !r.proved then "*" else "", r.print c)) with
      | .error e => s!"{i.headD "?"} | none: {e} | "
      | .ok (n, s) => s!"{i.headD "?"} | ok {n} | {s}"
    | _, _ => s!"{i.headD "?"} | parse | "
  | _ => "bad line"

/-- Does the first candidate of the stage pass, in the shortest spelling and multiplied out? -/
def first (line : String) : String :=
  match (line.splitOn "|").map fun s => (s.splitOn " ").filter (· ≠ "") with
  | [i, f, a] => match ofRPN f, ofRPN a with
    | some f, some a =>
      let A := CExpr.complexify a
      let s := match attempt f A 12 {} false with
        | .ok r => (if r.ok then "short passes" else "short fails", printWith r.F r.cfg.pos)
        | .error e => ("short error", e)
      let p := if s.1 = "short passes" then "" else match attempt f A 12 { short := false } false with
        | .ok r => if r.ok then ", plain passes" else ", plain fails"
        | .error _ => ", plain error"
      s!"{i.headD "?"} | {s.1}{p} | {s.2}"
    | _, _ => s!"{i.headD "?"} | parse | "
  | _ => "bad line"

/-- Real printing: `exact`, or `part` with the conditions that are not proved. -/
def exact (line : String) : String :=
  match (line.splitOn "|").map fun s => (s.splitOn " ").filter (· ≠ "") with
  | [i, f, a] => match ofRPN f, ofRPN a with
    | some f, some a =>
      let r := match Answer.ofExact f (CExpr.complexify a) 12 { real := true } [a] with
        | some (b, true) => s!"exact | {Answer.printExact (b, true)}"
        | some (b, false) => s!"part {b.missing.map fun (s : Expr × Bool) => toStr s.1 ++ if s.2 then ">0" else "/=0"} | {Answer.printExact (b, false)}"
        | none => "none | "
      s!"{i.headD "?"} | {r}"
    | _, _ => s!"{i.headD "?"} | parse | "
  | _ => "bad line"

def main (args : List String) : IO Unit := do
  let c : Conv := { short := !args.contains "plain", real := args.contains "real" }
  let i ← IO.getStdin
  let o ← IO.getStdout
  repeat
    let l ← i.getLine
    if l.isEmpty then break
    o.putStrLn ((if args.contains "first" then first else if args.contains "exact" then exact else one c) l.trimAscii.toString)
    o.flush
