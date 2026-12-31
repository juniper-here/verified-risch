import VerifiedRisch.Formula

/-!
Runs the path from a formula to a printed answer: each line is `id | integrand | names` in reverse Polish notation (`RealForm.ofRPN`, written by `to_rpn.py`), and each
answer is `id | verdict | details | milliseconds`. With `verdict` as an argument, nothing is printed for an elementary answer; with `here`,
the variable is not changed either (`Formula.decideHere`). With `quick`, integrals with a curve of genus 1 or more are refused at once. With
`complex`, the details are the complex formula that goes to the printer. With `num`, an antiderivative is
tested numerically instead of printed. With `change`, the changes of the variable are tested numerically.
-/

open VerifiedRisch AntiderivCheck

/-- The quotient of the integrand at the point `z` and the changed integrand at `u(z)` times `u′(z)`, numerically: `1` for a right change, up to
the branches of roots. -/
def testChange (f : Formula.Cx) (z : ℚ × ℚ) : String :=
  let c := Formula.changes f
  if c.f = f then "none" else
  let at' (g : Formula.Cx) (d : ℚ) := (Formula.subst (.add (.const (z.1 + d)) (.mul (.const z.2) .I)) (fun _ ↦ none) g)
  let u := c.back .var
  let h : ℚ := 1 / 100000
  match Formula.Back.num (at' f 0), Formula.Back.num (.mul (Formula.subst (at' u 0) (fun _ ↦ none) c.f)
    (.div (.add (at' u h) (.neg (at' u (-h)))) (.const (2 * h)))) with
  | some a, some b =>
    let n := b.1 * b.1 + b.2 * b.2
    s!"{(a.1 * b.1 + a.2 * b.2) / n} {(a.2 * b.1 - a.1 * b.2) / n}"
  | _, _ => "no value"

/-- `F′ / f` numerically at the point `z`, for an antiderivative `F` of `f`. -/
def testAnswer (f F : Formula.Cx) (z : ℚ × ℚ) : Option (Float × Float) := do
  let at' (g : Formula.Cx) (d : ℚ) := Formula.Back.num (Formula.subst (.add (.const (z.1 + d)) (.mul (.const z.2) .I)) (fun _ ↦ none) g)
  let h : ℚ := 1 / 100000
  let a ← at' f 0
  let u ← at' F h
  let v ← at' F (-h)
  let d := (Float.div (u.1 - v.1) 0.00002, Float.div (u.2 - v.2) 0.00002)
  let n := a.1 * a.1 + a.2 * a.2
  if n < 1e-24 then none else some ((d.1 * a.1 + d.2 * a.2) / n, (d.2 * a.1 - d.1 * a.2) / n)

/-- `F` tested at some points: right, wrong, or no value. -/
def testAll (f F : Formula.Cx) : String × String :=
  let l := [(37 / 100, 21 / 100), (13 / 10, -4 / 10), (-7 / 10, 9 / 10), (11 / 10, 0), (23 / 10, 1 / 10)].filterMap (testAnswer f F)
  let ok := l.filter fun (a, b) ↦ (a - 1).abs + b.abs < 1e-3
  (if ok.length > 0 then (if ok.length = l.length then "elementary, right" else "elementary, right at some points") else
    if l.isEmpty then "elementary, no value" else "elementary, WRONG", ", ".intercalate (l.map fun (a, b) ↦ s!"{a} {b}"))

def main (args : List String) : IO Unit := do
  let i ← IO.getStdin
  let o ← IO.getStdout
  repeat
    let l ← i.getLine
    if l.isEmpty then break
    match (l.trimAscii.toString.splitOn "|").map fun s ↦ (s.splitOn " ").filter (· ≠ "") with
    | [n] :: f :: rest =>
      let t0 ← IO.monoMsNow
      let r := match RealForm.ofRPN f with
        | none => ("parse", "")
        | some f =>
          let by' := if args.contains "here" then Formula.decideHere else (Formula.decide · !args.contains "quick")
          if args.contains "change" then
            let f := RealForm.CExpr.complexify f
            ("change", ", ".intercalate ([(37 / 100, 21 / 100), (13 / 10, -4 / 10), (-7 / 10, 9 / 10)].map (testChange f)))
          else if args.contains "pull" then Formula.verdict f fun f ↦
            Formula.decideHere (Formula.pulled f)
          else if args.contains "num" then match Formula.withParams by' (RealForm.CExpr.complexify f) with
            | .elem F | .found F => testAll (RealForm.CExpr.complexify f) F
            | _ => Formula.verdict f by'
          else if args.contains "complex" then match Formula.withParams by' (RealForm.CExpr.complexify f) with
            | .elem F => ("elementary", ((((reprStr F).replace "\n" " ").replace "AntiderivCheck.RealForm.CExpr." "").replace " : Rat" ""))
            | _ => Formula.verdict f by'
          else if args.contains "verdict" || args.contains "here" then Formula.verdict f by' else Formula.run f {} by'
      -- `b=2` in the third field: the parameter `a2` is printed as `b`
      let names := ((rest.headD []).filterMap fun s ↦ match s.splitOn "=" with | [a, i] => some (i, a) | _ => none).mergeSort fun a b ↦ b.1.length < a.1.length || b.1.length = a.1.length && b.1 ≤ a.1
      o.putStr s!"{n} | {r.1} | {names.foldl (fun s (i, a) ↦ s.replace ("a" ++ i) a) r.2}"
      o.putStrLn s!" | {(← IO.monoMsNow) - t0}"
    | _ => o.putStrLn "bad line"
    o.flush
