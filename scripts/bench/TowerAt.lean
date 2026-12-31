import VerifiedRisch.Examples.TowerAt

/-! Runs of the tower builder at the point `1`. -/

open VerifiedRisch VerifiedRisch.Examples.TowerAt

def runs : List (String × (Unit → String)) := [
  -- `log(2x) = log x + log 2`: the constant `log 2` is found and added
  ("log x, log(2x); log(2x)/x", fun _ ↦ answer one [.log x, .log (.mul (r 2) x)] (div (s 1) x)),
  ("log x, log(2x); 1/(log(2x) - log x)", fun _ ↦ answer one [.log x, .log (.mul (r 2) x)] (.inv (sub (s 1) (s 0)))),
  ("log x, log(2x); log(2x) - log x - log 2 = 0", fun _ ↦ toString (isZeroAt one [.log x, .log (.mul (r 2) x)] (sub (sub (s 1) (s 0)) (lg 2)))),
  ("log x; log(6) log x", fun _ ↦ answer one [.log x] (.mul (lg 6) (s 0))),
  ("exp x, exp(x + 1); 1/x exp(x+1)", fun _ ↦ answer one [.exp x, .exp (.add x (r 1))] (div (s 1) x)),
  ("exp x, exp(x + 1); exp(x+1) + exp x", fun _ ↦ answer one [.exp x, .exp (.add x (r 1))] (.add (s 1) (s 0))),
  -- `√(−x)` above `√x` asks for `i`
  ("sqrt x, sqrt(-x); sqrt(x) sqrt(-x)", fun _ ↦ answer one [rt 2 x, rt 2 (.neg x)] (.mul (s 0) (s 1))),
  ("sqrt x, sqrt(-x); sqrt(-x)^2 + x = 0", fun _ ↦ toString (isZeroAt one [rt 2 x, rt 2 (.neg x)] (.add (.mul (s 1) (s 1)) x))),
  ("sqrt x, sqrt(2x); sqrt(x) sqrt(2x)", fun _ ↦ answer one [rt 2 x, rt 2 (.mul (r 2) x)] (.mul (s 0) (s 1))),
  ("log x, exp(sqrt 2 log x)", fun _ ↦ answer one [.log x, .exp (.mul (.const (.exp (.mul (.log (.num (2, 0))) (.num (1/2, 0))))) (s 0))] (s 1)),
  ("exp x, sqrt(exp x), exp(x/2); sqrt(exp x) = exp(x/2)", fun _ ↦ toString (isZeroAt one [.exp x, rt 2 (s 0), .exp (.mul (r (1/2)) x)] (sub (s 1) (s 2)))),
  ("sqrt(x + 1), exp x; exp x + 1/sqrt(x+1)", fun _ ↦ answer one [rt 2 (.add x (r 1)), .exp x] (.add (s 1) (.inv (s 0)))),
  ("sqrt x, exp(sqrt x); exp(sqrt x)", fun _ ↦ answer one [rt 2 x, .exp (s 0)] (s 1)),
  ("sqrt x, exp(sqrt x); exp(sqrt x)/x", fun _ ↦ answer one [rt 2 x, .exp (s 0)] (div (s 1) x)),
  ("log x, sqrt(log x); 1/(x sqrt(log x))", fun _ ↦ answer (.num (2, 0)) [.log x, rt 2 (s 0)] (.inv (.mul x (s 1)))),
  ("log x, sqrt(log x); sqrt(log x)", fun _ ↦ answer (.num (2, 0)) [.log x, rt 2 (s 0)] (s 1)),
  ("sqrt(x^3 + 1)", fun _ ↦ answer one [rt 2 (.add (.mul x (.mul x x)) (r 1))] (s 0)),
  ("exp(x^2)", fun _ ↦ answer one [.exp (.mul x x)] (s 0)),
  -- seven constants are missing, one after the other
  ("log x, log(2x), log(3x), log(5x); log(5x)/x", fun _ ↦ answer one (.log x :: [2, 3, 5].map fun q ↦ .log (.mul (r q) x)) (div (s 3) x)),
  ("log x, log(2x), log(3x), log(5x), log(7x), log(11x), log(13x), log(17x); log(17x)/x",
    fun _ ↦ answer one (.log x :: [2, 3, 5, 7, 11, 13, 17].map fun q ↦ .log (.mul (r q) x)) (div (s 7) x))]

def main (args : List String) : IO Unit := do
  let some i := args.head?.bind String.toNat? | IO.println s!"{runs.length}"
  let some (n, f) := runs[i]? | return
  let t0 ← IO.monoMsNow
  let a := f ()
  IO.println s!"{n}: {a}"
  IO.println s!"  {(← IO.monoMsNow) - t0} ms"
