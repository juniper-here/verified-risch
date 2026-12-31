import VerifiedRisch.ConstOfExpr
import VerifiedRisch.RelationGuess
import VerifiedRisch.ConstRootChain

/-!
Runs the zero test for constants (`CExpr.isZero`) on known identities and near misses, with timings:
`lake env lean --run scripts/ConstZeroTests.lean`. Fails if an answer is wrong.

Each line also shows the verdict of the zero test on the tower of constants over `ℚ`, over `ℚ(i)` and over
the field of the expression's root, and over the field of all its roots (`CTower.zeroQ`, `CTower.zeroI`,
`CTower.zeroAuto`, `CTower.zeroRoots`; `none` where the tower
has no code), which is right assuming Schanuel's conjecture. A wrong verdict there fails the script too.

`CExpr.isZero` takes a proof of Schanuel's conjecture as an argument, because a function has to be shown to
stop. To run it here that argument is `RTB.Schanuel.schanuel`, RTB's axiom. This script is the only place
that does so; the library uses the conjecture as a hypothesis only. Expressions of roots alone are tested with
`CExpr.isZeroRoots` too, which needs no conjecture.
-/

open VerifiedRisch VerifiedRisch.ExpLog VerifiedRisch.CExpr

namespace ConstZeroTests

def q (a : ℚ) : CExpr := ofRat a
def sum (l : List CExpr) : CExpr := l.foldl .add (q 0)
def lg (a : ℚ) : CExpr := (q a).log
def rt (a : ℚ) (n : ℕ) : CExpr := (q a).nthRoot n
/-- `a π`. -/
def pi (a : ℚ) : CExpr := (q a).mul CExpr.pi
/-- A constant of the antiderivative checker. -/
def ck (e : AntiderivCheck.Expr) : CExpr := (ofExpr e).getD (q 1)

/-- Expressions, and whether they are `0`. -/
def tests : List (String × CExpr × Bool) := [
  ("log 4 = 2 log 2", sub (lg 4) ((q 2).mul (lg 2)), true),
  ("log 12! = log 2 + ... + log 12", sub (lg 479001600) (sum ((List.range 11).map fun k ↦ lg (k + 2))), true),
  ("log 2^97 3^55", sub (lg (2 ^ 97 * 3 ^ 55)) (((q 97).mul (lg 2)).add ((q 55).mul (lg 3))), true),
  ("exp(i pi) = -1", (I.mul (pi 1)).exp.add (q 1), true),
  ("log exp(4 i) = 4 i - 2 pi i", (sub (I.mul (q 4)).exp.log (I.mul (q 4))).add (I.mul (pi 2)), true),
  ("log(-1 - i) = log(2)/2 - 3 pi i/4", sub (CExpr.num (-1, -1)).log
    (sub ((lg 2).mul (q (1 / 2))) (I.mul (pi (3 / 4)))), true),
  ("Machin", sub (sub ((q 4).mul (arctan (q (1 / 5)))) (arctan (q (1 / 239)))) (pi (1 / 4)), true),
  ("Gauss, arctan 1/18, 1/57, 1/239", sub (sum [(q 12).mul (arctan (q (1 / 18))),
    (q 8).mul (arctan (q (1 / 57))), (q (-5)).mul (arctan (q (1 / 239)))]) (pi (1 / 4)), true),
  ("sqrt 2 sqrt 3 = sqrt 6", sub ((rt 2 2).mul (rt 3 2)) (rt 6 2), true),
  ("sqrt(5 + 2 sqrt 6) = sqrt 2 + sqrt 3", sub (nthRoot ((q 5).add ((q 2).mul (rt 6 2))) 2)
    ((rt 2 2).add (rt 3 2)), true),
  ("Ramanujan, (2^(1/3) - 1)^(1/3)", sub (nthRoot (sub (rt 2 3) (q 1)) 3)
    (sum [rt (1 / 9) 3, (rt (2 / 9) 3).neg, rt (4 / 9) 3]), true),
  ("log(1 + sqrt 2) = -log(sqrt 2 - 1)", ((q 1).add (rt 2 2)).log.add (sub (rt 2 2) (q 1)).log, true),
  ("cos(pi/5) = (1 + sqrt 5)/4", sub (cos (pi (1 / 5))) (((q 1).add (rt 5 2)).mul (q (1 / 4))), true),
  ("sum of cos(2 k pi/17) = -1/2", sum (q (1 / 2) :: (List.range 8).map fun k ↦ cos (pi (2 * (k + 1) / 17))), true),
  ("tan(3 pi/11) + 4 sin(2 pi/11) = sqrt 11", sub ((tan (pi (3 / 11))).add
    ((q 4).mul (sin (pi (2 / 11))))) (rt 11 2), true),
  ("(e^2 - 1)/(e + 1) = e - 1", sub (div (sub (q 2).exp (q 1)) ((q 1).exp.add (q 1))) (sub (q 1).exp (q 1)), true),
  ("log(e^2 - 1) = log(e - 1) + log(e + 1)", sub (sub (q 2).exp (q 1)).log
    ((sub (q 1).exp (q 1)).log.add ((q 1).exp.add (q 1)).log), true),
  ("e^(log 2 log 3) = 3^(log 2)", sub ((lg 2).mul (lg 3)).exp ((lg 3).mul (lg 2)).exp, true),
  ("tanh(log 3) = 4/5", sub (lg 3).tanh (q (4 / 5)), true),
  ("arsinh(3/4) = log 2", sub (q (3 / 4)).arsinh (lg 2), true),
  ("arcsin(3/5) + arcsin(4/5) = pi/2", sub ((q (3 / 5)).arcsin.add (q (4 / 5)).arcsin) (pi (1 / 2)), true),
  ("checker: log(-8) = 3 log 2, 8^(1/3) = 2", (ck (.add (.log (.const (-8))) (.neg (.mul (.const 3) (.log (.const 2)))))).add
    (ck (.add (.root (.const 8) 3) (.const (-2)))), true),
  ("log(-e) = 1 + log(-1)", sub (q 1).exp.neg.log ((q 1).add (lg (-1))), true),
  ("checker: sin(pi/6) + artanh(1/2) = 1/2 + log(3)/2", (ck (.add (.fn .sin (.mul (.const (1 / 6)) .pi)) (.const (-1 / 2)))).add
    (ck (.add (.fn .artanh (.const (1 / 2))) (.mul (.const (-1 / 2)) (.log (.const 3))))), true),
  ("e + pi", (q 1).exp.add (pi 1), false),
  ("log 2 log 3 is not 1", sub ((lg 2).mul (lg 3)) (q 1), false),
  ("pi is not 355/113", sub (pi 1) (q (355 / 113)), false),
  ("e^(pi sqrt 163) is not an integer", sub ((pi 1).mul (rt 163 2)).exp (q 262537412640768744), false),
  ("exp(10^-30) is not 1", sub (q (1 / 10 ^ 30)).exp (q 1), false),
  ("sqrt 2 + 10^-40 is not sqrt 2", sub ((rt 2 2).add (q (1 / 10 ^ 40))) (rt 2 2), false)]

def main : IO UInt32 := do
  let mut bad := 0
  for (s, e, b) in tests do
    let t ← IO.monoMsNow
    let ok := e.isZero RTB.Schanuel.schanuel lllGuess == b &&
      if h : e.RootsOnly then e.isZeroRoots h == b else true
    let vq := CTower.zeroQ e
    let vi := CTower.zeroI e
    let va := CTower.zeroAuto e
    let vr := CTower.zeroRoots e
    let okT := vq != some (!b) && vi != some (!b) && va != some (!b) && vr != some (!b)
    unless ok && okT do bad := bad + 1
    IO.print (if ok && okT then "ok    " else "WRONG ")
    let t' ← IO.monoMsNow
    IO.println s!"{s}: {t' - t} ms; tower over Q {vq}, over Q(i) {vi}, auto {va}, roots {vr}"
  return bad

end ConstZeroTests

def main : IO UInt32 := ConstZeroTests.main
