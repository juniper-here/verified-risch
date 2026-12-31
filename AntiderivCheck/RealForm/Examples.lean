import AntiderivCheck.RealForm.Parts
import AntiderivCheck.RealForm.Exact

/-!
# Examples of the real-form stage

Each row gives a real integrand `f` and a complex antiderivative `A`. The `#guard` shows the real form the stage prints;
the theorem states its derivative near a point, checked by the Lean kernel (`decide +kernel`).
-/

namespace AntiderivCheck.RealForm.Examples

open Expr Topology

set_option linter.unusedSectionVars false
variable [ParVal]

/-- The printed form, or the reason there is none. -/
def shown (f : Expr) (A : CExpr) (c : Conv := {}) : String :=
  match realForm f A 12 c with
  | .ok r => if r.ok then toStr r.F c else "unchecked: " ++ toStr r.F c
  | .error e => "none: " ++ e

/-- The answer with its branch choices, or with bars and conditions in the real reading. -/
def printed (f : Expr) (A : CExpr) (c : Conv := {}) : String :=
  match realForm f A 12 c with
  | .ok r => r.print c
  | .error e => "none: " ++ e

/-- Complex constants and helpers for the inputs. -/
def i : CExpr := .I
def c (q : ℚ) : CExpr := .const q
def ix : CExpr := .mul .I .var
/-- `(A(i) - A(-i)) / 2i` from its two halves. -/
def im2 (p q : CExpr) : CExpr := .div (.sub p q) (.mul (c 2) i)

/-! ## Logs and arctangents -/

/-- `1 / (x² + x + 1)`. -/
def f₁ : Expr := div (const 1) (add (add (pow var 2) var) (const 1))
def A₁ : CExpr :=
  let r := CExpr.mul i (.root (c 3) 2)
  let u := CExpr.add (.mul (c 2) .var) (c 1)
  .div (.sub (.log (.sub u r)) (.log (.add u r))) r
def F₁ : Expr := mul (mul (const (2 / 3)) (root (const 3) 2))
  (fn .arctan (add (mul (mul (const (2 / 3)) (root (const 3) 2)) var) (mul (const (1 / 3)) (root (const 3) 2))))

/-- `(x⁴ - 3x² + 6) / (x⁶ - 5x⁴ + 5x² + 4)` (Bronstein, Symbolic Integration I, section 2.8). -/
def f₂ : Expr := div (add (add (pow var 4) (mul (const (-3)) (pow var 2))) (const 6))
  (add (add (add (pow var 6) (mul (const (-5)) (pow var 4))) (mul (const 5) (pow var 2))) (const 4))
def A₂ : CExpr :=
  let u := CExpr.sub (.pow .var 3) (.mul (c 3) .var)
  let v := CExpr.mul i (.sub (.pow .var 2) (c 2))
  .mul (.div i (c 2)) (.sub (.log (.add u v)) (.log (.sub u v)))

/-! ## Trigonometric output -/

/-- `eˣ sin x`. -/
def f₃ : Expr := mul (exp var) (fn .sin var)
def A₃ : CExpr :=
  let p := CExpr.add (c 1) i
  let m := CExpr.sub (c 1) i
  im2 (.div (.exp (.mul p .var)) p) (.div (.exp (.mul m .var)) m)

/-! ## What the stage prints -/

#guard shown f₁ A₁ = "2/3*sqrt(3)*arctan(1/3*sqrt(3)*(2*x + 1))"
#guard shown f₂ A₂ = "arctan(x) + arctan(x^3) + arctan(1/2*x*(x^4 - 3*x^2 + 1))"
#guard shown f₃ A₃ = "-1/2*exp(x)*(cos(x) - sin(x))"
-- a wrong answer is not accepted
#guard shown f₁ A₃ = "unchecked: -1/2*exp(x)*(cos(x) - sin(x))"

/-! ## Other conventions -/

/-- `1 / √(x² + 1)`, `1 / √(1 - x²)`, `1 / (x² - 1)`. -/
def f₁₂ : Expr := div (const 1) (root (add (pow var 2) (const 1)) 2)
def A₁₂ : CExpr := .complexify (fn .arsinh var)
def f₁₃ : Expr := div (const 1) (root (add (const 1) (neg (pow var 2))) 2)
def A₁₃ : CExpr := .complexify (fn .arcsin var)
def f₁₄ : Expr := div (const 1) (add (pow var 2) (const (-1)))
def A₁₄ : CExpr := .mul (c (1 / 2)) (.log (.div (.sub .var (c 1)) (.add .var (c 1))))

#guard shown f₂ A₂ { rioboo := false } = "-arctan((x^2 - 2)/(x*(x^2 - 3)))"
#guard shown f₁₂ A₁₂ = "arsinh(x)"
#guard shown f₁₂ A₁₂ { arsinh := false } = "log(x + sqrt(x^2 + 1))"
#guard shown f₁₃ A₁₃ = "arcsin(x)"
#guard shown f₁₃ A₁₃ { arcsin := false } = "arctan(x/sqrt(1 - x^2))"
#guard shown f₁₄ A₁₄ { real := true, short := false } = "-1/2*log|x + 1| + 1/2*log|x - 1|"

#guard shown f₁₄ A₁₄ = "-artanh(x)"
#guard shown f₁₄ A₁₄ { short := false } = "-1/2*log(x + 1) + 1/2*log(x - 1)"

/-- `1 / √(x² + x)` with the root in `A` split into `√x √(x + 1)`. -/
def f₁₅ : Expr := div (const 1) (root (add (pow var 2) var) 2)
def A₁₅ : CExpr := .mul (c 2) (.log (.add (.root .var 2) (.root (.add .var (c 1)) 2)))

#guard printed f₁₅ A₁₅ = "2*arsinh(sqrt(x))" ++
  "  branch choices: powers of products split at x"
#guard printed f₁₅ A₁₅ { real := true, arsinh := false } = "2*log|sqrt(x) + sqrt(x + 1)|  for x > 0"

/-! ## The shortest spelling -/

def tan (a : Expr) : Expr := div (fn .sin a) (fn .cos a)
def shortened (f F : Expr) : String := shown f (.complexify F)

-- `sec² x`, `sinh⁻² x`, `sin² x`, `(1 + x)¹¹`, `e²ˣ / (1 + e²ˣ)²`
#guard shortened (div (const 1) (pow (fn .cos var) 2)) (tan var) = "tan(x)"
#guard shortened (div (const 1) (pow (fn .sinh var) 2)) (neg (div (fn .cosh var) (fn .sinh var))) = "-coth(x)"
#guard shortened (pow (fn .sin var) 2) (mul (const (1 / 2)) (add var (neg (mul (fn .sin var) (fn .cos var))))) =
  "1/2*x - 1/4*sin(2*x)"
#guard shortened (pow (add (const 1) var) 11) (div (pow (add (const 1) var) 12) (const 12)) = "1/12*(x + 1)^12"
-- `sech x`: one arctangent without a singular point
#guard shortened (div (const 1) (fn .cosh var)) (mul (const 2) (fn .arctan (exp var))) = "arctan(sinh(x))"
-- `tan x`, `arccos x`
#guard shortened (tan var) (neg (log (fn .cos var))) = "-log(cos(x))"

/-- `x / √(1 - x) √(1 + x)`: the product of the roots is one root. -/
def f₁₆ : Expr := div var (mul (root (add (const 1) (neg var)) 2) (root (add (const 1) var) 2))
def F₁₆ : Expr := neg (mul (root (add (const 1) (neg var)) 2) (root (add (const 1) var) 2))
#guard printed f₁₆ (.complexify F₁₆) = "-sqrt(1 - x^2)  branch choices: powers of products split at x + 1"

/-- `1 / √(-1 - x²)`, real nowhere. -/
def f₁₇ : Expr := div (const 1) (root (add (const (-1)) (neg (pow var 2))) 2)
def A₁₇ : CExpr := .mul (.neg i) (.complexify (fn .arsinh var))
def printedC (f : Expr) (A : CExpr) : String :=
  match AnswerC.ofRealForm f A with
  | .ok r => r.print
  | .error e => "none: " ++ e
#guard printedC f₁₇ A₁₇ = "-i*arsinh(x)"
/-- `√(-1) (sin x tan x)′` -/
def f₁₈ : Expr := mul (root (const (-1)) 2) (mul (fn .sin var) (add (const 1) (div (const 1) (pow (fn .cos var) 2))))
#guard printedC f₁₈ (.mul i (.complexify (mul (fn .sin var) (tan var)))) = "i*sin(x)*tan(x)"
/-- `x / √(-1 - x²)` -/
def f₁₉ : Expr := div var (root (add (const (-1)) (neg (pow var 2))) 2)
#guard printedC f₁₉ (.complexify (neg (root (add (const (-1)) (neg (pow var 2))) 2))) = "-i*sqrt(x^2 + 1)"

-- `artanh` and `arctan` without a pole where the integrand has a value (`upright`): `1 / (n² - a²)`, `1 / (a² - n²)`, `1 / (x² + a²)`
def par₀ : Expr := fn (.par 0) (const 0)
def dist (n a : Expr) : Expr := add (pow n 2) (neg (pow a 2))
/-- `∫ 1 / (n² - a²)` for `n′ = 1`, as two logs. -/
def twoLogs (n a : Expr) : Expr := div (add (log (add n (neg a))) (neg (log (add n a)))) (mul (const 2) a)
#guard shown (div (const 1) (dist var par₀)) (.complexify (twoLogs var par₀)) = "-1/a0*artanh(x/a0)"
#guard shown (div (const 1) (neg (dist var par₀))) (.complexify (neg (twoLogs var par₀))) = "1/a0*artanh(x/a0)"
#guard shown (div (const 1) (dist (add var (const 1)) par₀)) (.complexify (twoLogs (add var (const 1)) par₀)) = "-1/a0*artanh((x + 1)/a0)"
#guard shown (div (const 1) (dist var (const 2))) (.complexify (twoLogs var (const 2))) = "-1/2*artanh(1/2*x)"
#guard shown (div (const 1) (dist (add var (const 1)) (root (const 2) 2))) (.complexify (twoLogs (add var (const 1)) (root (const 2) 2))) = "-1/2*sqrt(2)*artanh(1/2*sqrt(2)*(x + 1))"
#guard shown (div (const 1) (add (pow var 2) (pow par₀ 2))) (.complexify (neg (div (fn .arctan (div par₀ var)) par₀))) = "1/a0*arctan(x/a0)"

-- the signs of logs that are multiplied by a function: `log (-x)`, `(log (x + 1) - log (x - 1)) / 2 = artanh (1 / x)`
#guard shortened (log (neg var)) (add (mul var (log (neg var))) (neg var)) = "x*log(-x) - x"
#guard shortened (log (add (const (-1)) (neg var))) (add (mul (add var (const 1)) (log (add (const (-1)) (neg var)))) (neg var)) =
  "-x + (x + 1)*log(-x - 1)"
def arcoth : Expr := mul (const (1 / 2)) (add (log (add var (const 1))) (neg (log (add var (const (-1))))))
#guard shortened arcoth (add (mul var arcoth) (mul (const (1 / 2)) (log (add (pow var 2) (const (-1)))))) =
  "x*artanh(1/x) + 1/2*log(x^2 - 1)"

/-- Is `F` an answer for `f` in the reading `log |·|`, and in the symbolic one? -/
def readings (f F : Expr) : Bool × Bool :=
  let g := planEq [] (D F) f
  if h : checkWith g F f 12 = true ∧ g.pos = [] then
    match Answer.mk? samplePts F [] [] fun _ hP _ hF hf => hasDerivAt_of_checkWith h.1 (h.2 ▸ hP : ∀ e ∈ g.pos, _) hF hf with
    | some a => (true, (AnswerC.ofAnswer? f false a).isSome)
    | none => (false, false)
  else (false, false)
/-- An answer `F` again, in the shortest spelling. -/
def short (F : Expr) : String := printed (D F) (.complexify F)
def u₇ : Expr := add (mul (const 3) var) (const 2)
#guard short (mul (add (mul (const 144) (pow var 2)) (add (mul (const 384) var) (const (-33)))) (pow (add (mul (const 4) var) (const 11)) 2)) = "3*(12*x - 1)*(4*x + 11)^3"
#guard short (pow (add (mul (const 48) (pow var 2)) (add (mul (const 128) var) (const (-11)))) 3) = "(48*x^2 + 128*x - 11)^3"
#guard short (add (mul (const (1 / 21)) (pow u₇ 7)) (add (mul (const (1 / 42)) (pow u₇ 14)) (mul (const (1 / 63)) (pow u₇ 21)))) = "1/63*(3*x + 2)^21 + 1/42*(3*x + 2)^14 + 1/21*(3*x + 2)^7"
#guard short (div (pow (add var (const 1)) 12) (pow var 12)) = "(x + 1)^12/x^12"
#guard short (add (div (const 7) (pow u₇ 5)) (div (const 3) (pow u₇ 2))) = "3/(3*x + 2)^2 + 7/(3*x + 2)^5"
#guard short (pow (add (log (fn .sin var)) (neg (log (fn .cos var)))) 2) = "log(tan(x))^2"
#guard short (add (mul var (root var 2)) (add (mul (const 3) var) (mul (const 3) (root var 2)))) = "(sqrt(x) + 1)^3"
#guard short (add (pow (div (fn .cos var) (fn .sin var)) 5) (pow (div (fn .cos var) (fn .sin var)) 9)) = "cot(x)^5 + cot(x)^9"
-- `log (-x)`; `arcoth x`; `1 / x`, where `log (-x)` and `log x` differ by a constant; `e^arcoth x √(1 - x)`, where a factor `i` is missing
#guard readings (log (neg var)) (add (mul var (log (neg var))) (neg var)) = (true, true)
#guard readings (log (neg var)) (add (mul var (log var)) (neg var)) = (true, false)
def xar (u : Expr) : Expr := add (mul var (fn .artanh u)) (mul (const (1 / 2)) (log (add (pow var 2) (const (-1)))))
#guard readings arcoth (xar (div (const 1) var)) = (true, true)
#guard readings arcoth (xar var) = (true, false)
#guard readings (div (const 1) var) (log (neg var)) = (true, true)
#guard readings (div (const 1) var) (log var) = (true, true)
def f₂₀ : Expr := mul (exp arcoth) (root (add (const 1) (neg var)) 2)
#guard printedC f₂₀ (.complexify (mul (mul (const (2 / 3)) (exp arcoth)) (mul (root (add (const 1) (neg var)) 2) (add (const 1) var)))) =
  "2/3*i*(x + 1)^(3/2)  branch choices: powers of products split at x + 1, x - 1"

/-! ## Exact intervals

Real printing: `true` says that `F′ = f` is proved at every real point where `f` is defined (`Answer.hasDerivAt_of_exact`). -/

def rp (s : String) : Expr := (ofRPN ((s.splitOn " ").filter (· ≠ ""))).getD var
def exactOf (f F : String) : Option (Bool × String) :=
  (Answer.ofExact (rp f) (.complexify (rp F)) 12 {} [rp F]).map fun r => (r.2, Answer.printExact r)

-- `2 / √3 arctan (tan (x / 2) / √3)` jumps at odd multiples of `π`
#guard exactOf "1 2 x cos add div" "2 3 root 2 div x 2 div sin x 2 div cos div 3 root 2 div arctan mul" =
  some (true, "1/3*sqrt(3)*(x - 2*arctan(sin(x)/(cos(x) + sqrt(3) + 2)))")
#guard exactOf "1 x sin pow 2 1 add div" "2 root 2 x sin x cos div mul arctan 2 root 2 div" =
  some (true, "1/2*sqrt(2)*(x - arctan(sin(2*x)/(cos(2*x) - 2*sqrt(2) - 3)))")
-- the same for `artanh (tan (x / 2) / √5)`: the argument is `± 1` only where `2 + 3 cos x = 0`; and `cot x / √2`
#guard exactOf "1 2 3 x cos mul add div" "5 root 2 5 div 1 x 1/2 mul sin x 1/2 mul cos div 5 root 2 div add log mul 5 root 2 5 div 1 x 1/2 mul sin x 1/2 mul cos div 5 root 2 div neg add log mul neg add" =
  some (true, "1/5*sqrt(5)*artanh(sqrt(5)*sin(x)/(2*cos(x) + 3))")
#guard exactOf "1 2 3 x cos pow 2 mul neg add div" "x cos 2 root 2 x sin mul neg add log 2 2 root 2 mul div x cos 2 root 2 x sin mul add log 2 2 root 2 mul div neg add" =
  some (true, "1/4*sqrt(2)*artanh(2*sqrt(2)*sin(2*x)/(cos(2*x) - 3))")
-- `artanh (sec x / √2)` has a pole at the zeros of `cos x`, `artanh (√2 cos x)` has none
#guard exactOf "x sin 2 x mul cos div" "-1 2 2 root 2 mul div 2 root 2 x cos mul 1 neg add log 2 root 2 x cos mul 1 add log neg add mul" =
  some (true, "1/2*sqrt(2)*artanh(sqrt(2)*cos(x))")
/-- With one `artanh` for the two logs in `F` (`is_oneArtanh`). -/
def oneOf (f F : Expr) : Option (Bool × String) := (settings f F 12 []).bind fun g =>
  ((Answer.mk? samplePts F g.1.pos [] fun _ hP _ hF hf => hasDerivAt_of_checkWith g.2.1 hP hF hf).bind Answer.oneArtanh?).map fun a => (a.exact, a.print)
-- `artanh ((7 x + 1) / (9 x + 1))` has a pole at `-1/9`, and so has the other way round at `-1/7`
#guard oneOf (rp "-1 x 8 x mul 1 add mul div") (rp "9 x mul 1 add 7 x mul 1 add add log 9 x mul 1 add 7 x mul 1 add neg add log neg add") =
  some (true, "2*artanh(16*x + 1)")
#guard exactOf "1 3 x mul 2 add 5 x mul 1 add mul div" "2 7 div 2 x mul -1 add 8 x mul 3 add div artanh mul" = some (true, "-2/7*artanh(30/7*x + 13/7)")
-- the short form where the sum of the two arguments, `2 (x + 1)`, is seen to be positive
#guard oneOf (rp "2 root 2 1 x neg add mul x root 2 x pow 2 1 add mul div") (rp "x 1 add 2 root 2 x root 2 mul add log x 1 add 2 root 2 x root 2 mul neg add log neg add") =
  some (true, "2*artanh(sqrt(2)*sqrt(x)/(x + 1))")
-- no constant factor makes `x² - 2 + q x` a number
#guard oneOf (rp "x pow 2 2 add 2 x mul x pow 2 -2 add mul div") (rp "1/2 x pow 2 x add -2 add x pow 2 x neg add -2 add add log x pow 2 x add -2 add x pow 2 x neg add -2 add neg add log neg add mul") =
  some (true, "1/2*artanh(2*(x^2 + x - 2)*(x^2 - x - 2)/((x^2 + x - 2)^2 + (x^2 - x - 2)^2))")
-- `6 x + 5 = 0` only where `3 x² + 5 x + 2 < 0`
#guard exactOf "3 x pow 2 mul 5 x mul add 2 add root 2" "1/12 6 x mul 5 add mul 3 x pow 2 mul 5 x mul add 2 add root 2 mul 1/72 3 root 2 mul 2 3 root 2 mul 3 x pow 2 mul 5 x mul add 2 add root 2 mul 6 x mul 5 add div artanh mul neg add" =
  some (true, "1/12*(6*x + 5)*sqrt(3*x^2 + 5*x + 2) - 1/72*sqrt(3)*artanh(2*sqrt(3)*sqrt(3*x^2 + 5*x + 2)/(6*x + 5))")
-- a single log stays: the form without `tan (x / 2)` needs an `artanh` of a longer argument
#guard exactOf "1 3 3 x cos mul add 4 x sin mul add div" "1/4 4 x 1/2 mul sin x 1/2 mul cos div mul 3 add log mul" =
  some (true, "1/4*log|4*tan(1/2*x) + 3|")
#guard exactOf "1 x mul x -1 add root 2 mul 1 x div mul" "2 3 div x -1 add root 2 pow 3 mul" = some (true, "2/3*(x - 1)^(3/2)")
#guard exactOf "1 x 1 x pow 2 neg add root 2 mul div" "1 x pow 2 neg add root 2 artanh neg" = some (true, "-artanh(sqrt(1 - x^2))")
-- `exp (log |x| / 2)` is defined for `x < 0` too, where the short form is not
#guard exactOf "x log 2 div exp" "2 3 div x log 3 mul 2 div exp mul" = some (false, "2/3*x^(3/2)  for x > 0")

-- of `artanh (x / 2)` and `artanh (2 / x)`, the one without a pole
#guard printed (rp "1 x pow 2 4 neg add div") (.complexify (rp "1/4 x 2 neg add log mul 1/4 x 2 add log mul neg add")) = "-1/2*artanh(1/2*x)"
-- `arctan w` and `arccot w` with opposite coefficients are one `arctan`
#guard printed (rp "1 2 3 x pow 2 mul add root 4 4 3 x pow 2 mul add mul div")
  (.complexify (rp "2 2 root 4 pow 3 mul 2 2 root 4 mul 2 3 x pow 2 mul add root 2 mul add 2 3 root 2 mul x mul 2 3 x pow 2 mul add root 4 mul div arctan 2 2 root 4 pow 3 mul 3 root 2 mul div neg 1/2 1 2 2 root 4 pow 3 mul 2 2 root 4 mul 2 3 x pow 2 mul add root 2 mul neg add 2 3 root 2 mul x mul 2 3 x pow 2 mul add root 4 mul div add log 1 2 2 root 4 pow 3 mul 2 2 root 4 mul 2 3 x pow 2 mul add root 2 mul neg add 2 3 root 2 mul x mul 2 3 x pow 2 mul add root 4 mul div neg add log neg add mul 2 2 root 4 pow 3 mul 3 root 2 mul div neg add")) =
  "1/6*sqrt(3)/2^(3/4)*arctan(sqrt(3)*x*(3*x^2 + 2)^(1/4)/(2^(1/4)*(sqrt(3*x^2 + 2) + 2^(1/2)))) + " ++
  "1/6*sqrt(3)/2^(3/4)*artanh(sqrt(3)*x*(3*x^2 + 2)^(1/4)/(2^(1/4)*(sqrt(3*x^2 + 2) - 2^(1/2))))"

/-! ## Both sides of a branch point

Roots that depend on each other. The first form is right at every real `x ≠ 0`; it is the answer with `exact`, the shorter one is the default. -/

def sx : Expr := root var 2
def sy : Expr := root (neg var) 2
def I : Expr := root (const (-1)) 2
def sides (f F : Expr) : String × String :=
  let p (c : Conv) : String := match AnswerC.ofRealForm f (.complexify F) 12 c with
    | .ok r => r.print ++ if r.every then "" else "  one side"
    | .error e => "none: " ++ e
  (p { exact := true }, p {})
#guard sides (mul sx sy) (div (mul var (mul sx sy)) (const 2)) =
  ("1/2*x^(3/2)*sqrt(-x)", "1/2*i*x^2  branch choices: powers of products split at x  one side")
#guard (sides (div (add sy (neg (mul I sx))) var) (add (mul (const 2) sy) (neg (mul (const 2) (mul I sx))))).1 = "-2*i*sqrt(x) + 2*sqrt(-x)"
#guard sides (root (pow var 2) 2) (div (mul var (root (pow var 2) 2)) (const 2)) =
  ("1/2*x*sqrt(x^2)", "1/2*x^2  branch choices: powers of products split at x  one side")
#guard sides (mul sx (root (div (const 1) var) 2)) (mul var (mul sx (root (div (const 1) var) 2))) =
  ("x^(3/2)*sqrt(1/x)", "x  branch choices: powers of products split at x  one side")
#guard sides (root (mul (const 2) var) 2) (div (mul (mul (const 2) var) (root (mul (const 2) var) 2)) (const 3)) =
  ("2/3*sqrt(2)*x^(3/2)", "2/3*sqrt(2)*x^(3/2)")
-- `1 / (√(1 - x) √(1 + x))` and `1 / (√(x - 1) √(x + 1))`: here `√(x² - 1)` would have the wrong sign for `x < -1`
#guard (sides (div (const 1) (mul (root (add (const 1) (neg var)) 2) (root (add (const 1) var) 2))) (fn .arcsin var)).1 = "arcsin(x)"
#guard (sides (div (const 1) (mul (root (add var (const (-1))) 2) (root (add var (const 1)) 2)))
  (log (add var (mul (root (add var (const (-1))) 2) (root (add var (const 1)) 2))))).1 = "log(x + sqrt(x + 1)*sqrt(x - 1))"

-- all branch points together cut the line: `k` points into `k + 1` intervals, with one point in each; `√(x² + 1)` has none
#guard intervals (signArgs (mul (root (add var (const 1)) 2) sy)) = [-2, -1 / 2, 1]
#guard intervals (signArgs (mul (root (add var (const (-1 / 3))) 2) (root (add var (const (-2 / 5))) 2))) = [-1, 3 / 8, 1]
#guard intervals (signArgs (root (add (pow var 2) (const 1)) 2)) = [1]
#guard intervals (signArgs (root (pow var 2) 2)) = [-1, 1]
-- `√(x + 1) √(-x) = √(-x - x²)` on all three intervals; `√(x - 1/3) √(x - 2/5)` has the other sign left of both points
def shifted (a b : Expr) : Expr := mul (root a 2) (root b 2)
def dlog (F : Expr) : String × String := sides (D F) F
#guard dlog (shifted (add var (const 1)) (neg var)) = ("sqrt(-x^2 - x)", "sqrt(-x^2 - x)")
-- and this is proved on each of the three
#guard (AnswerC.ofRealForm (D (shifted (add var (const 1)) (neg var))) (.complexify (shifted (add var (const 1)) (neg var)))).toOption.map
  (fun r => (r.every, r.proved)) = some (true, true)
#guard [-1, 3 / 8, 1].map (agree (D (shifted (add var (const (-1 / 3))) (add var (const (-2 / 5)))))
  (root (mul (add var (const (-1 / 3))) (add var (const (-2 / 5)))) 2) false) = [some false, some true, some true]
#guard dlog (shifted (add var (const (-1 / 3))) (add var (const (-2 / 5)))) = ("1/15*sqrt(15)*sqrt(3*x - 1)*sqrt(5*x - 2)",
  "1/15*sqrt(15)*sqrt(15*x^2 - 11*x + 2)  branch choices: powers of products split at 3*x - 1  one side")
-- `√(x² + 1)` adds no branch point and no choice
#guard dlog (mul (shifted (add var (const (-1 / 3))) (add var (const (-2 / 5)))) (root (add (pow var 2) (const 1)) 2)) =
  ("1/15*sqrt(15)*sqrt(3*x - 1)*sqrt(5*x - 2)*sqrt(x^2 + 1)",
  "1/15*sqrt(15)*sqrt(15*x^4 - 11*x^3 + 17*x^2 - 11*x + 2)  branch choices: powers of products split at 3*x - 1  one side")

/-! ## Real part + i · imaginary part -/

def parts (F : Expr) (x : ℚ) : String := ((Parts.of? (D F) F x).map Parts.print).getD "none"
def lnx : Expr := log (neg var)
#guard [1, -1].map (parts lnx) = ["log(x)  (near x = 1, imaginary part constant)", "log(-x)  (near x = -1, imaginary part constant)"]
#guard [1, -1].map (parts (add lnx (neg (mul I pi)))) = [1, -1].map (parts lnx)
#guard [1, -1].map (parts sy) = ["i*sqrt(x)  (near x = 1, real part constant)", "sqrt(-x)  (near x = -1, imaginary part constant)"]
#guard [2, 1 / 2].map (parts arcoth) =
  ["artanh(1/x)  (near x = 2, imaginary part constant)", "artanh(x)  (near x = 1/2, imaginary part constant)"]
#guard [1, -1].map (parts (mul var (pow lnx 2))) =
  ["x*(log(x)^2 - pi^2) + 2*i*pi*x*log(x)  (near x = 1)", "x*log(-x)^2  (near x = -1, imaginary part constant)"]
#guard parts (exp (mul I var)) 1 = "cos(x) + i*sin(x)  (near x = 1)"
#guard parts (log (add var (neg I))) 1 = "1/2*log(x^2 + 1) + i*arctan(x)  (near x = 1)"
#guard parts (mul (div (const 1) (mul (const 2) I)) (add (log (add var (neg I))) (neg (log (add var I))))) 1 =
  "arctan(x)  (near x = 1, imaginary part constant)"

/-! ## Theorems -/

def F₂ : Expr := add (add (fn .arctan var) (fn .arctan (pow var 3)))
  (fn .arctan (add (add (mul (const (1 / 2)) (pow var 5)) (mul (const (-3 / 2)) (pow var 3))) (mul (const (1 / 2)) var)))
def F₃ : Expr := mul (mul (const (-1 / 2)) (exp var)) (add (fn .cos var) (mul (const (-1)) (fn .sin var)))

theorem ex₁ : ∀ᶠ y in 𝓝 (((1 : ℚ)) : ℝ), HasDerivAt (fun z => eval F₁ z) (eval f₁ y) y :=
  hasDerivAt_near (fuel := 12) (by decide +kernel) (by decide +kernel)
/-- Rioboo's form has no new singular point: the derivative is `f₂` at every real point where `f₂` is defined. -/
theorem ex₂ {x : ℝ} (h : Good f₂ x) : HasDerivAt (fun z => eval F₂ z) (eval f₂ x) x :=
  hasDerivAt_of_check (fuel := 12) (by decide +kernel) (by simp [F₂, Good, Fn.Dom]) h
theorem ex₃ : ∀ᶠ y in 𝓝 (((1 : ℚ)) : ℝ), HasDerivAt (fun z => eval F₃ z) (eval f₃ y) y :=
  hasDerivAt_near (fuel := 12) (by decide +kernel) (by decide +kernel)

/-- `x log (-x) - x` for `log (-x)`, at every `x > 0`, where `log (-x) = log x + iπ`. -/
def F₂₁ : Expr := add (mul var (log (neg var))) (neg var)
theorem ex₁₁ {x : ℝ} (hx : 0 < x) : HasDerivAt (fun z : ℝ => evalC F₂₁ z) (evalC (log (neg var)) x) x := by
  have h := AnswerC.holds_of (f := log (neg var)) (F := F₂₁) (im := false) (s := (· == neg var)) (y := x) rfl rfl
    (.ofCheck (g := {}) (fuel := 12) (lim := 0) (by decide +kernel)) (.ofCheck (g := {}) (fuel := 12) (lim := 0) (by decide +kernel))
    ⟨by simp [PosOK, ReIm.log, signed, Good, eval, hx, minus, AnswerC.RealCheck.ofCheck], by
      simp [Good, eval, hx.ne', ReIm.log, logTurn, minus, plus, times, mulP, AnswerC.RealCheck.ofCheck]⟩
  simpa [unit] using h

-- wrong sign, wrong scale, wrong function
example : check (fn .arctan (neg var)) (div (const 1) (add (pow var 2) (const 1))) 12 = false := by decide +kernel
example : check (mul (const 2) F₁) f₁ 12 = false := by decide +kernel
example : check (fn .sin var) f₃ 12 = false := by decide +kernel

end AntiderivCheck.RealForm.Examples
