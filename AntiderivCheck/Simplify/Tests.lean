import AntiderivCheck.Simplify.Run

/-!
# Tests of the simplification settings

`lake env lean --run AntiderivCheck/Simplify/Tests.lean` runs good, wrong, failing and hanging suggesters, most of them shell
scripts, and compares the answers and the time taken. With the argument `fricas` it also runs FriCAS itself.
-/

open AntiderivCheck AntiderivCheck.Simplify Expr RealForm

namespace AntiderivCheck.Simplify.Tests

/-- `1 / (x² - 1)` with an answer that can be made shorter: two logs with an argument twice as large as needed, and
a constant. -/
def f : Expr := div (const 1) (add (pow var 2) (const (-1)))
def F : Expr :=
  add (add (mul (const (1 / 2)) (log (mul (const 2) (add var (const (-1))))))
    (mul (const (-1 / 2)) (log (mul (const 2) (add var (const 1))))))
    (exp (const 1))

def start : Option (Answer f) :=
  if h : checkWith (plan [] F f false) F f 12 = true then
    Answer.mk? samplePts F (plan [] F f false).pos [] fun _ hP _ hF hf => hasDerivAt_of_checkWith h hP hF hf
  else none

def sh (script : String) (c : Setting) : Suggester := fun _ => return answers (← runProgram "sh" #["-c", script] "input\n" (c.ms * 9 / 10))

def text : String := toStr F

/-- Name, setting, suggester, expected answer. -/
def cases : List (String × Setting × (Setting → Suggester) × String) :=
  let t : Setting := { ms := 500 }
  let w : Setting := { t with term := false, whole := true }
  let both : Setting := { t with whole := true }
  [("good, per term", t, fun _ e => pure [match e with
      | mul c (log (mul _ a)) => mul c (log a)
      | _ => const 0], "1/2*log(x - 1) - 1/2*log(x + 1)"),
    ("good, entire", w, sh "read line; echo '@@log((x-1)/(x+1))/2;;'", "1/2*log((x - 1)/(x + 1))"),
    ("good after bad ones", w, sh "echo '@@x;;@@polylog(2,x);;@@-atanh(x);;'", "-artanh(x)"),
    ("both", both, sh "echo '@@log((x-1)/(x+1))/2;;'", "1/2*log((x - 1)/(x + 1))"),
    ("wrong", both, sh "echo '@@x;;@@log(x);;@@-1;;'", "1/2*log(2*(x - 1)) - 1/2*log(2*(x + 1)) - 1"),
    ("holds at no real point", w, sh "echo '@@log(0);;@@atanh(x^2+2);;@@(-1)^(1/2);;'", text),
    ("numbers too large", w, sh "echo '@@2^99999999999999;;@@x^(1/99999999999);;@@((2^999)^999)^999;;'", text),
    ("wrong sign", w, sh "echo '@@atanh(x);;'", text),
    ("outside the class", w, sh "echo '@@polylog(2,x);;@@abs(x);;@@%i*x;;@@hypergeometricF(1,2,x);;'", text),
    ("not an expression", w, sh "echo '@@)(*;;@@1/0;;@@;;;;@@@@'; head -c 3000 /dev/zero", text),
    ("no program", w, fun c _ => return answers (← runProgram "no-such-program" #[] "" c.ms), text),
    ("fails at once", w, sh "exec 0<&-; exit 3", text),
    ("fails after a good answer", w, sh "echo '@@-atanh(x);;'; kill -SEGV $$", "-artanh(x)"),
    ("hangs", w, sh "sleep 1000", text),
    ("hangs after a good answer", w, sh "echo '@@-atanh(x);;'; sleep 1000", "-artanh(x)"),
    ("hangs and ignores signals", w, sh "trap '' TERM INT HUP; while :; do sleep 1; done", text),
    ("endless output", w, sh "yes '@@x'", text),
    ("leaves a process behind", w, sh "setsid sleep 3 & exit 0", text),
    ("hangs in the suggester itself", w, fun _ _ => do IO.sleep 2500; pure [neg (fn .artanh var)], text)]

def run (start : Answer f) (name : String) (c : Setting) (sug : Setting → Suggester) (want : String) : IO Bool := do
  let t ← IO.monoMsNow
  let a ← simplify c (sug c) start
  let t := (← IO.monoMsNow) - t
  let got := toStr a.F
  -- at most one question and one check for each of the three summands and the whole, and a margin for a busy machine
  let ok := got = want && t ≤ 2 * c.ms * ((if c.term then 3 else 0) + if c.whole then 1 else 0) + 500
  IO.println s!"{if ok then "ok  " else "FAIL"} {name}: {got}  ({t} ms)"
  pure ok

end AntiderivCheck.Simplify.Tests

open Tests in
def main (args : List String) : IO UInt32 := do
  let mut ok := true
  let some start := start | throw (IO.userError "no answer to start from")
  -- from the stage to the simplification
  let A : CExpr := .mul (.const (1 / 2)) (.sub (.log (.sub .var (.const 1))) (.log (.add .var (.const 1))))
  let .ok stage := Answer.ofRealForm f A | throw (IO.userError "no real form")
  ok := (← run stage "from the stage" { ms := 500, term := false, whole := true } (sh "echo '@@-atanh(x);;'" ·) "-artanh(x)") && ok
  for (name, c, sug, want) in cases do ok := (← run start name c sug want) && ok
  -- `x log x - x` for `log (-x)` passes in the reading `log |·|` only
  let w : Setting := { ms := 500, term := false, whole := true }
  let .ok r := AnswerC.ofRealForm (log (neg var)) (.sub (.mul .var (.log (.neg .var))) .var) | throw (IO.userError "no real form")
  let bad := sh "echo '@@x*log(x)-x;;'" w
  let some ⟨_, a⟩ := r.real | throw (IO.userError "no real form")
  let got := (toStr (← simplify w bad a).F, toStr (← simplifyC w bad r).F)
  let good := got = ("x*log(x) - x", "x*log(-x) - x")
  IO.println s!"{if good then "ok  " else "FAIL"} sign in a log: {got.1} against {got.2}"
  ok := good && ok
  -- `√(x⁴ + x²) / x = √(x² + 1)` for `x > 0` only
  let E : Expr := div (root (add (pow var 4) (pow var 2)) 2) var
  let some (e, true) := Answer.ofExact (D E) (.complexify E) | throw (IO.userError "no real form")
  let half := sh "echo '@@(x^2+1)^(1/2);;'" w
  let got := (toStr (← simplify w half e).F, toStr (← simplify { w with exact := true } half e).F)
  let good := got = ("sqrt(x^2 + 1)", "sqrt(x^4 + x^2)/x")
  IO.println s!"{if good then "ok  " else "FAIL"} right on one side only: {got.1} against {got.2}"
  ok := good && ok
  if args.contains "fricas" then
    ok := (← run start "FriCAS, per term" {} (fricas ·) "1/2*log(2*x - 2) - 1/2*log(2*x + 2) + exp(1)") && ok
    ok := (← run start "FriCAS, entire" { term := false, whole := true } (fricas ·) "1/2*log((x - 1)/(x + 1)) + exp(1)") && ok
  (← IO.getStdout).flush
  -- tasks that are still waiting for a hanging suggester are not waited for
  IO.Process.exit (if ok then 0 else 1)
