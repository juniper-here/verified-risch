import AntiderivCheck.RealForm.Stage

/-!
# Expressions to and from FriCAS (untrusted)

`toFricas` prints an expression as FriCAS input. `ofFricas` reads the text of FriCAS's `unparse (e :: InputForm)`. It gives
`none` for anything outside the class of answers: a polylogarithm, a hypergeometric function, `abs`, `sign`, `%i`, `rootOf`, an
unknown name. Nothing is proved about either function; what they produce is only a suggestion.
-/

namespace AntiderivCheck.Simplify

open Expr RealForm

/-! ## Printing -/

def fnNames : List (Fn × String) :=
  [(.sin, "sin"), (.cos, "cos"), (.sinh, "sinh"), (.cosh, "cosh"), (.arctan, "atan"), (.arcsin, "asin"), (.arsinh, "asinh"),
    (.artanh, "atanh")]

def toFricas : Expr → String
  | const c => s!"({c.num}/{c.den})"
  | var => "x"
  | pi => "%pi"
  | add a b => s!"({toFricas a}+{toFricas b})"
  | mul a b => s!"({toFricas a}*{toFricas b})"
  | neg a => s!"(-{toFricas a})"
  | div a b => s!"({toFricas a}/{toFricas b})"
  | pow a n => s!"({toFricas a}^{n})"
  | root a q => s!"({toFricas a}^(1/{q}))"
  | exp a => s!"exp({toFricas a})"
  | log a => s!"log({toFricas a})"
  | fn f a => s!"{(fnNames.lookup f).getD "?"}({toFricas a})"

/-! ## Reading -/

/-- Bounds for exponents, root indices and digits, so that reading and checking stay cheap. -/
def maxExp : ℕ := 1000
def maxDigits : ℕ := 5000


inductive Tok where
  | num (n : ℕ)
  | name (s : String)
  | sym (c : Char)
  deriving DecidableEq, Repr

/-- Split into numbers, names and symbols; blanks are skipped. -/
def lex (l : List Char) : List Tok :=
  (l.foldr (fun c acc => match acc with
    | (.inl cs) :: r => if c.isAlphanum || c = '%' || c = '_' then .inl (c :: cs) :: r else
        if c.isWhitespace then .inr ' ' :: acc else .inr c :: acc
    | r => if c.isAlphanum || c = '%' || c = '_' then .inl [c] :: r else
        if c.isWhitespace then .inr ' ' :: r else .inr c :: r) ([] : List (List Char ⊕ Char))).filterMap fun t => match t with
    | .inl cs => if maxDigits < cs.length then some (.name "too long") else match (String.ofList cs).toNat? with
      | some n => some (.num n)
      | none => some (.name (String.ofList cs))
    | .inr ' ' => none
    | .inr c => some (.sym c)

def mkNeg : Expr → Expr
  | const c => const (-c)
  | mul (const c) a => mul (const (-c)) a
  | a => mul (const (-1)) a

def mkMul : Expr → Expr → Expr
  | const a, const b => const (a * b)
  | const a, mul (const b) e | mul (const b) e, const a => if a * b = 1 then e else mul (const (a * b)) e
  | const a, b | b, const a => if a = 1 then b else mul (const a) b
  | a, b => mul a b

def mkDiv : Expr → Expr → Option Expr
  | a, const b => if b = 0 then none else some (mkMul (const (1 / b)) a)
  | a, b => some (div a b)

def mkPow (a b : Expr) : Option Expr :=
  let int (a : Expr) (n : ℤ) : Option Expr := match a with
    | const c =>
      if c = 0 ∧ n < 0 ∨ 4 * maxDigits < (c.num.natAbs.log2 + c.den.log2) * n.natAbs then none else some (const (c ^ n))
    | a => some (if n = 1 then a else if 0 ≤ n then pow a n.toNat else div (const 1) (if n = -1 then a else pow a n.natAbs))
  match b with
  | const r =>
    if maxExp < r.num.natAbs ∨ maxExp < r.den then none else if r.den = 1 then int a r.num else int (root a r.den) r.num
  | b => some (match a with
    | exp a => exp (mkMul b a)
    | a => exp (mkMul b (log a)))

/-- Functions of the class that `Expr` writes with others. -/
def mkFn (f : String) (a : Expr) : Option Expr :=
  let inv (e : Expr) := div (const 1) e
  let half := const (1 / 2)
  match fnNames.find? (·.2 = f) with
  | some (g, _) => some (fn g a)
  | none => match f with
    | "exp" => some (exp a)
    | "log" => some (log a)
    | "sqrt" => some (root a 2)
    | "tan" => some (div (fn .sin a) (fn .cos a))
    | "cot" => some (div (fn .cos a) (fn .sin a))
    | "sec" => some (inv (fn .cos a))
    | "csc" => some (inv (fn .sin a))
    | "tanh" => some (div (fn .sinh a) (fn .cosh a))
    | "coth" => some (div (fn .cosh a) (fn .sinh a))
    | "sech" => some (inv (fn .cosh a))
    | "csch" => some (inv (fn .sinh a))
    | "acos" => some (neg (fn .arcsin a))
    | "acot" => some (neg (fn .arctan a))
    | "acosh" => some (log (add a (root (add (pow a 2) (const (-1))) 2)))
    | "acoth" => some (mul half (add (log (add a (const 1))) (neg (log (add a (const (-1)))))))
    | _ => none

/-- `parse n p`: an expression whose operators bind at least as tightly as `p` (`0` sum, `1` product, `2` power). `n` bounds
the depth. -/
def parse : ℕ → ℕ → List Tok → Option (Expr × List Tok)
  | 0, _, _ => none
  | n + 1, p, ts => do
    let (a, ts) ← match ts with
      | .num k :: ts => some (const k, ts)
      | .sym '-' :: ts => (parse n 1 ts).map fun r => (mkNeg r.1, r.2)
      | .sym '(' :: ts => close (← parse n 0 ts)
      | .name "x" :: ts => some (var, ts)
      | .name "%pi" :: ts => some (pi, ts)
      | .name "%e" :: ts => some (exp (const 1), ts)
      | .name "pi" :: .sym '(' :: .sym ')' :: ts => some (pi, ts)
      | .name f :: .sym '(' :: ts => do
        let (a, ts) ← close (← parse n 0 ts)
        pure (← mkFn f a, ts)
      | _ => none
    ops n p a ts
where
  close : Expr × List Tok → Option (Expr × List Tok)
    | (a, .sym ')' :: ts) => some (a, ts)
    | _ => none
  /-- Left-associative operators after `a`. -/
  ops : ℕ → ℕ → Expr → List Tok → Option (Expr × List Tok)
    | 0, _, _, _ => none
    | n + 1, p, a, .sym c :: ts =>
      if c = '+' ∧ p = 0 then do let (b, ts) ← parse n 1 ts; ops n p (add a b) ts
      else if c = '-' ∧ p = 0 then do let (b, ts) ← parse n 1 ts; ops n p (add a (mkNeg b)) ts
      else if c = '*' ∧ p ≤ 1 then do let (b, ts) ← parse n 2 ts; ops n p (mkMul a b) ts
      else if c = '/' ∧ p ≤ 1 then do let (b, ts) ← parse n 2 ts; ops n p (← mkDiv a b) ts
      else if c = '^' then do let (b, ts) ← parse n 3 ts; ops n p (← mkPow a b) ts
      else some (a, .sym c :: ts)
    | _ + 1, _, a, ts => some (a, ts)

def ofFricas (s : String) : Option Expr :=
  let ts := lex s.toList
  match parse (2 * ts.length + 2) 0 ts with
  | some (e, []) => some e
  | _ => none

/-! ## A session -/

/-- FriCAS operations that are tried on each expression. -/
def operations : List String := ["", "simplify", "normalize", "rootSimp", "simplifyLog", "simplifyExp"]

/-- The input of one session, each result between `@@` and `;;`. -/
def session (ops : List String) (e : Expr) : String :=
  ")set messages type off\n)set messages prompt none\nE := " ++ toFricas e ++ "::Expression(Integer);\n" ++
    String.join (ops.map fun o => "output(concat(\"@@\",concat(unparse((" ++ o ++ "(E))::InputForm),\";;\")))\n") ++ ")quit\n"

/-- The expressions in the output; what cannot be read is left out. -/
def answers (out : String) : List Expr :=
  let out := String.ofList (out.toList.filter fun c => !c.isWhitespace)
  (((out.splitOn "@@").drop 1).filterMap fun s => match s.splitOn ";;" with
    | r :: _ :: _ => ofFricas r
    | _ => none).dedup

#guard ofFricas "(x^(1/2)*log(x+1)+(-1)*x*log(x+(-1)))/2" = some (mul (const (1 / 2))
  (add (mul (root var 2) (log (add var (const 1)))) (mul (mul (const (-1)) var) (log (add var (const (-1)))))))
#guard ofFricas "pi()*%e^(2*x)/x^2" = some (div (mul pi (exp (mul (const 2) var))) (pow var 2))
#guard ofFricas "x^(-1/2)" = some (div (const 1) (root var 2))
#guard ofFricas "ellipticF(x,-1)" = none
#guard ofFricas "polylog(2,x)" = none
#guard ofFricas "abs(x)" = none
#guard ofFricas "%i*x" = none
#guard ofFricas "x+" = none
#guard ofFricas "1/0" = none
#guard ofFricas "2^99999999999999" = none
#guard ofFricas "x^(1/99999999999999)" = none
#guard ofFricas "((2^1000)^1000)^1000" = none

end AntiderivCheck.Simplify
