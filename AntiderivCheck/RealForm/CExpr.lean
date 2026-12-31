import AntiderivCheck.Expr

/-!
# Complex expressions

`CExpr` is the input syntax of the real-form stage: what a decision over exp/log towers with complex constants
produces. `complexify` writes a real expression that way (`sin u = (e^{iu} - e^{-iu}) / 2i`, `arctan` by logs); it is used by the tests, to feed the stage with complex answers.
-/

namespace AntiderivCheck.RealForm

/-- Complex expressions in one real variable. `root a q` and `fn f a` need a real `a`. -/
inductive CExpr where
  | const (c : ℚ)
  | I
  | pi
  | var
  | add (a b : CExpr)
  | mul (a b : CExpr)
  | neg (a : CExpr)
  | div (a b : CExpr)
  | pow (a : CExpr) (n : ℕ)
  | root (a : CExpr) (q : ℕ)
  | exp (a : CExpr)
  | log (a : CExpr)
  | fn (f : Fn) (a : CExpr)
  deriving DecidableEq, Repr

namespace CExpr

def sub (a b : CExpr) : CExpr := add a (neg b)

/-- A function of the table by exponentials and logs. -/
def ofFn (f : Fn) (u : CExpr) : CExpr :=
  let iu := mul I u
  let h : CExpr := const (1 / 2)
  match f with
  | .sin => div (sub (exp iu) (exp (neg iu))) (mul (const 2) I)
  | .cos => mul h (add (exp iu) (exp (neg iu)))
  | .sinh => mul h (sub (exp u) (exp (neg u)))
  | .cosh => mul h (add (exp u) (exp (neg u)))
  | .arctan => div (sub (log (add (const 1) iu)) (log (sub (const 1) iu))) (mul (const 2) I)
  | .arcsin => neg (mul I (log (add iu (root (sub (const 1) (pow u 2)) 2))))
  | .artanh => mul h (sub (log (add (const 1) u)) (log (sub (const 1) u)))
  | .arsinh => log (add u (root (add (pow u 2) (const 1)) 2))
  | .par i => fn (.par i) (const 0)

/-- A real expression as a complex one, with logs and exponentials for the functions of the table. -/
def complexify : Expr → CExpr
  | .const c => const c
  | .pi => pi
  | .var => var
  | .add a b => add (complexify a) (complexify b)
  | .mul a b => mul (complexify a) (complexify b)
  | .neg a => neg (complexify a)
  | .div a b => div (complexify a) (complexify b)
  | .pow a n => pow (complexify a) n
  | .root a q => root (complexify a) q
  | .exp a => exp (complexify a)
  | .log a => log (complexify a)
  | .fn f a => ofFn f (complexify a)

/-- Does `x` occur? -/
def hasVar : CExpr → Bool
  | .var => true
  | .const _ | .I | .pi => false
  | .add a b | .mul a b | .div a b => hasVar a || hasVar b
  | .neg a | .pow a _ | .root a _ | .exp a | .log a | .fn _ a => hasVar a

/-- The parameters in a formula, in order. -/
def pars : CExpr → List ℕ
  | .add a b | .mul a b | .div a b => pars a ++ pars b
  | .neg a | .pow a _ | .root a _ | .exp a | .log a => pars a
  | .fn (.par i) _ => [i]
  | .fn _ a => pars a
  | _ => []

/-- A sum, with rational terms combined. -/
def addC : CExpr → CExpr → CExpr
  | .const a, .const b => .const (a + b)
  | .const a, b => if a = 0 then b else .add (.const a) b
  | a, .const b => if b = 0 then a else .add a (.const b)
  | a, b => .add a b

def negC : CExpr → CExpr
  | .const a => .const (-a)
  | .neg a => a
  | a => .neg a

end CExpr

end AntiderivCheck.RealForm
