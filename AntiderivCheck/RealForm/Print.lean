import AntiderivCheck.Parity
import AntiderivCheck.RealForm.ReIm

/-!
# Printing in a fixed order

`order e` writes an expression in one order of terms and factors, with a fixed choice of signs, so that the printed form does not
depend on the order in which the integrand was entered: higher powers of `x` first, then higher powers of the other
functions, products of one degree by length and spelling, constants last. Odd functions get an argument whose leading
coefficient is positive as a real number, even ones and logs with a constant coefficient too. `OrderValue.lean`: the value stays the same.
-/

namespace AntiderivCheck.RealForm

open Expr

set_option linter.unusedSectionVars false
variable [ParVal]

def ratStr (q : ℚ) : String := if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

/-- The printed name. -/
def fnName : Fn → String
  | f => ((reprStr f).splitOn ".").getLastD ""

/-- Precedence: `0` sum, `1` product, `2` power, `3` atom. `tan`, `cot`, `sec`, `csc` and `tanh`, `coth`, `sech`, `csch` are names for
the quotients of `sin` and `cos`, `sinh` and `cosh`, `i` is `√(-1)`, `arccos u` and `arccot u` are names for `π/2 - arcsin u` and `π/2 - arctan u`; `u^(n/q)` is a power of a root. A parameter is `a` with
its number. -/
def show_ (bars : Bool) : Expr → ℕ × String
  | const c => (if c < 0 ∨ c.den ≠ 1 then 1 else 3, ratStr c)
  | var => (3, "x")
  | pi => (3, "pi")
  | add (mul (const c) pi) (neg (fn .arcsin a)) => co "arccos" "arcsin" c (show_ bars a).2
  | add (mul (const c) pi) (neg (fn .arctan a)) => co "arccot" "arctan" c (show_ bars a).2
  | add a b =>
    let r := (show_ bars b).2
    (0, (show_ bars a).2 ++ (if r.startsWith "-" then " - " ++ (r.drop 1).toString else " + " ++ r))
  | mul (const (-1)) a => (1, "-" ++ parR 1 (show_ bars a))
  | mul (const c) a => (1, ratStr c ++ "*" ++ parR 1 (show_ bars a))
  | mul a b => (1, par 1 (show_ bars a) ++ "*" ++ parR 1 (show_ bars b))
  | neg a => (1, "-" ++ par 1 (show_ bars a))
  | div (fn .sin a) (fn .cos b) => quot "tan" "sin" "cos" (a = b) (show_ bars a).2 (show_ bars b).2
  | div (fn .cos a) (fn .sin b) => quot "cot" "cos" "sin" (a = b) (show_ bars a).2 (show_ bars b).2
  | div (fn .sinh a) (fn .cosh b) => quot "tanh" "sinh" "cosh" (a = b) (show_ bars a).2 (show_ bars b).2
  | div (fn .cosh a) (fn .sinh b) => quot "coth" "cosh" "sinh" (a = b) (show_ bars a).2 (show_ bars b).2
  | div (const 1) (fn .cos a) => (3, "sec(" ++ (show_ bars a).2 ++ ")")
  | div (const 1) (fn .sin a) => (3, "csc(" ++ (show_ bars a).2 ++ ")")
  | div (const 1) (fn .cosh a) => (3, "sech(" ++ (show_ bars a).2 ++ ")")
  | div (const 1) (fn .sinh a) => (3, "csch(" ++ (show_ bars a).2 ++ ")")
  | div a b => (1, par 1 (show_ bars a) ++ "/" ++ parR 2 (show_ bars b))
  | pow (root a q) n =>
    let e : ℚ := n / q
    if e = 1 then show_ bars a else
      (2, par 3 (show_ bars a) ++ "^" ++ if e.den = 1 then toString e.num else "(" ++ ratStr e ++ ")")
  | pow a n => (2, par 3 (show_ bars a) ++ "^" ++ toString n)
  | root (const (-1)) 2 => (3, "i")
  | root a 2 => (3, "sqrt(" ++ (show_ bars a).2 ++ ")")
  | root a q => (2, par 3 (show_ bars a) ++ s!"^(1/{q})")
  | exp a => (3, "exp(" ++ (show_ bars a).2 ++ ")")
  | log a => (3, (if bars then "log|" else "log(") ++ (show_ bars a).2 ++ if bars then "|" else ")")
  | fn (.par i) _ => (3, s!"a{i}")
  | fn f a => (3, fnName f ++ "(" ++ (show_ bars a).2 ++ ")")
where
  co (t s : String) (c : ℚ) (a : String) : ℕ × String := if c = 1 / 2 then (3, s!"{t}({a})") else (0, s!"{ratStr c}*pi - {s}({a})")
  quot (t s c : String) (h : Bool) (a b : String) : ℕ × String := if h then (3, s!"{t}({a})") else (1, s!"{s}({a})/{c}({b})")
  par (n : ℕ) (p : ℕ × String) : String := if p.1 < n then "(" ++ p.2 ++ ")" else p.2
  parR (n : ℕ) (p : ℕ × String) : String := if p.1 < n || p.2.startsWith "-" then "(" ++ p.2 ++ ")" else p.2

def toStr (e : Expr) (c : Conv := {}) : String := (show_ c.real e).2


/-! ### The order -/

namespace Order

/-- `c ∏ num / ∏ den`, the factors with their exponents. -/
structure Term where
  c : ℚ
  num : List (Expr × ℕ) := []
  den : List (Expr × ℕ) := []

def Term.neg (t : Term) : Term := { t with c := -t.c }

/-- Is it one of the answer's own functions (not `x`, parameters, roots, exponentials, `sin`, `cos`, `sinh`, `cosh`)? They are printed after their coefficient. -/
def isHead : Expr → Bool
  | log _ => true
  | fn .sin _ | fn .cos _ | fn .sinh _ | fn .cosh _ | fn (.par _) _ => false
  | fn _ _ => true
  | add (mul (const _) pi) (neg (fn _ _)) => true
  | _ => false

/-- Constants, `x`, other functions, heads; then by length and spelling. -/
def key (e : Expr) : ℕ × ℕ × String :=
  let s := (show_ false e).2
  (if !e.hasVar then 0 else if e = var then 1 else if isHead e then 3 else 2, s.length, s)

def le (a b : ℕ × ℕ × String) : Bool :=
  a.1 < b.1 || a.1 = b.1 && (a.2.1 < b.2.1 || a.2.1 = b.2.1 && !(b.2.2 < a.2.2))

/-- `e ^ n` as a further factor. -/
def addPow (e : Expr) (n : ℤ) : List (Expr × ℤ) → List (Expr × ℤ)
  | [] => [(e, n)]
  | s :: l => if s.1 = e then (e, s.2 + n) :: l else s :: addPow e n l

/-- The exponent of the factor `e`, and the other factors. -/
def takePow (e : Expr) : List (Expr × ℤ) → Option (ℤ × List (Expr × ℤ))
  | [] => none
  | s :: l => if s.1 = e then some (s.2, l) else (takePow e l).map fun r => (r.1, s :: r.2)

/-- Factors with numbers of times, and those for the denominator, as one product. -/
def powers (num den : List (Expr × ℕ)) : List (Expr × ℤ) :=
  den.foldl (fun l s => addPow s.1 (-(s.2 : ℤ)) l) (num.foldl (fun l s => addPow s.1 s.2 l) [])

/-- Factors in order. -/
def sorted (l : List (Expr × ℕ)) : List (Expr × ℕ) :=
  if l.length < 2 then l else ((l.map fun t => (key t.1, t)).mergeSort fun a b => le a.1 b.1).map (·.2)

/-- Equal factors together, in order. -/
def factors (l : List (Expr × ℕ)) : List (Expr × ℕ) := sorted ((powers l []).map fun s => (s.1, s.2.toNat))

/-- `-e`, for a factor in order. -/
def negE : Expr → Expr
  | const c => const (-c)
  | add a b => add (negE a) (negE b)
  | mul (const c) a => smulE (const (-c)) a
  | a => mul (const (-1)) a

/-- The rational coefficient of a product in order, and the rest. -/
def peel : Expr → ℚ × Expr
  | const c => (c, const 1)
  | mul a b => let (c, a) := peel a; (c, smulE a b)
  | div a b => let (c, a) := peel a; (c, div a b)
  | e => (1, e)

/-- The inverse of `peel`. -/
def unpeel (c : ℚ) : Expr → Expr
  | const 1 => const c
  | mul a b => smulE (unpeel c a) b
  | div a b => if c = 1 then div a b else match a, b with
    | fn _ _, fn _ _ | const 1, fn _ _ => mul (const c) (div a b)
    | _, _ => div (unpeel c a) b
  | e => smulE (const c) e

def addends : Expr → List (ℚ × Expr)
  | add a b => addends a ++ addends b
  | e => [peel e]

/-- A sum with its terms in the other order. -/
def rev (w : Expr) : Expr := (addends w).reverse.foldl (fun e t => sadd e (unpeel t.1 t.2)) (const 0)

/-- Next to the root `e` of `u` a factor `u`, or `-u` with `minus`, goes into the root. -/
def intoRoot (a : ℚ × List (Expr × ℤ)) (minus : Bool) (e : Expr) : ℚ × List (Expr × ℤ) :=
  match e with
  | root u q => if !(u.hasVar || u.pars ≠ []) || !a.2.any (·.1 = e) then a else
    let w := if minus then negE u else u
    match (takePow w a.2).orElse fun _ => takePow (rev w) a.2 with
    | some (m, l) => (if minus && m % 2 ≠ 0 then -a.1 else a.1, addPow e (q * m) l)
    | none => a
  | _ => a

/-- Next to `u ^ (1 / q)`, `-u` has no whole powers. -/
def twoRoots (a : ℚ × List (Expr × ℤ)) (s : Expr × ℤ) : ℚ × List (Expr × ℤ) :=
  match s.1 with
  | root u q =>
    let v := root (negE u) q
    let k := (s.2 - s.2.sign).tdiv q
    if k = 0 || 0 ≤ ((addends u).headD (0, u)).1 || !a.2.any (·.1 = v) then a else
      (if k % 2 = 0 then a.1 else -a.1, addPow v (q * k) (addPow s.1 (-(q * k)) a.2))
  | _ => a

/-- A product of powers as a term. -/
def ofPowers (c : ℚ) (l : List (Expr × ℤ)) : Term :=
  ⟨c, sorted ((l.filter (0 < ·.2)).map fun s => (s.1, s.2.toNat)), sorted ((l.filter (·.2 < 0)).map fun s => (s.1, (-s.2).toNat))⟩

/-- Equal factors of numerator and denominator cancel, and `u ^ m · u ^ (n / q)` is one power. -/
def Term.norm (t : Term) : Term :=
  let l := (powers t.num t.den).filter (·.2 ≠ 0)
  -- first the radicand itself as a factor, for every root, then its negative
  let a := (l.map (·.1)).foldl (intoRoot · true ·) ((l.map (·.1)).foldl (intoRoot · false ·) (t.c, l))
  let a := a.2.foldl twoRoots a
  ofPowers a.1 a.2

def prod (l : List (Expr × ℕ)) : Expr :=
  l.foldl (fun acc t => smulE acc (if t.2 = 1 then t.1 else pow t.1 t.2)) (const 1)

/-- A product, its sums taken as factors. -/
def ofE : Expr → Term
  | const c => { c := c }
  | mul a b => let s := ofE a; let t := ofE b; ⟨s.c * t.c, s.num ++ t.num, s.den ++ t.den⟩
  | div a b => let s := ofE a; let t := ofE b; ⟨s.c / t.c, s.num ++ t.den, s.den ++ t.num⟩
  | neg a => let s := ofE a; { s with c := -s.c }
  | pow a n => let s := ofE a; ⟨s.c ^ n, s.num.map fun t => (t.1, n * t.2), s.den.map fun t => (t.1, n * t.2)⟩
  | e => { c := 1, num := [(e, 1)] }

def summands : Expr → List Term
  | e@(add (mul (const _) pi) (neg (fn _ _))) => [ofE e]
  | add a b => summands a ++ summands b
  | e => [ofE e]

/-- `c e` as a further summand. -/
def addTerm (c : ℚ) (e : Expr) : List (ℚ × Expr) → List (ℚ × Expr)
  | [] => [(c, e)]
  | s :: l => if s.2 = e then (s.1 + c, e) :: l else s :: addTerm c e l

/-- `∑ nᵢ aᵢ` for sums `aᵢ` in order, higher powers of `x` first. -/
def combine (l : List (ℤ × Expr)) : List (ℚ × Expr) :=
  let l := l.flatMap fun a => (addends a.2).map fun t => ((a.1 : ℚ) * t.1, t.2)
  let l := l.foldl (fun l t => addTerm t.1 t.2 l) []
  (((l.filter (·.1 ≠ 0)).map fun t => ((deg t.2, key t.2), t)).mergeSort fun a b => le a.1 b.1).map (·.2)
where
  deg : Expr → ℤ
    | var => 1
    | pow var n => n
    | const _ => -1
    | _ => 0
  le (a b : ℤ × ℕ × ℕ × String) : Bool := a.1 > b.1 || a.1 = b.1 && Order.le a.2 b.2

/-- An argument: lowest terms first when that puts a positive term in front, as in `1 - x ^ 2`. -/
def argOf (l : List (ℚ × Expr)) : Expr :=
  let l := match l, l.getLast? with
    | t :: _, some s => if t.1 < 0 ∧ 0 < s.1 then l.reverse else l
    | _, _ => l
  l.foldl (fun e t => sadd e (unpeel t.1 t.2)) (const 0)

/-- One exponential for all of them. -/
def exps (t : Term) : Term :=
  match args t.num 1 ++ args t.den (-1) with
  | [] => t
  | l =>
    let num := t.num.filter (!isExp ·.1)
    let e := combine l
    { t with num := if e = [] then num else num ++ [(exp (argOf e), 1)], den := t.den.filter (!isExp ·.1) }
where
  isExp : Expr → Bool
    | exp _ => true
    | _ => false
  /-- The exponents, with their numbers of times. -/
  args (l : List (Expr × ℕ)) (s : ℤ) : List (ℤ × Expr) := l.filterMap fun f => match f.1 with
    | exp a => some (s * f.2, a)
    | _ => none

/-- `sinᵃ cosᵇ` by `tan`, `cot`, `sec` and `csc` when an exponent is negative, and the same for `sinh` and `cosh`. -/
def quots (t : Term) : Term :=
  let args (l : List (Expr × ℕ)) : List (Bool × Expr) := l.filterMap fun s => match s.1 with
    | fn .sin a | fn .cos a => some (false, a)
    | fn .sinh a | fn .cosh a => some (true, a)
    | _ => none
  let t := (args t.den).dedup.foldl quot t
  { t with num := factors t.num }
where
  /-- For the functions of one argument. -/
  quot (t : Term) (ha : Bool × Expr) : Term :=
    let S := fn (if ha.1 then .sinh else .sin) ha.2
    let C := fn (if ha.1 then .cosh else .cos) ha.2
    let ex (e : Expr) (l : List (Expr × ℕ)) : ℤ := ((l.filter (·.1 = e)).map fun s => (s.2 : ℤ)).sum
    let i := ex S t.num - ex S t.den
    let j := ex C t.num - ex C t.den
    let rest (l : List (Expr × ℕ)) := l.filter fun s => s.1 ≠ S && s.1 ≠ C
    let m := min i.natAbs j.natAbs
    let new : List (Expr × ℕ) :=
      if 0 ≤ i ∧ 0 ≤ j then [(S, i.natAbs), (C, j.natAbs)] else
      if i < 0 ∧ j < 0 then [(div (const 1) S, i.natAbs), (div (const 1) C, j.natAbs)] else
      if j < 0 then [(div S C, m), (S, i.natAbs - m), (div (const 1) C, j.natAbs - m)]
      else [(div C S, m), (C, j.natAbs - m), (div (const 1) S, i.natAbs - m)]
    { t with num := rest t.num ++ new.filter (·.2 ≠ 0), den := rest t.den }

def Term.toE (t : Term) : Expr :=
  let t := quots (exps t)
  let (h, n) := t.num.partition (isHead ·.1)
  let a := smulE (const t.c) (prod n)
  smulE (if t.den = [] then a else div a (prod t.den)) (prod h)

/-- A constant times a sum is a sum. -/
def Term.flat (t : Term) : List Term :=
  match t.norm with
  | ⟨c, [(add a b, 1)], []⟩ => (summands (add a b)).map fun s => Term.norm { s with c := c * s.c }
  | t => [t]

/-- The constant part of a term. -/
def Term.const (t : Term) : Term := { t with num := t.num.filter (!·.1.hasVar), den := t.den.filter (!·.1.hasVar) }

/-- Degree in `x`, degree in the other functions, their product, the constant. The rational coefficient plays no part, so that a
multiple of an answer has the same terms in the same order. -/
def Term.key (t : Term) : ℚ × ℚ × String × String :=
  let deg (l : List (Expr × ℕ)) : ℚ := (l.map fun s => match s.1 with
    | root var q => (s.2 : ℚ) / q
    | _ => (s.2 : ℚ)).sum
  let isX : Expr → Bool
    | var | root var _ => true
    | _ => false
  let x (l : List (Expr × ℕ)) := l.filter (isX ·.1)
  let str (t : Term) : String := (show_ false { t with c := 1 }.toE).2
  let rest (l : List (Expr × ℕ)) := l.filter fun f => f.1.hasVar && !isX f.1
  (deg (x t.num) - deg (x t.den), deg (rest t.num) - deg (rest t.den), str { t with num := rest t.num, den := rest t.den }, str t.const)

def Term.le (a b : ℚ × ℚ × String × String) : Bool :=
  let s (a b : String) : Ordering := if a = b then .eq else if b = "1" then .lt else if a = "1" then .gt else
    (compare a.length b.length).then (compare a b)
  a.1 > b.1 || a.1 = b.1 && (a.2.1 > b.2.1 || a.2.1 = b.2.1 && ((s a.2.2.1 b.2.2.1).then (s a.2.2.2 b.2.2.2)).isLE)

def argE (l : List Term) : Expr := argOf (l.map fun t => peel t.toE)

/-- Neighbours with the same factors together. -/
def join (l : List ((ℚ × ℚ × String × String) × Term)) : List ((ℚ × ℚ × String × String) × Term) :=
  l.foldr (fun t acc => match acc with
    | s :: r => if s.2.num = t.2.num ∧ s.2.den = t.2.den then (t.1, { t.2 with c := t.2.c + s.2.c }) :: r else t :: acc
    | [] => [t]) []

/-- The factors with parameters, whose sign is open. -/
def Term.params (t : Term) : List (Expr × ℕ) × List (Expr × ℕ) := (t.num.filter (·.1.pars ≠ []), t.den.filter (·.1.pars ≠ []))

/-- The number in front of `x` and the parameters. -/
def Term.number (t : Term) : Expr :=
  ({ t with num := t.num.filter fun s => !s.1.hasVar && s.1.pars = [], den := t.den.filter fun s => !s.1.hasVar && s.1.pars = [] } : Term).toE

/-- Equal terms together, in order; the sign of the number in front of the first product of parameters in the leading coefficient. -/
def sum (l : List Term) : List Term × Bool :=
  let l := l.flatMap Term.flat
  match l with
  | [t] => if t.c = 0 then ([], false) else ([t], evalF 0 t.number < 0)
  | _ =>
  let l := (l.map fun t => (t.key, t)).mergeSort fun a b => Term.le a.1 b.1
  let l := join l
  let l := l.filter (·.2.c ≠ 0)
  match l with
  | [] => ([], false)
  | t :: _ =>
    let lead := l.filter fun s => s.1.1 = t.1.1 ∧ s.1.2.1 = t.1.2.1 ∧ s.1.2.2.1 = t.1.2.2.1 ∧ s.2.params = t.2.params
    let v := evalF 0 (lead.foldl (fun e s => sadd e s.2.number) (.const 0))
    (l.map (·.2), if v.abs < 1e-9 || v.isNaN then t.2.c < 0 else v < 0)

def sumE (l : List Term) : Expr := l.foldl (fun e t => sadd e t.toE) (.const 0)

/-- A sum as one term, a longer one as a factor with coprime integer coefficients and positive leading coefficient. -/
def single (l : List Term) : Term :=
  match sum l with
  | ([], _) => { c := 0 }
  | ([t], _) => t
  | (l, minus) =>
    let c := PP.content (l.map fun t => (t.c, [])) * if minus then -1 else 1
    { c := c, num := [(sumE (l.map fun t => { t with c := t.c / c }), 1)] }

def atom (e : Expr) : List Term := [{ c := 1, num := [(e, 1)] }]

/-- `c π - f(l)`, with a positive leading coefficient by `arccos (-u) = π - arccos u`. -/
def coTerms (c : ℚ) (f : Fn) (l : List Term × Bool) : List Term :=
  let co (e : Expr) : Expr := add (mul (const c) pi) (neg (fn f e))
  if c ≠ 1 / 2 ∨ !f.isOdd then { c := c, num := [(pi, 1)] } :: (atom (fn f (sumE l.1))).map Term.neg else
  if l.2 then [{ c := 1, num := [(pi, 1)] }, { c := -1, num := [(co (sumE (l.1.map Term.neg)), 1)] }] else atom (co (sumE l.1))

/-- The terms of `e`, all arguments in order. -/
def terms : Expr → List Term
  | add (mul (const c) pi) (neg (fn f a)) | add (mul pi (const c)) (neg (fn f a))
  | add (neg (fn f a)) (mul (const c) pi) | add (neg (fn f a)) (mul pi (const c)) =>
    coTerms c f (sum (terms a))
  | const c => if c = 0 then [] else [{ c := c }]
  | var => [{ c := 1, num := [(var, 1)] }]
  | pi => [{ c := 1, num := [(pi, 1)] }]
  | add a b => terms a ++ terms b
  | neg a => (terms a).map Term.neg
  | mul (const c) a => (terms a).map fun t => { t with c := c * t.c }
  | mul a b => let s := single (terms a); let t := single (terms b); [⟨s.c * t.c, s.num ++ t.num, s.den ++ t.den⟩]
  | div a b => let s := single (terms a); let t := single (terms b); [⟨s.c / t.c, s.num ++ t.den, s.den ++ t.num⟩]
  | pow a n => let s := single (terms a); [⟨s.c ^ n, s.num.map fun t => (t.1, n * t.2), s.den.map fun t => (t.1, n * t.2)⟩]
  | exp a => atom (exp (argE (sum (terms a)).1))
  | log a => atom (log (argE (sum (terms a)).1))
  | root a q => atom (root (argE (sum (terms a)).1) q)
  | fn f a =>
    let (l, s) := sum (terms a)
    if s && (f.isOdd || f.isEven) then
      [{ c := if f.isOdd then -1 else 1, num := [(fn f (sumE (l.map Term.neg)), 1)] }]
    else atom (fn f (argE l))

/-- `c log u` with a constant `c`, up to a constant. -/
def logSign (t : Term) : Term :=
  match t.num.filter (·.1.hasVar), t.den.all (!·.1.hasVar) with
  | [(log u, 1)], true =>
    match sum (terms u) with
    | (l, true) => { t with num := t.num.filter (!·.1.hasVar) ++ [(log (sumE (l.map Term.neg)), 1)] }
    | _ => t
  | _, _ => t

end Order

def order (e : Expr) : Expr := Order.sumE (Order.sum ((Order.sum (Order.terms e)).1.map Order.logSign)).1

end AntiderivCheck.RealForm
