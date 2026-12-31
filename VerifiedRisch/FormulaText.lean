import AntiderivCheck.RealForm.CExpr
import VerifiedRisch.ConstFunctions
import VerifiedRisch.TowerSupply

/-!
# Formulas and the expressions of a tower

* `read` turns a formula with exponentials, logarithms and roots into an expression over a list of steps. Exponents with a common factor become powers of
  one exponential, and roots of one radicand become powers of one root.
* `Back.answer` writes an elementary antiderivative in a tower as a formula. The residue polynomials are factored over their constants and solved by radicals.
-/

namespace VerifiedRisch.Formula

open AntiderivCheck CTower

/-- A formula with complex exponentials, logarithms and roots. -/
abbrev Cx := RealForm.CExpr

export RealForm.CExpr (hasVar pars)

/-! ### Reading -/

/-- The number that stands for the parameter `i` in the tower: a power of `log p`, or `log (log p)`, with a prime `p` of its own. By Schanuel's
conjecture such numbers satisfy no relation, also with other constants, as long as `p` divides none of the rationals among these. -/
def parConst (i : ℕ) : Option CExpr :=
  (parPrime i).map fun p ↦ match parPow i with
    | some m => (.log (.num (p, 0)) : CExpr).zpowOf m
    | none => .log (.log (.num (p, 0)))

/-- The value of a formula, with principal values, where `x` has the value `x`. `none` if a denominator, or the argument of a log or a root, is `0`. -/
def valueAt (x : Option CExpr) : Cx → Option CExpr
  | .var => x
  | .fn (.par i) _ => parConst i
  | .const c => some (.num (c, 0))
  | .I => some .I
  | .pi => some .pi
  | .fn _ _ => none
  | .add a b => do return .cadd (← valueAt x a) (← valueAt x b)
  | .mul a b => do return .cmul (← valueAt x a) (← valueAt x b)
  | .neg a => do return .cneg (← valueAt x a)
  | .div a b => do let a ← valueAt x a; let b ← valueAt x b; if b.nz then some (.cmul a (.cinv b)) else none
  | .pow a n => do let a ← valueAt x a; return n.repeat (CExpr.cmul a) (.num (1, 0))
  | .root a n => do let a ← valueAt x a; if n ≠ 0 && a.nz then some (a.expLogMul (1 / n, 0)) else none
  | .exp a => do return .cexp (← valueAt x a)
  | .log a => do let a ← valueAt x a; if a.nz then some (.clog a) else none

/-- A constant formula as a constant of the tower. -/
def readConst (f : Cx) : Option CExpr := valueAt none f

/-- A step with the formula it stands for. -/
structure Step where
  step : TStep CExpr
  form : Cx

/-- The formulas that are to become steps: arguments of exponentials with a rational factor taken out, and radicands with an index. -/
inductive Atom where
  | exp (u : Cx)
  | log (u : Cx)
  | root (u : Cx) (n : ℕ)
  deriving DecidableEq

/-- `u = q v`, with the rational factor `q` in front. -/
def split : Cx → ℚ × Cx
  | .neg a => let r := split a; (-r.1, r.2)
  | .mul (.const c) a => let r := split a; (c * r.1, r.2)
  | .mul a (.const c) => let r := split a; (c * r.1, r.2)
  | .div a (.const c) => let r := split a; (r.1 / c, r.2)
  | .mul a b => let r := split a; let s := split b; (r.1 * s.1, .mul r.2 s.2)
  | .const c => if c = 0 then (1, .const 0) else (c, .const 1)
  | a => (1, a)

/-- The largest rational of which `a` and `b` are integer multiples. -/
def ratGcd (a b : ℚ) : ℚ := (Nat.gcd (a.num.natAbs * b.den) (b.num.natAbs * a.den) : ℚ) / (a.den * b.den : ℕ)

/-- What is known of the input: the exponents `(v, q)`, where every exponent with the factor `v` is an integer multiple of `q v`, and the
radicands with the least common multiple of their indices. -/
structure Info where
  exps : List (Cx × ℚ) := []
  roots : List (Cx × ℕ) := []

def Info.addExp (i : Info) (u : Cx) : Info :=
  let (q, v) := split u
  { i with exps := match i.exps.find? (·.1 = v) with
    | some (_, q') => i.exps.map fun e ↦ if e.1 = v then (v, ratGcd q q') else e
    | none => i.exps ++ [(v, |q|)] }

def Info.addRoot (i : Info) (u : Cx) (n : ℕ) : Info :=
  { i with roots := match i.roots.find? (·.1 = u) with
    | some (_, m) => i.roots.map fun e ↦ if e.1 = u then (u, m.lcm n) else e
    | none => i.roots ++ [(u, n)] }

/-- Collect the exponents and radicands with `x` in them. -/
def Info.collect (i : Info) : Cx → Info
  | .add a b | .mul a b | .div a b => (i.collect a).collect b
  | .neg a | .pow a _ | .log a => i.collect a
  | .exp a => if hasVar a then (i.collect a).addExp a else i
  | .root a n => if hasVar a then (i.collect a).addRoot a n else i
  | _ => i

/-- The state of the reader: the steps so far with the formulas they stand for. -/
structure State where
  info : Info
  steps : Array (Atom × Step) := #[]

abbrev ReadM := StateT State (Except String)

/-- The number of the step for `a`, added if it is new. -/
def stepFor (a : Atom) (s : Step) : ReadM ℕ := do
  let st ← get
  match st.steps.findIdx? (·.1 = a) with
  | some i => return i
  | none =>
    set { st with steps := st.steps.push (a, s) }
    return st.steps.size

/-- A power with an integer exponent. -/
def zpow (a : Ex CExpr) : ℤ → Ex CExpr
  | .ofNat n => a.pow n
  | .negSucc n => .inv (a.pow (n + 1))

/-- **Read a formula**: exponentials, logarithms and roots with `x` become steps. -/
def read : Cx → ReadM (Ex CExpr)
  | .var => return .x
  | .const c => return .rat c
  | .add a b => do return .add (← read a) (← read b)
  | .mul a b => do return .mul (← read a) (← read b)
  | .neg a => do return .neg (← read a)
  | .div a b => do return .mul (← read a) (.inv (← read b))
  | .pow a n => do return (← read a).pow n
  | .exp a => do
    if !hasVar a then return .const (← const (.exp a))
    let u ← read a
    let (q, v) := split a
    let g := ((← get).info.exps.find? (·.1 = v)).elim 1 (·.2)
    if q = 0 ∨ g = 0 ∨ (q / g).den ≠ 1 then throw "an exponent that is no multiple of the common one"
    let i ← stepFor (.exp v) ⟨.exp (.mul (.rat (g / q)) u), .exp (.mul (.const g) v)⟩
    return zpow (.step i) (q / g).num
  | .log a => do
    if !hasVar a then return .const (← const (.log a))
    let u ← read a
    return .step (← stepFor (.log a) ⟨.log u, .log a⟩)
  | .root a n => do
    if n = 0 then throw "a root of index 0"
    if !hasVar a then return .const (← const (.root a n))
    let u ← read a
    let m := ((← get).info.roots.find? (·.1 = a)).elim n (·.2)
    if m = 0 ∨ m % n ≠ 0 then throw "an index that does not divide the common one"
    let i ← stepFor (.root a m) ⟨.root (.neg u :: (List.replicate (m - 1) (.rat 0) ++ [.rat 1])), .root a m⟩
    return (Ex.step i).pow (m / n)
  | .I => return .const .I
  | .pi => return .const .pi
  | .fn (.par i) a => return .const (← const (.fn (.par i) a))
  | .fn _ _ => throw "the integrand has an unknown function"
where
  const (a : Cx) : ReadM CExpr := match readConst a with
    | some c => return c
    | none => throw "a constant that is not shown to have a value"

/-! ### Writing -/

namespace Back

/-! Sums and products with rational factors combined. -/

export RealForm.CExpr (addC negC)

def mul : Cx → Cx → Cx
  | .const a, .const b => .const (a * b)
  | .const a, b => if a = 0 then .const 0 else if a = 1 then b else if a = -1 then negC b else .mul (.const a) b
  | a, .const b => if b = 0 then .const 0 else if b = 1 then a else if b = -1 then negC a else .mul (.const b) a
  | .neg a, .neg b => mul a b
  | .neg a, b | a, .neg b => negC (.mul a b)
  | a, b => .mul a b

def div : Cx → Cx → Cx
  | .const a, .const b => .const (a / b)
  | .const a, b => if a = 0 then .const 0 else .div (.const a) b
  | a, .const b => mul (.const b⁻¹) a
  | a, b => .div a b

def pow (a : Cx) : ℕ → Cx
  | 0 => .const 1
  | 1 => a
  | n => match a with
    | .const c => .const (c ^ n)
    | a => .pow a n

/-- A constant of the tower as a formula. -/
def const : CExpr → Cx
  | .num a => if a.2 = 0 then .const a.1 else addC (.const a.1) (mul (.const a.2) .I)
  | .add a b => addC (const a) (const b)
  | .neg a => negC (const a)
  | .mul a b => mul (const a) (const b)
  | .inv a => div (.const 1) (const a)
  -- `a ^ q` for a positive rational `a`, and roots of `-1`
  | .exp (.mul (.log (.num a)) (.num q)) =>
    if a.2 = 0 ∧ q.2 = 0 ∧ 0 < a.1 then
      let r := pow (.root (.const a.1) q.1.den) q.1.num.natAbs
      if 0 ≤ q.1 then r else div (.const 1) r
    else if a = (-1, 0) ∧ q.2 = 0 then
      if q.1 = 1 / 2 then .I else if q.1 = -1 / 2 then negC .I else .exp (.mul (.mul (.const q.1) .I) .pi)
    else .exp (mul (const (.log (.num a))) (const (.num q)))
  | .exp (.mul (.log a) (.num q)) =>
    if q.2 = 0 then
      let r := pow (.root (const a) q.1.den) q.1.num.natAbs
      if 0 ≤ q.1 then r else div (.const 1) r
    else .exp (mul (const (.log a)) (const (.num q)))
  | .exp a => .exp (const a)
  | .log (.num a) => match parOf? a with
    | some c => c
    | none => if a = (-1, 0) then .mul .I .pi else
      if a.2 = 0 ∧ a.1 < 0 then addC (.log (.const (-a.1))) (.mul .I .pi) else .log (const (.num a))
  | .log (.log (.num a)) => match parOf? a with
    | some (.exp c) => c
    | some c => .log c
    | none => .log (const (.log (.num a)))
  | .log a => .log (const a)
where
  /-- `log p` for the prime `p = a` of a parameter: the parameter, a root of it, or its exponential. -/
  parOf? (a : QI) : Option Cx := do
    if a.2 ≠ 0 ∨ a.1.den ≠ 1 ∨ a.1.num < 11 then none else
    let i ← (List.range 60).find? fun i ↦ parPrime i = some a.1.num.natAbs
    let c : Cx := .fn (.par i) (.const 0)
    match parPow i with
    | some m => some (if m = 1 then c else .root c m)
    | none => some (.exp c)

/-- An expression in the steps as a formula. -/
def ofEx (forms : Array Cx) : Ex CExpr → Cx
  | .x => .var
  | .rat q => .const q
  | .const c => const c
  | .step i => forms.getD i (.const 0)
  | .add a b => addC (ofEx forms a) (ofEx forms b)
  | .mul a (.inv b) => div (ofEx forms a) (ofEx forms b)
  | .mul a b => mul (ofEx forms a) (ofEx forms b)
  | .neg a => negC (ofEx forms a)
  | .inv a => div (.const 1) (ofEx forms a)

/-- `Σ pᵢ gⁱ`. -/
def poly (g : Cx) (p : List Cx) : Cx :=
  (p.zipIdx.foldl (fun s (a, i) ↦ addC s (mul a (pow g i))) (.const 0))

/-- The numeric value of a constant formula. -/
def num : Cx → Option (Float × Float)
  | .const c => some (Float.ofInt c.num / Float.ofNat c.den, 0)
  | .I => some (0, 1)
  | .pi => some (3.141592653589793, 0)
  | .add a b => do let a ← num a; let b ← num b; return (a.1 + b.1, a.2 + b.2)
  | .neg a => do let a ← num a; return (-a.1, -a.2)
  | .mul a b => do return times (← num a) (← num b)
  | .div a b => do
    let b ← num b
    let n := b.1 * b.1 + b.2 * b.2
    return times (← num a) (b.1 / n, -b.2 / n)
  | .pow a n => do let a ← num a; return n.repeat (times a) (1, 0)
  | .exp a => do let a ← num a; return (Float.exp a.1 * Float.cos a.2, Float.exp a.1 * Float.sin a.2)
  | .fn (.par i) _ => some (parFloat i, 0)
  | .log a => do let a ← num a; return ((a.1 * a.1 + a.2 * a.2).log / 2, Float.atan2 a.2 a.1)
  | .root a n => do
    let a ← num a
    let r := (a.1 * a.1 + a.2 * a.2).pow (1 / (2 * Float.ofNat n))
    let t := Float.atan2 a.2 a.1 / Float.ofNat n
    return (r * Float.cos t, r * Float.sin t)
  | _ => none
where
  times (a b : Float × Float) : Float × Float := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Real and imaginary part of a constant formula with rational numbers, `i` and roots seen to be of positive numbers. -/
def reIm : Cx → Option (Cx × Cx)
  | .const c => some (.const c, .const 0)
  | .I => some (.const 0, .const 1)
  | .pi => some (.pi, .const 0)
  | .fn (.par i) a => some (.fn (.par i) a, .const 0)
  | .exp a => do let a ← reIm a; if a.2 = .const 0 then some (.exp a.1, .const 0) else none
  | .log a => do
    let a ← reIm a
    let (x, _) ← num a.1
    if a.2 = .const 0 ∧ 1e-9 < x then some (.log a.1, .const 0) else none
  | .add a b => do return plus (← reIm a) (← reIm b)
  | .neg a => do let a ← reIm a; return (negC a.1, negC a.2)
  | .mul a b => do return times (← reIm a) (← reIm b)
  | .div a b => do
    let (x, y) ← reIm a
    let (c, d) ← reIm b
    if d = .const 0 then return (div x c, div y c) else
    let n := addC (pow c 2) (pow d 2)
    return times (x, y) (div c n, negC (div d n))
  | .pow a n => do let a ← reIm a; if a.2 = .const 0 then return (pow a.1 n, .const 0) else return n.repeat (times a) (.const 1, .const 0)
  | .root a n => do
    let (x, y) ← num a
    if y == 0 ∧ 1e-9 < x then some (.root a n, .const 0) else none
  | _ => none
where
  plus (a b : Cx × Cx) : Cx × Cx := (addC a.1 b.1, addC a.2 b.2)
  times (a b : Cx × Cx) : Cx × Cx := (addC (mul a.1 b.1) (negC (mul a.2 b.2)), addC (mul a.1 b.2) (mul a.2 b.1))

/-- The monic irreducible factors of a polynomial with constant coefficients, over the field of these. -/
def factorConst (p : List CExpr) : Option (List (List Cx)) :=
  let es := p.map piNorm
  if h : rcOk (rootsFor es) = true ∧ (towerR (rootsFor es) es).check = true then do
    let C := CList.code (.num 0) (fun _ ↦ .num 0) ⟨es, h⟩
    let q ← p.mapM fun c ↦ C.ofEx (.const c)
    return (C.fac q).map fun f ↦ f.map fun a ↦ ofEx #[] (C.toEx a)
  else none

/-- The positive square root of a positive constant, if it is in the field of that constant. -/
def rootIn (e : Cx) : Option Cx := do
  let l ← factorConst (← [negC e, .const 0, .const 1].mapM readConst)
  l.findSome? fun f ↦ do
    let r := negC (f.getD 0 (.const 0))
    if f.length = 2 ∧ 0 < (← num r).1 then some r else none

/-- A square root of the constant `d`: `√d` for `d ≥ 0`, `i √(-d)` for `d < 0`, and `√((r + a) / 2) ± i √((r − a) / 2)` with `r = |d|` for `d = a + b i`; with parameters, if
`r` is in the field of `a² + b²`, that is `(d + r) / √(2 (r + a))`, with one root less.
Square factors are taken out, as in `√(a² / b) = a √b / b`; that may change the sign. -/
def sqrt? (d : Cx) : Option Cx := do
  let (a, b) ← num d
  if b.abs ≤ 1e-9 * (1 + a.abs) then
    if 0 ≤ a then some (sq d) else some (mul .I (sq (negC d)))
  else match reIm d with
    | none => some (.root d 2)
    | some (x, y) =>
      let n := addC (pow x 2) (pow y 2)
      if let some r := if pars n = [] then none else rootIn n then
        let e := mul (.const 2) (addC x r)
        -- `√e = s / √m` for a denominator `m`, if `e m = s²`
        let e' := (dens e).findSome? fun m ↦ (rootIn (mul e m)).map fun s ↦ div (addC d r) s |> mul (sq m)
        return e'.getD (div (addC d r) (sq e))
      let r := sq n
      let h (e : Cx) := sq (mul (.const (1 / 2)) (addC r e))
      let i := mul .I (h (negC x))
      some (addC (h x) (if 0 ≤ b then i else negC i))
where
  sq (d : Cx) : Cx :=
    let l := factors 1 d
    let l := (l.map (·.1)).dedup.map fun a ↦ (a, ((l.filter (·.1 = a)).map (·.2)).sum)
    let r := prod (l.map fun e ↦ (e.1, e.2 % 2))
    mul (prod (l.map fun e ↦ (e.1, e.2 / 2))) <| match r with
    | .const c => if (Rat.sqrt c) ^ 2 = c then .const (Rat.sqrt c) else .root r 2
    | r => .root r 2
  /-- The factors of `d ^ e`, by the form of `d`; rational numbers are not split. -/
  factors (e : ℤ) : Cx → List (Cx × ℤ)
    | .mul a b => factors e a ++ factors e b
    | .div a b => factors e a ++ factors (-e) b
    | .pow a n => factors (e * n) a
    | .neg a => (.const ((-1) ^ e), 1) :: factors e a
    | .const c => [(.const (c ^ e), 1)]
    | a => [(a, e)]
  dens : Cx → List Cx
    | .add a b | .mul a b => (dens a ++ dens b).dedup
    | .div a b => (b :: dens a).dedup
    | .neg a | .pow a _ => dens a
    | _ => []
  prod (l : List (Cx × ℤ)) : Cx := l.foldl (fun a e ↦ mul a (if 0 ≤ e.2 then pow e.1 e.2.natAbs else div (.const 1) (pow e.1 e.2.natAbs))) (.const 1)

/-- Is the constant shown not to be `0` by its numeric value? -/
def apart (c : Cx) : Bool := (num c).elim false fun a ↦ 1e-9 < a.1.abs + a.2.abs

/-- The roots of `z² + b z + c`. -/
def quadratic (b c : Cx) : Option (List Cx) := do
  let h := mul (.const (1 / 2)) b
  let s ← sqrt? (addC (pow h 2) (negC c))
  return [addC (negC h) s, addC (negC h) (negC s)]

/-- The solutions of `zᵏ = r` for a prime `k`. -/
def rootsOf (k : ℕ) (r : Cx) : Option (List Cx) :=
  if k = 2 then do let s ← sqrt? r; return [s, negC s] else do
    let (a, b) ← num r
    -- `b = 0` would be false for `-0`
    let c : Cx := if b == 0 ∧ a < 0 then negC (.root (negC r) k) else .root r k
    let w (e : ℚ) : Cx := .add (.const (-1 / 2)) (.mul (.const e) (.mul .I (.root (.const 3) 2)))
    if k = 3 then return [.const 1, w (1 / 2), w (-1 / 2)].map (mul · c) else
    -- `√(10 + 2 √5) / 4` is the sine of `2 π / 5`, and times `(√5 - 1) / 2` that of `4 π / 5`
    if k = 5 then
      let s : Cx := .root (.const 5) 2
      let v : Cx := .mul .I (.root (.add (.const 10) (.mul (.const 2) s)) 2)
      let p : Cx := .mul (.const (1 / 4)) (.add s (.const (-1)))
      let q : Cx := .mul (.const (-1 / 4)) (.add s (.const 1))
      let y : Cx := .mul (.const (1 / 4)) v
      let z : Cx := .mul (.mul (.const (1 / 8)) (.add s (.const (-1)))) v
      return [.const 1, .add p y, .add q z, .add q (.neg z), .add p (.neg y)].map (mul · c) else
    return (List.range k).map fun j ↦ if j = 0 then c else mul (.exp (.mul (.const (2 * j / k)) (.mul .I .pi))) c

/-- The roots of `z³ + p z + q` (Cardano). -/
def cubic (p q : Cx) : Option (List Cx) :=
  if p = .const 0 then rootsOf 3 (negC q) else if !apart p then none else do
    let s ← sqrt? (addC (mul (.const (1 / 4)) (pow q 2)) (mul (.const (1 / 27)) (pow p 3)))
    let r := addC (mul (.const (-1 / 2)) q) s
    let l ← rootsOf 3 (if apart r then r else addC (mul (.const (-1 / 2)) q) (negC s))
    return l.map fun c ↦ addC c (negC (div p (mul (.const 3) c)))

/-- The roots of `z⁴ + p z² + q z + r` (Ferrari). -/
def quartic (p q r : Cx) : Option (List Cx) := do
  if q = .const 0 then
    let l ← quadratic p r
    return (← l.mapM fun a ↦ do let s ← sqrt? a; return [s, negC s]).flatten
  if !apart q then none else
  -- `m³ + p m² + (p²/4 − r) m − q²/8 = 0`
  let (b, c, d) := (p, addC (mul (.const (1 / 4)) (pow p 2)) (negC r), mul (.const (-1 / 8)) (pow q 2))
  let inField : Option Cx := do
    let l ← factorConst (← [d, c, b, .const 1].mapM readConst)
    l.findSome? fun f ↦ if f.length = 2 then some (negC (f.getD 0 (.const 0))) else none
  let m ← inField <|> do
    let l ← cubic (addC c (mul (.const (-1 / 3)) (pow b 2))) (addC (addC (mul (.const (2 / 27)) (pow b 3)) (mul (.const (-1 / 3)) (mul b c))) d)
    let l := l.map fun z ↦ addC z (mul (.const (-1 / 3)) b)
    l.find? apart
  let s ← sqrt? (mul (.const 2) m)
  let l ← [s, negC s].mapM fun s ↦ do
    let t ← sqrt? (negC (addC (mul (.const 2) (addC p m)) (div (mul (.const 2) q) s)))
    return [mul (.const (1 / 2)) (addC s t), mul (.const (1 / 2)) (addC s (negC t))]
  return l.flatten

/-- Formulas for the roots of a monic polynomial with constant coefficients: degree at most 4, and polynomials in a power of `z` of these. -/
def roots : ℕ → List Cx → Option (List Cx)
  | _, [a, _] => some [negC a]
  | _, [c, b, _] => quadratic b c
  | _, [d, c, b, _] => do
    let l ← cubic (addC c (mul (.const (-1 / 3)) (pow b 2))) (addC (addC (mul (.const (2 / 27)) (pow b 3)) (mul (.const (-1 / 3)) (mul b c))) d)
    return l.map fun z ↦ addC z (mul (.const (-1 / 3)) b)
  | _, [e, d, c, b, _] => do
    let h := mul (.const (1 / 4)) b
    let l ← quartic (addC c (mul (.const (-6)) (pow h 2))) (addC (addC d (mul (.const (-2)) (mul h c))) (mul (.const 8) (pow h 3)))
      (addC (addC (addC e (negC (mul h d))) (mul (pow h 2) c)) (mul (.const (-3)) (pow h 4)))
    return l.map fun z ↦ addC z (negC h)
  | fuel + 1, p => do
    let g := (p.zipIdx.foldl (fun (g : ℕ) (a, i) ↦ if a = (.const 0 : Cx) then g else Nat.gcd g i) 0).minFac
    if g < 2 then none else
    let l ← roots fuel ((p.zipIdx.filter fun e ↦ e.2 % g = 0).map (·.1))
    return (← l.mapM (rootsOf g)).flatten
  | 0, _ => none

/-- The constant that an expression stands for, if `x` and the steps occur only with the factor `0`. -/
def constOf : Ex CExpr → Option CExpr
  | .x | .step _ => none
  | .rat q => some (.num (q, 0))
  | .const c => some c
  | .add a b => do return .cadd (← constOf a) (← constOf b)
  | .mul a b =>
    let zero (c : Option CExpr) : Bool := match c with | some (.num q) => q = (0, 0) | _ => false
    let (u, v) := (constOf a, constOf b)
    if zero u || zero v then some (.num (0, 0)) else do return .cmul (← u) (← v)
  | .neg a => do return .cneg (← constOf a)
  | .inv a => do return .cinv (← constOf a)

/-- The roots of `Φₙ(z / s)`, a cyclotomic polynomial up to a rational factor `s` of the roots, for `n ≤ 100`: `s e^{2 π i k / n}`. -/
def cyclotomic? (p : GPoly ℚ) : Option (List Cx) := do
  let d := p.length - 1
  if d < 5 then none else
  let c := p.getD 0 0
  let s ← (List.range 200).findSome? fun s ↦
    if ((s + 1 : ℕ) : ℚ) ^ d = c.num then ((List.range 200).find? fun t ↦ t + 1 ≤ 200 ∧ (t + 1) ^ d = c.den).map fun t ↦ ((s + 1 : ℕ) : ℚ) / (t + 1 : ℕ) else none
  let q := p.zipIdx.map fun (a, i) ↦ a * s ^ i / s ^ d
  -- the coefficients of `Φₙ` are `0`, `1` and `-1` for `n ≤ 104`
  if q.any fun a ↦ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 then none else
  let n ← ((List.range 100).map (· + 1)).find? fun n ↦ ((List.range n).filter (Nat.gcd · n = 1)).length = d ∧
    (GPoly.trim ratOps.O (GPoly.divMod ratOps.O (-1 :: (List.replicate (n - 1) 0 ++ [1])) q).2).isEmpty
  return ((List.range n).filter (Nat.gcd · n = 1)).map fun k ↦ mul (.const s) (.exp (.mul (.mul (.const (2 * k / n)) .I) .pi))

/-- A sum of products of roots `a^(k / n)`, `a > 0`, as entries `(a, n, k)` in order, with coefficients in `ℚ(i)`. -/
abbrev Rads := List (List (ℚ × ℕ × ℕ) × ℚ × ℚ)

namespace Rads

/-- `s + c m` for one term. -/
def addTerm (m : List (ℚ × ℕ × ℕ)) (c : ℚ × ℚ) : Rads → Rads
  | [] => if c = (0, 0) then [] else [(m, c)]
  | (m', c') :: s => if m = m' then let e := (c.1 + c'.1, c.2 + c'.2); if e = (0, 0) then s else (m, e) :: s else (m', c') :: addTerm m c s

def plus (a b : Rads) : Rads := b.foldl (fun s t ↦ addTerm t.1 t.2 s) a

/-- One root more in a product, with the rational factor that comes out. -/
def insert (a : ℚ) (n k : ℕ) : List (ℚ × ℕ × ℕ) → ℚ × List (ℚ × ℕ × ℕ)
  | [] => (a ^ (k / n), if k % n = 0 then [] else [(a, n, k % n)])
  | (b, m, j) :: l =>
    if a = b ∧ n = m then let e := k + j; (a ^ (e / n), if e % n = 0 then l else (a, n, e % n) :: l)
    else if a < b ∨ (a = b ∧ n < m) then (a ^ (k / n), if k % n = 0 then (b, m, j) :: l else (a, n, k % n) :: (b, m, j) :: l)
    else let r := insert a n k l; (r.1, (b, m, j) :: r.2)

def times (a b : Rads) : Rads :=
  a.foldl (fun s (m, c) ↦ b.foldl (fun s (m', d) ↦
    let (q, l) := m.foldl (fun (q, l) (a, n, k) ↦ let r := insert a n k l; (q * r.1, r.2)) (1, m')
    addTerm l (q * (c.1 * d.1 - c.2 * d.2), q * (c.1 * d.2 + c.2 * d.1)) s) s) []

/-- The inverse, by one product after another with a conjugate in a square root; `none` if there are other roots in a sum. -/
def inverse : ℕ → Rads → Option Rads
  | _, [(m, c)] =>
    let n := c.1 * c.1 + c.2 * c.2
    some [(m.map fun (a, n, k) ↦ (a, n, n - k), let q := (m.map fun e ↦ e.1).prod * n; (c.1 / q, -c.2 / q))]
  | fuel + 1, s => do
    let (a, _) ← (s.flatMap (·.1)).find? (·.2.1 = 2)
    let t := s.map fun (m, c) ↦ if m.any fun e ↦ e.1 = a ∧ e.2.1 = 2 then (m, (-c.1, -c.2)) else (m, c)
    return times t (← inverse fuel (times s t))
  | 0, _ => none

/-- `a ^ (1 / n)` for `a > 0`, with an integer under the root and factors `pⁿ` for small `p` taken out. -/
def ofRoot (a : ℚ) (n : ℕ) : Rads :=
  let (s, N) := (List.range 100).foldl (fun (s, N) p ↦
    let k := (padicValNat (p + 2) N) / n
    (s * (p + 2) ^ k, N / (p + 2) ^ (n * k))) (1, a.num.natAbs * a.den ^ (n - 1))
  [(if N = 1 then [] else [((N : ℚ), n, 1)], ((s : ℚ) / a.den, 0))]

/-- A constant formula as such a sum. -/
def read : Cx → Option Rads
  | .const c => some (if c = 0 then [] else [([], (c, 0))])
  | .I => some [([], (0, 1))]
  | .add a b => do return plus (← read a) (← read b)
  | .neg a => do return times [([], (-1, 0))] (← read a)
  | .mul a b => do return times (← read a) (← read b)
  | .div a b => do return times (← read a) (← inverse 8 (← read b))
  | .pow a n => do let a ← read a; if 60 < n * a.length then none else return n.repeat (times a) [([], (1, 0))]
  | .root (.const a) n => if 0 < a ∧ 0 < n then some (ofRoot a n) else none
  | _ => none

/-- The sum as a formula. -/
def form (s : Rads) : Cx :=
  s.foldl (fun f (m, c) ↦
    let c := if c.2 = 0 then .const c.1 else addC (.const c.1) (mul (.const c.2) .I)
    addC f (mul c (m.foldl (fun f (a, n, k) ↦ mul f (pow (.root (.const a) n) k)) (.const 1)))) (.const 0)

end Rads

/-- A formula with the constants in it that are made of `i` and roots of positive rationals written as `Rads`. -/
def tidy (f : Cx) : Cx :=
  match Rads.read f with
  | some s => s.form
  | none => match f with
    | .add a b => addC (tidy a) (tidy b)
    | .neg a => negC (tidy a)
    | .mul a b => mul (tidy a) (tidy b)
    | .div a b => div (tidy a) (tidy b)
    | .pow a n => pow (tidy a) n
    | f => f

/-- The resultant of two polynomials over a field, `a` monic. -/
def resultant {α : Type} (O : COps α) : ℕ → GPoly α → GPoly α → α
  | 0, _, _ => O.zero
  | fuel + 1, a, b =>
    let a := GPoly.trim O a
    let b := GPoly.trim O b
    let (m, n) := (a.length - 1, b.length - 1)
    let pow (c : α) (k : ℕ) : α := k.repeat (O.mul c) O.one
    match b with
    | [] => if m = 0 then O.one else O.zero
    | [c] => pow c m
    | _ =>
      if m = 0 then pow (a.getD 0 O.one) n else
      let l := b.getD n O.one
      let r := GPoly.trim O (GPoly.divMod O a b).2
      let v := O.mul (pow l (m - (r.length - 1))) (resultant O fuel b r)
      if m * n % 2 = 0 then v else O.neg v

/-- The logarithms of a term, `∑ C(z) log S(z)` over the roots `z` of an irreducible `q`, collected by their coefficients: `∑ c log N(c)` over the roots `c` of
the minimal polynomial of `C(z)`, `N(c)` the product of the `S(z)` with `C(z) = c`. The result is that polynomial and `N`. -/
def collect {κ : Type} (T : TCode κ) (l : LogTerm T.α) (q : GPoly T.α) : GPoly T.α × GPoly T.α :=
  let O := T.P.O
  let μ := minPolyC O T.X.fac q (GPoly.trim O (GPoly.divMod O l.C q).2)
  let K := O.algExt μ
  let c := GPoly.trim O (GPoly.divMod O (R2.tPoly O) μ).2
  let up (p : GPoly T.α) : GPoly (GPoly T.α) := p.map fun a ↦ [a]
  let g := GPoly.trim K (GPoly.gcd K (up q) (GPoly.sub K (up l.C) [c]))
  let g := GPoly.smul K (K.inv (g.getLastD K.one)) g
  (μ, resultant K (g.length + l.S.length) g (up l.S))

/-- An elementary answer of the tower `T` as a formula. -/
def answer (T : TCode CExpr) (forms : Array Cx) (g : T.α) (logs : List (LogTerm T.α)) : Except String Cx := do
  let w (a : T.α) : Cx := if T.P.O.isZero a then .const 0 else ofEx forms (T.toEx a)
  let rat (c : Cx) : Option ℚ := match c with | .const c => some c | _ => none
  -- the roots of a polynomial, for each of its factors; the factors are over `ℚ` if the coefficients are rational
  let solve (p : GPoly T.α) : Except String (List Cx) := do
    let qs : List (List Cx) := match (p.map w).mapM rat with
      | some q => (facRatZ q).map fun p ↦ p.map RealForm.CExpr.const
      | none => ((p.mapM fun a ↦ constOf (T.toEx a)).bind factorConst).getD ((T.X.fac p).map (·.map w))
    return (← qs.mapM fun p ↦ match roots 5 p <|> (p.mapM rat).bind cyclotomic? with
      | none => throw s!"coefficients of the logarithms of degree {p.length - 1}"
      | some r => pure r).flatten
  -- the logarithm of a constant is left out
  let term (s c u : Cx) : Cx := if hasVar u then addC s (mul (tidy c) (.log (tidy u))) else s
  let mut s := w g
  for l in logs do
    match solve l.R with
    | .ok r => for z in r do s := term s (poly z (l.C.map w)) (poly z (l.S.map w))
    | .error _ => for q in T.X.fac l.R do
      let (μ, N) := collect T l q
      for c in ← solve μ do s := term s c (poly c (N.map w))
  return s

end Back

end VerifiedRisch.Formula
