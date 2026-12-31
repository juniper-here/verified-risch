import VerifiedRisch.FormulaText
import VerifiedRisch.FlatTower

/-!
# Changes of the variable in an integrand

`changes` rewrites an integrand before its tower is built, to remove levels:

* `joinRoots`: several roots of fractions of polynomials become one, if all their products in the integrand are powers of one of them.
* `cancelRoots`: a product of roots that is a fraction of polynomials up to a factor constant on intervals, as `√(cos x) √(b cos x)`.
* `rootChange`: the variable of a parametrisation of `yⁿ = w(x)`, if `w` is one linear factor, a quotient of two, or quadratic with `n = 2`, up to `n`-th powers.
* `expLog`: `exp (q log a)` becomes a power of a root of `a`.
* `powChange`, `expChange`, `logChange`: a power of `x`, an exponential or a logarithm, if the integrand is a function of it times its derivative.
* `trigChange`: `sin`, `cos`, `tan (z/2)`, or the hyperbolic ones, if a curve of genus `≥ 1` is left, or for several roots over one exponential.

Each change has a way back for antiderivatives. The changes are not verified: an antiderivative is checked by its derivative afterwards, and
"not elementary" for a changed integrand counts only after a run on `pulled` (`decide_notElem`).
-/

namespace VerifiedRisch.Formula

open AntiderivCheck CTower FKt

/-- The integrand in a new variable `u`, times `dx/du`, the way back for an antiderivative of it, and `x` as a formula in `u`. -/
structure Change where
  f : Cx
  back : Cx → Cx
  x : Cx

/-- Replace `x` by `v` and the formulas for which `atom` has a value by that value. -/
def subst (v : Cx) (atom : Cx → Option Cx) (f : Cx) : Cx :=
  match atom f with
  | some g => g
  | none => match f with
    | .var => v
    | .add a b => Back.addC (subst v atom a) (subst v atom b)
    | .mul a b => Back.mul (subst v atom a) (subst v atom b)
    | .div a b => Back.div (subst v atom a) (subst v atom b)
    | .neg a => Back.negC (subst v atom a)
    | .pow a n => Back.pow (subst v atom a) n
    | .root a n => .root (subst v atom a) n
    | .exp a => .exp (subst v atom a)
    | .log a => .log (subst v atom a)
    | .fn g a => .fn g (subst v atom a)
    | a => a

/-- `f(v)`. -/
def comp (v : Cx) : Cx → Cx
  | .var => v
  | .add a b => .add (comp v a) (comp v b)
  | .mul a b => .mul (comp v a) (comp v b)
  | .div a b => .div (comp v a) (comp v b)
  | .neg a => .neg (comp v a)
  | .pow a n => .pow (comp v a) n
  | .root a n => .root (comp v a) n
  | .exp a => .exp (comp v a)
  | .log a => .log (comp v a)
  | .fn g a => .fn g (comp v a)
  | a => a

/-- The derivative of a formula without unknown functions. -/
def der : Cx → Cx
  | .var => .const 1
  | .add a b => .add (der a) (der b)
  | .mul a b => .add (.mul (der a) b) (.mul a (der b))
  | .div a b => .div (.add (.mul (der a) b) (.neg (.mul a (der b)))) (.pow b 2)
  | .neg a => .neg (der a)
  | .pow a n => .mul (.mul (.const n) (.pow a (n - 1))) (der a)
  | .root a n => .div (.mul (.root a n) (der a)) (.mul (.const n) a)
  | .exp a => .mul (der a) (.exp a)
  | .log a => .div (der a) a
  | _ => .const 0

/-- The integrand after the change `x = v(u)`: `f(v) v′`. The summand with the factor `0` makes `v` a part of the formula, with a value of `v` (not `−17/3`,
which is any number that a point does not give) and a value `≠ 0` of `v′`. -/
def pull (v f : Cx) : Cx :=
  .add (.mul (comp v f) (der v)) (.mul (.const 0) (.add (.root (.add v (.const (17 / 3))) 1) (.root (der v) 1)))

/-! ### Scalars

The coefficients of the polynomials in `x`: fractions over `ℚ` in the constants of the formula that contain parameters (`log a`, `√a`, …), each taken as
an indeterminate. Relations between these are not seen, which is no harm: an identity between fractions of indeterminates holds for their values too. -/

/-- The scalars of a formula: the constants that are indeterminates, in order. -/
structure Scal where
  consts : List Cx

namespace Scal

variable (S : Scal)

/-- Fractions in the first `k` constants. -/
abbrev Fr (k : ℕ) : Type := Flat.Fl Flat.baseQ.R (Flat.baseQ.R.length + k)

abbrev α : Type := Fr S.consts.length

abbrev ops (k : ℕ) : COps (Fr k) := Flat.ops _ _

def O : COps S.α := ops _

/-- The distinct monic irreducible factors of a polynomial. -/
def fac : GPoly S.α → List (GPoly S.α) := flatFac Flat.baseQ ratOps facRatZ S.consts.length

def rat (q : ℚ) : S.α := .pack (Frac.ofRat q)

/-- The constants with their codes. -/
def atoms : List (Cx × S.α) := S.consts.zipIdx.map fun e ↦ (e.1, .ofPoly (Poly.atom e.2))

/-- A polynomial in the constants as a formula. -/
def formPoly (p : Poly) : Cx :=
  p.foldr (fun t s ↦ Back.addC ((S.consts.zip t.2).foldl (fun m e ↦ Back.mul m (Back.pow e.1 e.2)) (.const t.1)) s) (.const 0)

def form (a : S.α) : Cx := if S.O.isZero a then .const 0 else Back.div (S.formPoly a.1.1) (S.formPoly a.1.2)

instance : Zero S.α := ⟨S.O.zero⟩
instance : One S.α := ⟨S.O.one⟩
instance : Add S.α := ⟨S.O.add⟩
instance : Neg S.α := ⟨S.O.neg⟩
instance : Mul S.α := ⟨S.O.mul⟩
instance : Div S.α := ⟨fun a b ↦ S.O.mul a (S.O.inv b)⟩

def pow (a : S.α) (n : ℕ) : S.α := n.repeat (S.O.mul a) S.O.one

/-- Is it `1`? -/
def isOne (a : S.α) : Bool := S.O.isZero (a + -1)

/-- Is its value at the sample values of the parameters negative? -/
def neg? (a : S.α) : Bool := (Back.num (S.form a)).elim false fun v ↦ v.1 < 0

/-- The exponent of the factor `q` in `p`. -/
def mult {α : Type} (O : COps α) (q : GPoly α) : ℕ → GPoly α → ℕ
  | 0, _ => 0
  | f + 1, p => if (GPoly.trim O (GPoly.divMod O p q).2).isEmpty then mult O q f (GPoly.divMod O p q).1 + 1 else 0

/-- `|q| = r² b` with a squarefree integer `b`, as far as squares below 100 are found. -/
def squareQ (a : ℚ) : ℚ × ℚ :=
  let N := a.num.natAbs * a.den
  let k := ((List.range 100).map (· + 1)).foldl (fun k d ↦ if N % (d * d) = 0 then d else k) 1
  let q : ℚ := (N / (k * k) : ℕ)
  if (Rat.sqrt q) ^ 2 = q then (Rat.sqrt q * k / a.den, 1) else ((k : ℚ) / a.den, q)

/-- `(r, b)` with `± a = r² b` and `b` without square factors, as far as they are found, for the first `k` constants. -/
def squareIn : (k : ℕ) → Fr k → Fr k × Fr k
  | 0, a => let s := squareQ ((Frac.rat? a.1).getD 0); (.pack (Frac.ofRat s.1), .pack (Frac.ofRat s.2))
  | k + 1, a =>
    let O := ops k
    let q := Flat.split a
    let N := GPoly.trim O (GPoly.mul O q.1 q.2)
    let l := (flatFac Flat.baseQ ratOps facRatZ k N).map fun q ↦ (q, mult O q N.length N)
    let (r, b) := squareIn k (N.getLastD O.zero)
    let prod (f : ℕ → ℕ) (c : Fr k) := l.foldl (fun p e ↦ (f e.2).repeat (GPoly.mul O e.1) p) [c]
    (Flat.join (prod (· / 2) r, q.2), Flat.join (prod (· % 2) b, [O.one]))

def square (a : S.α) : S.α × S.α := squareIn S.consts.length a

/-- The constants in a formula that contain parameters and are no field operations of others. -/
def constsOf : Cx → List Cx
  | .add a b | .mul a b | .div a b => constsOf a ++ constsOf b
  | .neg a | .pow a _ => constsOf a
  | .fn (.par i) a => [.fn (.par i) a]
  | .root a n => if !hasVar a && pars a ≠ [] then [.root a n] else constsOf a
  | .exp a => if !hasVar a && pars a ≠ [] then [.exp a] else constsOf a
  | .log a => if !hasVar a && pars a ≠ [] then [.log a] else constsOf a
  | _ => []

/-- The scalars for a formula. -/
def of (f : Cx) : Scal := ⟨(constsOf f).dedup⟩

end Scal

/-! Fractions of polynomials over the scalars. -/

section Scalars

variable (S : Scal)

abbrev Fr := GFrac S.α

def frO : COps (Fr S) := S.O.nmonomial [S.O.one]

/-- A polynomial as a fraction. -/
def frPoly (p : GPoly S.α) : Fr S := (p, [S.O.one])

def frPow (a : Fr S) (n : ℕ) : Fr S := n.repeat ((frO S).mul a) (frO S).one

/-- The largest exponent that is multiplied out. -/
def maxPow : ℕ := 60

/-- A formula as a fraction of polynomials in the scalars and `x`, `x` being one more constant. So common factors are found by `PP.gcd` and not by Euclid's
algorithm over the scalars. -/
def flat? : Cx → Option (Scal.Fr (S.consts.length + 1))
  | .const c => some (.pack (Frac.ofRat c))
  | .var => some (.ofPoly (Poly.atom (Flat.baseQ.R.length + S.consts.length)))
  | .add a b => do return O.add (← flat? a) (← flat? b)
  | .mul a b => do return O.mul (← flat? a) (← flat? b)
  | .neg a => do return O.neg (← flat? a)
  | .div a b => do let b ← flat? b; if O.isZero b then none else return O.mul (← flat? a) (O.inv b)
  | .pow a n => do if maxPow < n then none else let a ← flat? a; return n.repeat (O.mul a) O.one
  | c => (S.atoms.find? (·.1 = c)).map fun a ↦ a.2.up
where O := Scal.ops (S.consts.length + 1)

/-- A formula as a fraction of polynomials over the scalars, in lowest terms with a monic denominator. -/
def frac? (f : Cx) : Option (Fr S) := (flat? S f).map fun a ↦
  if (Scal.ops _).isZero a then (frO S).zero else let q : Fr S := Flat.split a; monicDen S.O q.1 q.2

/-- A fraction as a formula. -/
def ofFr (a : Fr S) : Cx := Back.div (Back.poly .var (a.1.map S.form)) (Back.poly .var (a.2.map S.form))

/-- Write the rational parts in lowest terms. -/
def tidy (f : Cx) : Cx :=
  match frac? S f with
  | some a => ofFr S a
  | none => match f with
    | .add a b => Back.addC (tidy a) (tidy b)
    | .mul a b => Back.mul (tidy a) (tidy b)
    | .div a b => Back.div (tidy a) (tidy b)
    | .neg a => Back.negC (tidy a)
    | .pow a n => Back.pow (tidy a) n
    | .root a n => .root (tidy a) n
    | .exp a => match tidy a with | .const 0 => .const 1 | a => .exp a
    | .log a => .log (tidy a)
    | a => a

/-- `c ∏ qᵢ ^ mᵢ` with the `qᵢ` monic and irreducible. -/
def factors (a : Fr S) : S.α × List (GPoly S.α × ℤ) :=
  let part (p : GPoly S.α) := (S.fac p).map fun q ↦ (q, (Scal.mult S.O q p.length p : ℤ))
  let lc (p : GPoly S.α) := (GPoly.trim S.O p).getLastD 0
  (lc a.1 / lc a.2, part a.1 ++ (part a.2).map fun e ↦ (e.1, -e.2))

def frZPow (a : Fr S) (k : ℤ) : Fr S := if 0 ≤ k then frPow S a k.natAbs else frPow S ((frO S).inv a) k.natAbs

/-- The value of a formula in a field with the procedures `O`, for given values of `x` and of some formulas. -/
def evalIn {α : Type} (O : COps α) (q : ℚ → α) (x : α) (atoms : List (Cx × α)) (f : Cx) : Option α :=
  match atoms.find? (·.1 = f) with
  | some a => some a.2
  | none => match f with
    | .const c => some (q c)
    | .var => some x
    | .add a b => do return O.add (← evalIn O q x atoms a) (← evalIn O q x atoms b)
    | .mul a b => do return O.mul (← evalIn O q x atoms a) (← evalIn O q x atoms b)
    | .neg a => do return O.neg (← evalIn O q x atoms a)
    | .div a b => do
      let b ← evalIn O q x atoms b
      if O.isZero b then none else return O.mul (← evalIn O q x atoms a) (O.inv b)
    | .pow a n => do if maxPow < n then none else let a ← evalIn O q x atoms a; return n.repeat (O.mul a) O.one
    | _ => none

/-- The summands of a formula. -/
def summands : Cx → List Cx
  | .add a b => summands a ++ summands b
  | a => [a]

/-- **An antiderivative in `v` as a formula in `x` and `y`**, where `yⁿ = w` and `v` is a formula in them: the summands that are rational in `v` are written
together as `Σ cᵢ(x) yⁱ`. The coefficients are in the field with the procedures `O₁`, where `cs` gives some formulas values and `pr` writes the elements. -/
def goBackOver {α : Type} (O₁ : COps α) (q : S.α → α) (cs : List (Cx × α)) (pr : α → Cx) (w : Fr S) (n : ℕ) (y : Cx) (v : Cx) (F : Cx) : Cx :=
  let O₂ := O₁.nmonomial [O₁.one]
  let O₃ := O₂.algExt (O₂.neg (w.1.map q, w.2.map q) :: (List.replicate (n - 1) O₂.zero ++ [O₂.one]))
  let c (a : α) : GPoly (GFrac α) := if O₁.isZero a then [] else [([a], [O₁.one])]
  let cs := (cs ++ S.atoms.map fun e ↦ (e.1, q e.2)).map fun e ↦ (e.1, c e.2)
  let q := q ∘ S.rat
  match evalIn O₃ (c ∘ q) [([O₁.zero, O₁.one], [O₁.one])] ((y, [O₂.zero, O₂.one]) :: cs) v with
  | none => subst v (fun _ ↦ none) F
  | some v' =>
    let l := (summands F).map fun f ↦ (f, evalIn O₃ (c ∘ q) v' cs f)
    let s := (l.filterMap (·.2)).foldl O₃.add O₃.zero
    let s := Back.poly y (s.map fun e ↦ Back.div (Back.poly .var (e.1.map pr)) (Back.poly .var (e.2.map pr)))
    l.foldl (fun s e ↦ if e.2.isSome then s else Back.addC s (subst v (fun _ ↦ none) e.1)) s

/-- The roots of constants in a formula. -/
def constRoots : Cx → List (Cx × ℕ)
  | .add a b | .mul a b | .div a b => constRoots a ++ constRoots b
  | .neg a | .pow a _ | .exp a | .log a => constRoots a
  | .root a n => if hasVar a then constRoots a else [(a, n)]
  | _ => []

/-- `|a| = ∏ bᵢ ^ eᵢ` with primes, constants of `S` and polynomials in these. -/
def bases (a : S.α) : List (Cx × S.α × ℤ) :=
  let part (s : ℤ) (p : Poly) : List (Cx × S.α × ℤ) :=
    let p := PP.smul (1 / PP.content p) p
    let m := PP.monoContent p
    let q := (PP.div? p [(1, m)]).getD p
    let r := (S.atoms.zip ((List.range S.consts.length).map (m.getD · 0))).filterMap fun (e, k) ↦ if k = 0 then none else some (e.1, e.2, s * k)
    let b : S.α := .ofPoly q
    if (PP.rat? q).isSome then r else (S.form b, b, s) :: r
  let c := PP.content a.1.1 / PP.content a.1.2
  let int (s : ℤ) (n : ℕ) : List (Cx × S.α × ℤ) :=
    let l := MQ.factorOver [] n
    l.dedup.map fun (p : ℕ) ↦ (.const p, S.rat p, s * l.count p)
  int 1 c.num.natAbs ++ int (-1) c.den ++ part 1 a.1.1 ++ part (-1) a.1.2

/-- `goBackOver` after roots `bᵢ ^ (1 / Nᵢ)` of the scalars in the list are adjoined; `rs` gives formulas in these for the roots in `F`. -/
def goBackWith {α : Type} (O : COps α) (q : S.α → α) (cs : List (Cx × α)) (pr : α → Cx) (rs : List (Cx × Cx)) :
    List (Cx × S.α × ℕ) → Fr S → ℕ → Cx → Cx → Cx → Cx
  | [] => goBackOver S O q (rs.filterMap (fun e ↦ (evalIn O (q ∘ S.rat) O.zero cs e.2).map (e.1, ·)) ++ cs) pr
  | (b, v, N) :: l =>
    let up (c : α) : GPoly α := if O.isZero c then [] else [c]
    let y : Cx := .root b N
    goBackWith (O.algExt (O.neg (q v) :: (List.replicate (N - 1) O.zero ++ [O.one]))) (up ∘ q)
      ((y, [O.zero, O.one]) :: cs.map fun e ↦ (e.1, up e.2)) (fun e ↦ Back.poly y (e.map pr)) rs l

/-- The constants of a parametrisation: a formula for a square root of `a`, and `goBackOver` for the field with it and with the roots in `F`. -/
def sqrtOf (a : S.α) : Cx × (Fr S → ℕ → Cx → Cx → Cx → Cx) :=
  -- `a = ± r² b`, and `b > 0` at the sample values
  let (r, b) := S.square a
  let b := if S.neg? b then -b else b
  let one := S.isOne b
  let y : Cx := .root (S.form b) 2
  let rt : Cx := if one then .const 1 else y
  -- the roots, those of positive scalars through roots of their factors
  let plan (F : Cx) : List (Cx × Cx) × List (Cx × S.α × ℕ) :=
    let l := ((if one then [] else [(S.form b, 2)]) ++ constRoots F).dedup.filterMap fun (c, n) ↦ do
      if n = 0 ∨ maxPow < n ∨ (S.atoms.any (·.1 = (RealForm.CExpr.root c n : Cx))) then none else
      let c' ← evalIn S.O S.rat 0 S.atoms c
      if S.O.isZero c' || S.neg? c' then none else some ((.root c n : Cx), n, bases S c')
    let bs := l.flatMap fun (_, n, l) ↦ l.map fun (b, v, e) ↦ (b, v, n / Nat.gcd n e.natAbs)
    let N (b : Cx) : ℕ := bs.foldl (fun N e ↦ if e.1 = b then N.lcm e.2.2 else N) 1
    let one : Cx := .const 1
    (l.map fun (c, n, l) ↦ (c, l.foldl (fun p (b, _, e) ↦
        let k := N b * e.natAbs / n
        let z := if N b = 1 then Back.pow b k else Back.pow (.root b (N b)) k
        if 0 ≤ e then Back.mul p z else Back.div p z) one),
      ((bs.map (·.1)).dedup.filterMap fun b ↦ if N b = 1 then none else (bs.find? (·.1 = b)).map fun e ↦ (b, e.2.1, N b)))
  if !S.neg? a then (Back.mul (S.form r) rt, fun W n y v F ↦ let (rs, l) := plan F; goBackWith S S.O id [] S.form rs l W n y v F)
  else (Back.mul (S.form r) (Back.mul .I rt), fun W n y v F ↦
    let (rs, l) := plan F
    let up (c : S.α) : GPoly S.α := if S.O.isZero c then [] else [c]
    goBackWith S (S.O.algExt [S.O.one, S.O.zero, S.O.one]) up [(.I, [S.O.zero, S.O.one]), (.exp (.mul (.mul (.const (1 / 2)) .I) .pi), [S.O.zero, S.O.one])]
      (fun e ↦ Back.poly .I (e.map S.form)) rs l W n y v F)

/-- A curve `yⁿ = w(x)` in one variable `v`: `x` and `y` in `v`, `dx/dv`, and `v` in `x` for a formula for `y`. -/
structure Param where
  x : Cx
  dx : Cx
  y : Cx
  back : Cx → Cx
  /-- The square root of this scalar may occur in the three formulas. -/
  a : S.α := 1

/-- The fraction `N / D` of polynomials in `v` and its derivative. -/
def quot (N D : List Cx) : Cx × Cx :=
  let der (p : List Cx) := (p.zipIdx.map fun (a, i) ↦ Back.mul (.const i) a).tail
  let e := Back.poly .var
  (Back.div (e N) (e D), Back.div (Back.addC (Back.mul (e (der N)) (e D)) (Back.negC (Back.mul (e N) (e (der D))))) (Back.pow (e D) 2))

/-- **A parametrisation of `yⁿ = w(x)`** if, up to `n`-th powers, `w` is one linear factor, a quotient of two, or a quadratic polynomial with `n = 2`.
For an irreducible quadratic polynomial this uses the square root of its first coefficient. -/
def param? (n : ℕ) (w : Fr S) : Option (Param S) :=
  let (c, l) := factors S w
  let T := l.foldl (fun t e ↦ (frO S).mul t (frZPow S (frPoly S e.1) (e.2 / (n : ℤ)))) (frO S).one
  let live := (l.map fun e ↦ (e.1, (e.2 % (n : ℤ)).toNat)).filter (·.2 ≠ 0)
  match live with
  | [(q, r)] => if q.length = 2 then linear c r (frPoly S q) T else if q.length = 3 ∧ n = 2 then conic c q T else none
  | [(q₁, r₁), (q₂, r₂)] => if q₁.length = 2 ∧ q₂.length = 2 ∧ r₁ + r₂ = n then linear c r₁ (q₁, q₂) ((frO S).mul T (frPoly S q₂)) else none
  | _ => none
where
  -- `yⁿ = c (q₁/q₂)ʳ Tⁿ`; `v = yᵃ (q₂/q₁)ᵏ T⁻ᵃ` with `a r = 1 + k n`
  linear (c : S.α) (r : ℕ) (q : Fr S) (T : Fr S) : Option (Param S) := do
    let a ← (List.range n).find? fun a ↦ a * r % n = 1 % n
    let k := a * r / n
    let (s₁, s₂, t) := (q.1.getD 0 0, q.2.getD 0 0, if q.2.length = 2 then (1 : S.α) else 0)
    -- `z = c⁻ᵃ vⁿ`, `x = (s₁ − s₂ z) / (t z − 1)`
    let z := 1 / S.pow c a
    let vn (b d : S.α) : List Cx := S.form b :: (List.replicate (n - 1) (.const 0) ++ [S.form d])
    let (x, dx) := quot (vn s₁ (-s₂ * z)) (if S.O.isZero t then [.const (-1)] else vn (-1) (t * z))
    let y := Back.mul (Back.mul (S.form (1 / S.pow c k)) (Back.pow .var r)) (subst x (fun _ ↦ none) (ofFr S T))
    return { x, dx, y, back := fun y ↦ Back.mul (ofFr S ((frO S).mul (frPow S ((frO S).inv q) k) (frPow S ((frO S).inv T) a))) (Back.pow y a) }
  -- `y² = c q T²`
  conic (c : S.α) (q : GPoly S.α) (T : Fr S) : Option (Param S) :=
    let (a, b, d) := (c * q.getD 2 0, c * q.getD 1 0, c * q.getD 0 0)
    -- `v = y / T + s x` with `s² = a`
    let s := (sqrtOf S a).1
    let (x, dx) := quot [S.form (-d), .const 0, .const 1] [S.form b, Back.mul (.const 2) s]
    some ⟨x, dx, Back.mul (Back.addC .var (Back.negC (Back.mul s x))) (subst x (fun _ ↦ none) (ofFr S T)),
      fun y ↦ Back.addC (Back.div y (ofFr S T)) (Back.mul s .var), a⟩

/-- **The variable of a parametrisation** of the curve of a root in the integrand. -/
def rootChange (f : Cx) : Option Change :=
  (({} : Info).collect f).roots.findSome? fun (w, n) ↦ do
    if n < 2 ∨ maxPow < n then none else
    let W ← frac? S w
    let p ← param? S n W
    let g := subst p.x (fun
      | .root w' m => if w' = w ∧ m ≠ 0 ∧ n % m = 0 then some (Back.pow p.y (n / m)) else none
      | _ => none) f
    some ⟨tidy S (Back.mul g p.dx), (sqrtOf S p.a).2 W n (.root w n) (p.back (.root w n)), p.x⟩

/-! An integrand of `x` and several roots is a sum of products of roots with rational factors. If the products are powers of one, that one is a single root. -/

/-- A product of powers of the roots times a fraction. -/
abbrev Mono := List ℕ × Fr S

section Mono

variable (rs : List (Cx × ℕ × Fr S))

/-- Reduce the exponents by `yᵢ ^ nᵢ = wᵢ`. -/
def red (e : List ℕ) (a : Fr S) : Mono S :=
  (List.zipWith (fun k r ↦ k % r.2.1) e rs, (List.zipWith (fun k r ↦ frPow S r.2.2 (k / r.2.1)) e rs).foldl (frO S).mul a)

def monoAdd (l : List (Mono S)) (m : Mono S) : List (Mono S) :=
  match l with
  | [] => [m]
  | e :: l => if e.1 = m.1 then (let s := (frO S).add e.2 m.2; if (frO S).isZero s then l else (e.1, s) :: l) else e :: monoAdd l m

def monoMul (a b : List (Mono S)) : List (Mono S) :=
  (a.flatMap fun m ↦ b.map fun m' ↦ red S rs (List.zipWith (· + ·) m.1 m'.1) ((frO S).mul m.2 m'.2)).foldl (monoAdd S) []

/-- The integrand as a sum of products of roots; a denominator must be one product. -/
def monos : Cx → Option (List (Mono S))
  | .root w m => do
    let i ← rs.findIdx? (·.1 = w)
    let (_, n, _) ← rs[i]?
    if m = 0 ∨ n % m ≠ 0 then none else return [((rs.map fun _ ↦ 0).set i (n / m), (frO S).one)]
  | .add a b => do return (← monos b).foldl (monoAdd S) (← monos a)
  | .mul a b => do return monoMul S rs (← monos a) (← monos b)
  | .neg a => do return (← monos a).map fun m ↦ (m.1, (frO S).neg m.2)
  | .div a b => do
    let [(e, q)] ← monos b | none
    return monoMul S rs (← monos a) [red S rs (List.zipWith (fun k r ↦ (r.2.1 - k) % r.2.1) e rs)
      ((frO S).inv ((List.zipWith (fun k r ↦ if k = 0 then (frO S).one else r.2.2) e rs).foldl (frO S).mul q))]
  | .pow a n => do if maxPow < n then none else return n.repeat (monoMul S rs (← monos a)) (one)
  | a => do let q ← frac? S a; return if (frO S).isZero q then [] else [(rs.map fun _ ↦ 0, q)]
where
  one : List (Mono S) := [(rs.map fun _ ↦ 0, (frO S).one)]

end Mono

/-- `f = c g` with the factors `c` in which `x` does not occur. -/
def constFactor (f : Cx) : Cx × Cx :=
  if !hasVar f then (f, .const 1) else match f with
  | .mul a b => let r := constFactor a; let s := constFactor b; (Back.mul r.1 s.1, Back.mul r.2 s.2)
  | .div a b => let r := constFactor a; let s := constFactor b; (Back.div r.1 s.1, Back.div r.2 s.2)
  | .neg a => let r := constFactor a; (Back.negC r.1, r.2)
  | f => (.const 1, f)

/-- **No root for several**, if they occur in one product `U`, whose power is one of a fraction `V`: `U / V` is constant on intervals. -/
def cancelRoots (f : Cx) : Option Change := do
  let (c, f) := constFactor f
  let rs ← (({} : Info).collect f).roots.mapM fun (w, n) ↦ do return (w, n, ← frac? S w)
  if rs.length < 2 ∨ rs.any (·.2.1 < 2) then none else
  let [(g, q)] ← monos S rs f | none
  let N := (List.zipWith (fun k r ↦ r.2.1 / Nat.gcd k r.2.1) g rs).foldl Nat.lcm 1
  if N < 2 ∨ maxPow < N then none else
  let W := (List.zipWith (fun k r ↦ frPow S r.2.2 (k * N / r.2.1)) g rs).foldl (frO S).mul (frO S).one
  let (_, l) := factors S W
  if l.any fun q ↦ q.2 % (N : ℤ) ≠ 0 then none else
  let V := ofFr S (l.foldl (fun t q ↦ (frO S).mul t (frZPow S (frPoly S q.1) (q.2 / (N : ℤ)))) (frO S).one)
  let U := (List.zipWith (fun k r ↦ Back.pow (.root r.1 r.2.1) k) g rs).foldl Back.mul (.const 1)
  some ⟨tidy S (Back.mul (ofFr S q) V), fun F ↦ Back.mul (Back.mul c (Back.div U V)) F, .var⟩

/-- **One root for several**, if all products of the roots are powers of one of them. A constant factor need not be one of the scalars. -/
def joinRoots (f : Cx) : Option Change := do
  let (c, f) := constFactor f
  let rs ← (({} : Info).collect f).roots.mapM fun (w, n) ↦ do return (w, n, ← frac? S w)
  if rs.length < 2 ∨ rs.any (·.2.1 < 2) then none else
  let ms ← monos S rs f
  let ks := (ms.map (·.1)).filter (·.any (· ≠ 0))
  ks.findSome? fun g ↦ do
    let N := (List.zipWith (fun k r ↦ r.2.1 / Nat.gcd k r.2.1) g rs).foldl Nat.lcm 1
    if N < 2 ∨ maxPow < N then none else
    let W := (List.zipWith (fun k r ↦ frPow S r.2.2 (k * N / r.2.1)) g rs).foldl (frO S).mul (frO S).one
    if (((factors S W).2.map (·.2.natAbs)).foldl Nat.gcd N) ≠ 1 then none else
    -- the products are `Uʲ / c`
    let l ← ms.mapM fun (e, q) ↦ do
      let j ← (List.range N).find? fun j ↦ (red S rs (g.map (j * ·)) (frO S).one).1 = e
      return (j, (frO S).mul q ((frO S).inv (red S rs (g.map (j * ·)) (frO S).one).2))
    let U := (List.zipWith (fun k r ↦ Back.pow (.root r.1 r.2.1) k) g rs).foldl Back.mul (.const 1)
    let put (x y : Cx) := l.foldl (fun s (j, q) ↦ Back.addC s (Back.mul (subst x (fun _ ↦ none) (ofFr S q)) (Back.pow y j))) (.const 0)
    match param? S N W with
    | some p => some ⟨tidy S (Back.mul c (Back.mul (put p.x p.y) p.dx)), (sqrtOf S p.a).2 W N U (p.back U), p.x⟩
    | none =>
      let r : Cx := .root (ofFr S W) N
      some ⟨Back.mul c (put .var r), subst .var fun a ↦ if a = r then some U else none, .var⟩

/-- The exponents with a coefficient `≠ 0`. -/
def expsOf (l : GPoly S.α) : List ℤ := l.zipIdx.filterMap fun (c, i) ↦ if S.O.isZero c then none else some (i : ℤ)

/-- The common factor of the gaps between the exponents in the polynomials of a formula. -/
def gaps (f : Cx) : ℕ :=
  match frac? S f with
  | some (p, q) => Nat.gcd (gap (expsOf S p)) (gap (expsOf S q))
  | none => match f with
    | .add a b | .mul a b | .div a b => Nat.gcd (gaps a) (gaps b)
    | .neg a | .pow a _ | .root a _ | .exp a | .log a | .fn _ a => gaps a
    | _ => 0
where
  gap (l : List ℤ) : ℕ := l.foldl (fun (g : ℕ) i ↦ Int.gcd g (i - l.headD 0)) 0

/-- `(k, h)` with `f = xᵏ h(xᵍ)` and `0 ≤ k < g`. -/
def inPow (g : ℕ) (f : Cx) : Option (ℕ × Cx) :=
  if !hasVar f then some (0, f) else
  match frac? S f with
  | some (p, q) => do
    let (i, p) ← sub p
    let (j, q) ← sub q
    if i < j then return (i + g - j, ofFr S ((frO S).mul (p, q) ([1], [0, 1]))) else return (i - j, ofFr S (p, q))
  | none => match f with
    | .add a b => do
      let (i, a) ← inPow g a
      let (j, b) ← inPow g b
      if i = j then return (i, .add a b) else none
    | .mul a b => do
      let (i, a) ← inPow g a
      let (j, b) ← inPow g b
      if i + j < g then return (i + j, .mul a b) else return (i + j - g, .mul .var (.mul a b))
    | .div a b => do
      let (i, a) ← inPow g a
      let (j, b) ← inPow g b
      if i < j then return (i + g - j, .div a (.mul .var b)) else return (i - j, .div a b)
    | .neg a => do let (i, a) ← inPow g a; return (i, .neg a)
    | .pow a n => do let (i, a) ← inPow g a; return (i * n % g, .mul (.pow .var (i * n / g)) (.pow a n))
    | .root a n => do let (i, a) ← inPow g a; if i = 0 then return (0, .root a n) else none
    | .exp a => do let (i, a) ← inPow g a; if i = 0 then return (0, .exp a) else none
    | .log a => do let (i, a) ← inPow g a; if i = 0 then return (0, .log a) else none
    | _ => none
where
  /-- `p = xⁱ s(xᵍ)` -/
  sub (p : GPoly S.α) : Option (ℕ × GPoly S.α) :=
    let i := ((expsOf S p).headD 0).toNat % g
    if (expsOf S p).all fun e ↦ (e - i) % g = 0 then some (i, (p.zipIdx.filter fun e ↦ e.2 % g = i).map (·.1)) else none

/-- **`u = xᵍ`** for an integrand `x ^ (g - 1) h(xᵍ)`. -/
def powChange (f : Cx) : Option Change := do
  let n := gaps S f
  ((List.range (min n maxPow + 1)).reverse.filter fun g ↦ 2 ≤ g ∧ n % g = 0).findSome? fun g ↦ do
    let (k, h) ← inPow S g f
    if k + 1 = g then some ⟨tidy S (.mul (.const (1 / g)) h), subst (.pow .var g) fun _ ↦ none, .root .var g⟩ else none

/-- Does `x` occur outside of exponentials? -/
def bare : Cx → Bool
  | .var => true
  | .exp _ | .const _ | .I | .pi => false
  | .add a b | .mul a b | .div a b => bare a || bare b
  | .neg a | .pow a _ | .root a _ | .log a | .fn _ a => bare a

/-- The factor `c` of `x` in `c x + d`. -/
def slope? : Cx → Option Cx
  | .var => some (.const 1)
  | .add a b => do return Back.addC (← slope? a) (← slope? b)
  | .neg a => do return Back.negC (← slope? a)
  | .mul a b => if !hasVar a then do return Back.mul a (← slope? b) else if !hasVar b then do return Back.mul b (← slope? a) else none
  | .div a b => if hasVar b then none else do return Back.div (← slope? a) b
  | a => if hasVar a then none else some (.const 0)

/-- **`u` is an exponential of `c x + d`**, if `x` occurs in powers of it only. -/
def expChange (f : Cx) : Option Change := do
  if bare f then none else
  let [(v, q)] := (({} : Info).collect f).exps | none
  let c ← slope? v
  let g := subst .var (fun
    | .exp a =>
      let (q', v') := split a
      if v' = v then
        let k := (q' / q).num
        some (if 0 ≤ k then Back.pow .var k.natAbs else Back.div (.const 1) (Back.pow .var k.natAbs))
      else none
    | _ => none) f
  some ⟨tidy S (Back.div g (Back.mul (Back.mul (.const q) c) .var)), subst (.exp (.mul (.const q) v)) fun
    -- `log uᵏ`
    | .log .var => some (Back.mul (.const q) v)
    | .log (.pow .var k) => some (Back.mul (.const (k * q)) v)
    | _ => none,
    Back.div (Back.addC (Back.div (.log .var) (.const q)) (Back.negC (subst (.const 0) (fun _ ↦ none) v))) c⟩

/-- The arguments of the logarithms. -/
def logArgs : Cx → List Cx
  | .log a => [a]
  | .add a b | .mul a b | .div a b => logArgs a ++ logArgs b
  | .neg a | .pow a _ | .root a _ | .exp a | .fn _ a => logArgs a
  | _ => []

/-- `f = q g` with `q` a product of fractions of polynomials. -/
def rational : Cx → Fr S × Cx
  | .mul a b => let r := rational a; let s := rational b; ((frO S).mul r.1 s.1, Back.mul r.2 s.2)
  | .div a b => let r := rational a; let s := rational b; ((frO S).mul r.1 ((frO S).inv s.1), Back.div r.2 s.2)
  | .neg a => let r := rational a; ((frO S).neg r.1, r.2)
  | a => match frac? S a with
    | some q => if (frO S).isZero q then ((frO S).one, a) else (q, .const 1)
    | none => ((frO S).one, a)

/-- **`u = log (c x ^ k)`**, for the integrand `g(u) / x`. -/
def logChange (f : Cx) : Option Change := do
  let v :: vs := logArgs f | none
  if vs.any (· ≠ v) then none else
  -- `x v′ / v = k`
  let (p, q) ← frac? S v
  let k := (p.length : ℚ) - q.length
  if k = 0 ∨ (p.filter (!S.O.isZero ·)).length ≠ 1 ∨ (q.filter (!S.O.isZero ·)).length ≠ 1 then none else
  let (c, g) := rational S f
  let c' := (frO S).mul c (frPoly S [0, 1])
  if !(frO S).isZero ((frO S).add c' ((frO S).neg (frPoly S [c'.1.getD 0 0 / c'.2.getD 0 1]))) then none else
  -- `π` is a number that does not cancel
  if hasVar (subst .var (fun a ↦ if a = .log v then some .pi else none) g) then none else
  let g := subst .var (fun a ↦ if a = .log v then some .var else none) g
  -- `v = a xᵏ`
  let a := (p.find? (!S.O.isZero ·)).getD 1 / (q.find? (!S.O.isZero ·)).getD 1
  let r := Back.mul (.exp (Back.mul (.const (1 / k)) .var)) (.exp (Back.mul (.const (-1 / k)) (.log (S.form a))))
  some ⟨tidy S (Back.mul (Back.div (S.form (c'.1.getD 0 0 / c'.2.getD 0 1)) (.const k)) g), subst (.log v) fun _ ↦ none, if S.isOne a then .exp (Back.mul (.const (1 / k)) .var) else r⟩

/-- Is the curve `yⁿ = w(x)` irreducible of genus at least `1`? (Riemann–Hurwitz.) -/
def genusPos (n : ℕ) (w : Fr S) : Bool :=
  let l := (factors S w).2
  let inf := (l.map fun e ↦ e.2 * ((e.1.length - 1 : ℕ) : ℤ)).sum
  let ram (m : ℤ) : ℤ := n - Int.gcd n m
  (l.map (·.2.natAbs)).foldl Nat.gcd n = 1 && decide (0 < (l.map fun e ↦ ram e.2 * ((e.1.length - 1 : ℕ) : ℤ)).sum + ram inf - 2 * n + 2)

/-- A formula as a sum of rational multiples. -/
def linear : Cx → List (ℚ × Cx)
  | .add a b => linear a ++ linear b
  | .neg a => (linear a).map fun e ↦ (-e.1, e.2)
  | .mul (.const c) a => (linear a).map fun e ↦ (c * e.1, e.2)
  | .mul a (.const c) => (linear a).map fun e ↦ (c * e.1, e.2)
  | .div a (.const c) => (linear a).map fun e ↦ (c⁻¹ * e.1, e.2)
  | a => [(1, a)]

/-- `exp (Σ qᵢ aᵢ)`, with `exp (q log b)` as a power of a root of `b`. The root has index `1` for an integer `q`; without `strict` it is left out. -/
def expSum (strict : Bool) : List (ℚ × Cx) → Cx
  | [] => .const 1
  | (q, .log b) :: l =>
    let p := .pow (if q.den = 1 ∧ !strict then b else .root b q.den) q.num.natAbs
    .mul (if 0 ≤ q then p else .div (.const 1) p) (expSum strict l)
  | (q, a) :: l => .mul (.exp (.mul (.const q) a)) (expSum strict l)

/-- Write `exp (q log a + …)` as `a ^ q exp (…)` for rational `q`, with principal roots. -/
def expLog (strict : Bool) : Cx → Cx
  | .exp a =>
    let a := expLog strict a
    if (linear a).any fun e ↦ match e.2 with | .log _ => true | _ => false then expSum strict (linear a) else .exp a
  | .add a b => .add (expLog strict a) (expLog strict b)
  | .mul a b => .mul (expLog strict a) (expLog strict b)
  | .div a b => .div (expLog strict a) (expLog strict b)
  | .neg a => .neg (expLog strict a)
  | .pow a n => .pow (expLog strict a) n
  | .root a n => .root (expLog strict a) n
  | .log a => .log (expLog strict a)
  | a => a

/-- Change the variable as long as this removes roots, all exponentials or a logarithm. -/
def changesFrom : ℕ → Change → Change
  | 0, c => c
  | fuel + 1, c => match (((powChange S c.f <|> (cancelRoots S c.f <|> joinRoots S c.f)) <|> rootChange S c.f) <|> expChange S c.f) <|> logChange S c.f with
    | some c' => changesFrom fuel ⟨c'.f, c.back ∘ c'.back, comp c'.x c.x⟩
    | none => c

end Scalars

/-- The formula with its roots of fractions of polynomials in front, so that their steps come before exponentials and logarithms. -/
def rootsFirst (f : Cx) : Cx :=
  let S := Scal.of f
  (({} : Info).collect f).roots.foldr (fun (w, n) g ↦ if (frac? S w).isSome then .add (.mul (.const 0) (.root w n)) g else g) f

/-! ### Trigonometric and hyperbolic functions as the variable

An integrand in `u = exp z` can have a root of genus `≥ 1` in `u` and be simpler in `t = sin`, `cos` or `tan (z/2)`, with `z` divided by `i` first if it is imaginary. In the
first two cases `u = A + B w` with `w² = W(t)`, and the integrand has to be an odd function of `w`, as `dt = ± w dz`. -/

/-- Does `i` occur? -/
def hasI : Cx → Bool
  | .I => true
  | .add a b | .mul a b | .div a b => hasI a || hasI b
  | .neg a | .pow a _ | .root a _ | .exp a | .log a | .fn _ a => hasI a
  | _ => false

/-- A new variable `t` for `u = A + B w`, `w² = W`. -/
structure Trig where
  A : Cx
  B : Cx
  W : Cx
  /-- `f du = g · jac dt` for `f u = g w`, or `f u = g` if `odd` is `false`. -/
  jac : Cx
  odd : Bool
  /-- `t` in `u`. -/
  t : Cx

/-- `sin`, `cos` and `tan (z/2)` for `u = exp (i z)`; `sinh`, `cosh` and `tanh (z/2)` for `u = exp z`. -/
def trigs (im : Bool) : List Trig :=
  let u : Cx := .var
  let t : Cx := .var
  let one : Cx := .const 1
  let v : Cx := .div one u
  let sq : Cx := .pow t 2
  if im then
    [⟨.mul .I t, one, .add one (.neg sq), .I, true, .div (.add u (.neg v)) (.mul (.const 2) .I)⟩,
     ⟨t, .I, .add one (.neg sq), .neg .I, true, .div (.add u v) (.const 2)⟩,
     ⟨.div (.add one (.mul .I t)) (.add one (.neg (.mul .I t))), .const 0, one, .div (.mul (.const 2) .I) (.add one sq), false,
      .neg (.mul .I (.div (.add u (.const (-1))) (.add u one)))⟩]
  else
    [⟨t, one, .add one sq, one, true, .div (.add u (.neg v)) (.const 2)⟩,
     ⟨t, one, .add sq (.const (-1)), one, true, .div (.add u v) (.const 2)⟩,
     ⟨.div (.add one t) (.add one (.neg t)), .const 0, one, .div (.const 2) (.add one (.neg sq)), false, .div (.add u (.const (-1))) (.add u one)⟩]

section Conv

/-- The scalars of `f` with `i` in front, as one more indeterminate; `redI` uses `i² = −1`. -/
def scalI (f : Cx) : Scal := ⟨.I :: (Scal.constsOf f).dedup⟩

abbrev FlI (f : Cx) : Type := Scal.Fr ((scalI f).consts.length + 1)

/-- Use `i² = −1`, also to take `i` out of the denominator. -/
def redI {f : Cx} (a : FlI f) : FlI f :=
  let n := Flat.baseQ.R.length
  let sort (p : Poly) : Poly := PP.add [] (PP.mul PP.one p)
  let r (p : Poly) : Poly := sort (p.map fun (c, m) ↦
    let e := m.getD n 0
    if e < 2 then (c, m) else (if e / 2 % 2 = 0 then c else -c, m.set n (e % 2)))
  let conj (p : Poly) : Poly := p.map fun (c, m) ↦ (if m.getD n 0 % 2 = 0 then c else -c, m)
  let (p, q) := (r a.1.1, r a.1.2)
  if q.any (·.2.getD n 0 ≠ 0) then .pack (Frac.mk (r (PP.mul p (sort (conj q)))) (r (PP.mul q (sort (conj q))))) else .pack (Frac.mk p q)

/-- An element in lowest terms as a formula. -/
def outI {f : Cx} (a : FlI f) : Cx :=
  if (Scal.ops _).isZero a then .const 0 else let q := Flat.split a; ofFr (scalI f) (monicDen (scalI f).O q.1 q.2)

/-- Collect the rational factors, so that `i / i` cancels. -/
def collectI (f : Cx) : Cx :=
  let r := rational (scalI f) f
  match flat? (scalI f) (ofFr (scalI f) r.1) with
  | some q => Back.mul (outI (redI q)) r.2
  | none => f

variable (F : Cx) (A B W : FlI F)

/-- `(a, b)` for `p(A + B w) = a + b w`. -/
def pairPoly (p : GPoly (scalI F).α) : FlI F × FlI F :=
  let O := Scal.ops ((scalI F).consts.length + 1)
  p.reverse.foldl (fun (a, b) c ↦
    (redI (O.add (O.add (O.mul a A) (O.mul (O.mul b B) W)) c.up), redI (O.add (O.mul a B) (O.mul b A)))) (O.zero, O.zero)

/-- `(g, odd)` with `f(A + B w) = g(t)`, or `g(t) w` if `odd`. -/
def conv (f : Cx) : Option (Cx × Bool) :=
  let O := Scal.ops ((scalI F).consts.length + 1)
  if !hasVar f then some (f, false) else
  match frac? (scalI F) f with
  | some (p, q) =>
    let (a, b) := pairPoly F A B W p
    let (c, d) := pairPoly F A B W q
    let n := redI (O.add (O.mul c c) (O.neg (O.mul (O.mul d d) W)))
    if O.isZero n then none else
    let x := redI (O.add (O.mul a c) (O.neg (O.mul (O.mul b d) W)))
    let y := redI (O.add (O.mul b c) (O.neg (O.mul a d)))
    if O.isZero y then some (outI (redI (O.mul x (O.inv n))), false) else if O.isZero x then some (outI (redI (O.mul y (O.inv n))), true) else none
  | none => match f with
    | .add a b => do
      let (a, i) ← conv a
      let (b, j) ← conv b
      if i = j then return (.add a b, i) else none
    | .mul a b => do
      let (a, i) ← conv a
      let (b, j) ← conv b
      return (if i && j then .mul (.mul a b) (outI W) else .mul a b, i != j)
    | .div a b => do
      let (a, i) ← conv a
      let (b, j) ← conv b
      return (if !i && j then .div a (.mul b (outI W)) else .div a b, i != j)
    | .neg a => do let (a, i) ← conv a; return (.neg a, i)
    | .pow a n => do
      let (a, i) ← conv a
      return (if i then .mul (.pow a n) (.pow (outI W) (n / 2)) else .pow a n, i && n % 2 = 1)
    | .root a n => do let (a, i) ← conv a; if i then none else return (.root a n, false)
    | .exp a => do let (a, i) ← conv a; if i then none else return (.exp a, false)
    | .log a => do let (a, i) ← conv a; if i then none else return (.log a, false)
    | _ => none

end Conv

/-- The integrand `c.f`, in the variable `u`, in the variable `t` of `T`. -/
def trigChange (T : Trig) (c : Change) : Option Change := do
  let F := .mul c.f .var
  let r := rational (scalI F) F
  let F := .mul (ofFr (scalI F) r.1) r.2
  let A ← flat? (scalI F) T.A
  let B ← flat? (scalI F) T.B
  let W ← flat? (scalI F) T.W
  let (g, odd) ← conv F (redI A) (redI B) (redI W) F
  if odd ≠ T.odd then none else
  some ⟨collectI (.mul T.jac g), c.back ∘ subst T.t fun _ ↦ none, comp (.add T.A (.mul T.B (.root T.W 2))) c.x⟩

/-- Has a root a curve of genus `≥ 1`, or a radicand that is no fraction of polynomials? Radicands with `i` are also read in `x / i`, where
`1 + sin` has no `i`: the squares in it show only then. -/
def hard (f : Cx) : Bool :=
  let S := Scal.of f
  let pos (n : ℕ) (w : Cx) : Bool := ((flat? (scalI f) w).map fun w ↦
    let q := Flat.split (redI w)
    !(Scal.ops _).isZero w && genusPos (scalI f) n (monicDen (scalI f).O q.1 q.2)).getD true
  (({} : Info).collect f).roots.any fun (w, n) ↦ match frac? S w with
    | some w => genusPos S n w
    | none => pos n w && pos n (comp (.mul .I .var) w)

/-- The changes of the variable for a formula. If a curve of genus `≥ 1` is left, or for several roots over one
exponential, trigonometric functions are tried as the variable. -/
def changes (f : Cx) : Change :=
  let g := expLog false f
  let S := Scal.of g
  let g := if g = f then f else tidy S g
  let c := changesFrom S 8 ⟨g, id, .var⟩
  let new := do
    let [(v, _)] := (({} : Info).collect g).exps | none
    let u ← expChange S g
    if !hard c.f ∧ ((({} : Info).collect g).roots.length < 2 ∨ (({} : Info).collect u.f).roots.length < 2 ∨ (cancelRoots S u.f).isSome) then none else
    (trigs (hasI v)).findSome? fun T ↦ do
      let d ← trigChange T u
      let S := Scal.of d.f
      let d := changesFrom S 8 { d with f := tidy S d.f }
      if hard d.f then none else some d
  new.getD c

section

variable (S : Scal)

/-- Roots of `n`-th powers written without the root, up to a factor of modulus `1`: a simpler change of the variable, not the same function. -/
def clean : Cx → Cx
  | .root a n =>
    let a := clean a
    match frac? S a with
    | some w =>
      let (c, l) := factors S w
      if n ≠ 0 ∧ l.all fun e ↦ e.2 % (n : ℤ) = 0 then
        Back.mul (if S.isOne c then .const 1 else .root (S.form c) n) (ofFr S (l.foldl (fun t e ↦ (frO S).mul t (frZPow S (frPoly S e.1) (e.2 / (n : ℤ)))) (frO S).one))
      else .root a n
    | none => .root a n
  | .pow a n => match clean a with
    | .root b m => if m ≠ 0 ∧ n % m = 0 then Back.pow b (n / m) else .pow (.root b m) n
    | a => Back.pow a n
  | .add a b => Back.addC (clean a) (clean b)
  | .mul a b => Back.mul (clean a) (clean b)
  | .div a b => Back.div (clean a) (clean b)
  | .neg a => Back.negC (clean a)
  | .exp a => .exp (clean a)
  | .log a => .log (clean a)
  | a => a

/-- `v` followed by parametrisations, one for each root of a fraction of polynomials that is left in `f(v)` or in `v`: after `changes` a product of several
roots may be rational although the roots are not. -/
def rationalize (f : Cx) : ℕ → Cx → Cx
  | 0, v => v
  | fuel + 1, v =>
    let v := tidy S (clean S v)
    match (({} : Info).collect (tidy S (.add v (comp v f)))).roots.findSome? fun (w, n) ↦ do param? S n (← frac? S w) with
    | some p => rationalize f fuel (comp p.x v)
    | none => v

end

/-- The old variable in the new one, for `pulled`. -/
def pulledVar (f : Cx) : Cx := rationalize (Scal.of f) (expLog true f) 4 (changes f).x

/-- **The formula whose verdict holds for `f`**: `f(v) v′` for the change `v = pulledVar f` that `changes` finds (`decideHere_pulled`). -/
def pulled (f : Cx) : Cx := rootsFirst (pull (pulledVar f) (expLog true f))

end VerifiedRisch.Formula
