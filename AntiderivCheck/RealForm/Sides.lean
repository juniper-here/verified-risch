import AntiderivCheck.RealForm.ReIm

/-!
# The intervals between branch points

A root changes from a real to an imaginary value, and a log gets or loses `iπ`, where its argument changes sign. All real points where an
argument in an expression changes sign, taken together, cut the real line into intervals: `k` points into `k + 1`. `intervals` picks one
rational point in each, and `agree` compares two values there. Untrusted: this only says which form is preferred.
-/

namespace AntiderivCheck.RealForm

open Expr

set_option linter.unusedSectionVars false
variable [ParVal]

/-- The expressions whose sign decides about principal values. -/
def signArgs : Expr → List Expr
  | const _ | var | pi => []
  | add a b | mul a b => signArgs a ++ signArgs b
  | div a b => signArgs a ++ signArgs b
  | neg a | pow a _ | exp a => signArgs a
  | log a | root a _ => a :: signArgs a
  | fn .artanh a | fn .arcsin a => add (const 1) (neg (pow a 2)) :: signArgs a
  | fn _ a => signArgs a

namespace Sides

def bisect (p : Float → Float) (a b : Float) : Float :=
  ((List.range 80).foldl (fun (ab : Float × Float) _ =>
    let m := (ab.1 + ab.2) / 2
    if (p ab.1 < 0) = (p m < 0) then (m, ab.2) else (ab.1, m)) (a, b)).1

/-- The real roots of a polynomial, coefficients from the constant one up: one between neighbouring roots of the derivative, or at such a
root. -/
def polyRoots (c : List Float) : List Float := go c.length (List.rdropWhile (· == 0) c)
where
  go : ℕ → List Float → List Float
    | 0, _ => []
    | n + 1, c => if c.length < 2 then [] else
      let p (x : Float) : Float := c.foldr (fun a s => a + x * s) 0
      let size (x : Float) : Float := c.foldr (fun a s => a.abs + x.abs * s) 0
      let lead := (c.getLastD 1).abs
      let B := 2 + c.foldl (fun m a => if m < a.abs / lead then a.abs / lead else m) 0
      let l := go n ((c.zipIdx.drop 1).map fun ai => ai.1 * ai.2.toFloat)
      let zero (x : Float) : Bool := (p x).abs ≤ 1e-11 * size (x.abs + 1e-6)
      let l' := -B :: l ++ [B]
      (l'.zip (l'.drop 1)).flatMap fun ab =>
        (if ab.1 ≠ -B && zero ab.1 then [ab.1] else
          if !zero ab.2 && ((p ab.1 < 0) ≠ (p ab.2 < 0) : Bool) then [bisect p ab.1 ab.2] else [])

/-- The simplest rational number between `a` and `b`. -/
def simplest : ℕ → Float → Float → ℚ
  | 0, a, _ => a.floor.toInt64.toInt
  | n + 1, a, b =>
    if a < 0 ∧ 0 < b then 0 else if b ≤ 0 then -pos n (-b) (-a) else pos n a b
where
  pos : ℕ → Float → Float → ℚ
    | 0, a, _ => a.ceil.toInt64.toInt
    | n + 1, a, b =>
      let k := a.floor
      if k + 1 < b then (k + 1).toInt64.toInt else
        (k.toInt64.toInt : ℚ) + if a == k then 1 / pos n (1 / (b - k)) (1 / (b - k) + 2) else 1 / pos n (1 / (b - k)) (1 / (a - k))

end Sides

/-- `e` with numbers for some of its parameters. -/
def setPars (v : ℕ → Option ℚ) : Expr → Expr
  | .add a b => .add (setPars v a) (setPars v b)
  | .mul a b => .mul (setPars v a) (setPars v b)
  | .div a b => .div (setPars v a) (setPars v b)
  | .neg a => .neg (setPars v a)
  | .pow a n => .pow (setPars v a) n
  | .root a n => .root (setPars v a) n
  | .log a => .log (setPars v a)
  | .exp a => .exp (setPars v a)
  | .fn (.par i) a => (v i).elim (.fn (.par i) a) .const
  | .fn f a => .fn f (setPars v a)
  | e => e

open Sides in
/-- All real points where an expression in `l` changes sign or vanishes. For one that is no quotient of polynomials, the sign changes on a grid:
between `-20` and `20` in steps of `1/20`, and outside, unless it is periodic, in growing steps up to `3 · 10⁷`. Parameters are numbers near
their values. -/
def branchPoints (l : List Expr) : List Float :=
  let one (e : Expr) : List Float :=
    let e := setPars (fun i => (parNear i).map fun n => (n : ℚ) / 10 ^ 6) e
    match toRF [var] e with
    | some (n, d) =>
      let f (p : Poly) : List Float := polyRoots ((PP.coeffs 0 p).map fun c => ratF ((PP.rat? c).getD 0))
      f n ++ f d
    | none =>
      let g := (List.range 801).map fun i => i.toFloat / 20 - 20.013
      let far := if e.hasFn fun f => f = .sin || f = .cos then [] else (List.range 200).map fun i => 20.013 * Float.exp (i.toFloat / 14)
      let g := (far.reverse.map fun x => -x) ++ g ++ far
      (g.zip (g.drop 1)).filterMap fun ab =>
        let u := evalF ab.1 e
        let v := evalF ab.2 e
        if u - u == 0 && v - v == 0 && ((u < 0) ≠ (v < 0) : Bool) then some (bisect (evalF · e) ab.1 ab.2) else none
  let l := (l.dedup.flatMap one).mergeSort (· ≤ ·)
  l.foldr (fun a acc => match acc with
    | b :: _ => if b - a < 1e-9 * (1 + a.abs) then acc else a :: acc
    | [] => [a]) []

/-- One rational point in each interval between the branch points in `l`. -/
def intervals (l : List Expr) : List ℚ :=
  match branchPoints l with
  | [] => [1]
  | b@(a :: r) => simplest 30 (a - 2) (a - 0.5) :: (b.zip r).map (fun ab =>
      let w := (ab.2 - ab.1) / 4
      -- not `0`, which is a pole more often than another point
      if ab.1 + w < 0 ∧ 0 < ab.2 - w then simplest 30 ((ab.2 - w) / 3) (ab.2 - w) else simplest 30 (ab.1 + w) (ab.2 - w)) ++
    [let z := b.getLastD a; simplest 30 (z + 0.5) (z + 2)]
where simplest := Sides.simplest

/-! ### Numbers -/

/-- The complex number `(re + i im) 2ⁿ` in floating point, with a bound `e 2ⁿ` for its rounding error, roughly. The exponent is kept apart, so that
`exp 1000` and its square have a value. -/
structure CF where
  re : Float
  im : Float
  e : Float
  n : Int

namespace CF

def real (r : Float) : CF := ⟨r, 0, 0, 0⟩

/-- The same number with the exponent `k`. -/
def shift (k : Int) (a : CF) : CF := let c (r : Float) := r.scaleB (a.n - k); ⟨c a.re, c a.im, c a.e, k⟩

/-- The largest part below `1` and at least `1 / 2`. A part that is only rounding is `0`, so that a real number lies on a cut and not beside it. -/
def tidy (z : CF) : CF :=
  let c (r : Float) := if r.abs ≤ z.e then 0 else r
  let z := { z with re := c z.re, im := c z.im }
  z.shift (z.n + (max (max z.re.abs z.im.abs) z.e).frExp.2)

/-- The relative error of one operation. -/
def eps : Float := 1e-15

/-- `|a|`, and its error, without `2ⁿ`. -/
def abs (a : CF) : Float := Float.sqrt (a.re * a.re + a.im * a.im)

def isZero (a : CF) : Bool := a.re == 0 && a.im == 0

def add (a b : CF) : CF :=
  if a.isZero && a.e == 0 then b else if b.isZero && b.e == 0 then a else
    let k := max a.n b.n
    let a := a.shift k
    let b := b.shift k
    tidy ⟨a.re + b.re, a.im + b.im, a.e + b.e + eps * (a.abs + b.abs), k⟩
def mul (a b : CF) : CF :=
  tidy ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re, a.abs * b.e + b.abs * a.e + a.e * b.e + eps * a.abs * b.abs, a.n + b.n⟩
def neg (a : CF) : CF := ⟨-a.re, -a.im, a.e, a.n⟩
def scale (c : Float) (a : CF) : CF := ⟨c * a.re, c * a.im, c.abs * a.e, a.n⟩
/-- `i a`. -/
def turn (a : CF) : CF := ⟨-a.im, a.re, a.e, a.n⟩
/-- Without a value at `0`. -/
def inv (a : CF) : CF := let r := a.abs * a.abs; tidy ⟨a.re / r, -a.im / r, a.e / r + eps / a.abs, -a.n⟩
def ln2 : Float := 0.6931471805599453
def exp (a : CF) : CF :=
  let a := a.shift 0
  let k := (a.re / ln2).floor
  let r := Float.exp (a.re - k * ln2)
  if a.re.abs < 1e15 then tidy ⟨r * Float.cos a.im, r * Float.sin a.im, r * (a.e + eps * (1 + a.abs)), k.toInt64.toInt⟩ else real (0 / 0)
/-- `+ 0` turns `-0` into `0`: the angle of a negative number is `π`. -/
def log (a : CF) : CF :=
  let l := Float.log a.abs + Float.ofInt a.n * ln2
  ⟨l, Float.atan2 (a.im + 0) a.re, a.e / a.abs + eps * (1 + l.abs), 0⟩
/-- `a ^ c` for `0 < c`. -/
def rpow (a : CF) (c : Float) : CF :=
  if !a.isZero then exp (scale c (log a)) else if a.e == 0 then a else
    -- the root of the error
    let r := exp (scale c (log ⟨a.e, 0, 0, a.n⟩))
    ⟨0, 0, r.re, r.n⟩

/-- `evalC e x`. A function that is not elementary gets a stand-in with the same symmetries: an identity between `F′` and `f` treats it as an
unknown. -/
def eval (x : Float) : Expr → CF
  | const c => tidy (real (ratF c))
  | var => tidy (real x)
  | pi => real 3.141592653589793
  | .add a b => add (eval x a) (eval x b)
  | .mul a b => if a = const 0 ∨ b = const 0 then real 0 else mul (eval x a) (eval x b)
  | .neg a => neg (eval x a)
  | div a b => mul (eval x a) (inv (eval x b))
  | pow a n => let v := eval x a; (List.range n).foldl (fun p _ => mul p v) (real 1)
  | .exp a => exp (eval x a)
  | .log a => log (eval x a)
  | root a q => rpow (eval x a) (1 / Float.ofNat q)
  | fn f a =>
    let u := eval x a
    let one : CF := real 1
    let half (a b : CF) : CF := scale 0.5 (add a b)
    match f with
    | .sin => neg (turn (half (exp (turn u)) (neg (exp (neg (turn u))))))
    | .cos => half (exp (turn u)) (exp (neg (turn u)))
    | .sinh => half (exp u) (neg (exp (neg u)))
    | .cosh => half (exp u) (exp (neg u))
    | .arctan => turn (half (log (add one (neg (turn u)))) (neg (log (add one (turn u)))))
    | .artanh => half (log (add one u)) (neg (log (add one (neg u))))
    | .arsinh => log (add u (rpow (add one (mul u u)) 0.5))
    | .arcsin => neg (turn (log (add (turn u) (rpow (add one (neg (mul u u))) 0.5))))
    | .par i => real (parFloat i)

end CF

/-- Does `F`, or `i F`, have the derivative `f` at the real point `x`, by its numbers? No if they differ by much more than their errors.
`none` if `f` or `F′` has no value there, as at a branch point, or none that is exact enough. -/
def agree (f F : Expr) (im : Bool) (x : ℚ) : Option Bool :=
  let v := CF.eval (ratF x) f
  let w := CF.eval (ratF x) (D F)
  let w := if im then CF.turn w else w
  let k := max v.n w.n
  let s := (v.shift k).abs + (w.shift k).abs
  let e := (v.shift k).e + (w.shift k).e
  if s - s != 0 || e - e != 0 then none
  else if 100 * e < ((CF.add v (CF.neg w)).shift k).abs then some false
  else if 1e3 * e < s then some true else none

end AntiderivCheck.RealForm
