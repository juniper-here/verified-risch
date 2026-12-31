import AntiderivCheck.RealForm.Stage

/-!
# The integrand's own logs and roots in the answer

An antiderivative may name the logs and roots of the integrand in another way: `log (√x + √(x + 1) + 1) - log (√x + √(x + 1) - 1)` where the integrand
has `arsinh (1 / √x)`, or a root of a fraction in a parameter of a curve where it has `√(x - √(x² - 4))`. The zero test takes the two for
unrelated. `align` writes such logs and roots of the antiderivative through those of the integrand. It also puts first the sample points where the derivative of the
antiderivative is the integrand for principal values, and divides by `-1` or `±i` if it is the integrand up to this factor.

Untrusted: the relations are found in floating point, and the answer is checked afterwards.
-/

namespace AntiderivCheck.RealForm

open Expr
open CExpr (hasVar addC negC)

set_option linter.unusedSectionVars false
variable [ParVal]

namespace Align

/-- The value and the derivative at a point. -/
abbrev Dual := CF × CF

def one : CF := CF.real 1
def sub (a b : CF) : CF := CF.add a (CF.neg b)
def quo (a b : CF) : CF := CF.mul a (CF.inv b)
def parts (a : CF) : Float × Float := let a := a.shift 0; (a.re, a.im)
def fin (a : CF) : Bool := let a := a.shift 0; a.re - a.re == 0 && a.im - a.im == 0

/-- Value and derivative of an expression for those of the variable, with `fn` for the functions of the table. -/
def dualAt (fn : Fn → Dual → Option Dual) (x : Dual) : CExpr → Option Dual
  | .const c => some (CF.real (ratF c), CF.real 0)
  | .I => some (CF.turn one, CF.real 0)
  | .pi => some (CF.real 3.141592653589793, CF.real 0)
  | .var => some x
  | .add a b => do let u ← dualAt fn x a; let v ← dualAt fn x b; some (CF.add u.1 v.1, CF.add u.2 v.2)
  | .mul a b => do let u ← dualAt fn x a; let v ← dualAt fn x b; some (CF.mul u.1 v.1, CF.add (CF.mul u.2 v.1) (CF.mul u.1 v.2))
  | .neg a => do let u ← dualAt fn x a; some (CF.neg u.1, CF.neg u.2)
  | .div a b => do
    let u ← dualAt fn x a; let v ← dualAt fn x b
    let q := quo u.1 v.1
    some (q, quo (sub u.2 (CF.mul q v.2)) v.1)
  | .pow a n => do
    let u ← dualAt fn x a
    let p (n : ℕ) : CF := (List.range n).foldl (fun p _ => CF.mul p u.1) one
    some (p n, if n = 0 then CF.real 0 else CF.scale n.toFloat (CF.mul (p (n - 1)) u.2))
  | .root a q => do
    let u ← dualAt fn x a
    let r := CF.rpow u.1 (1 / q.toFloat)
    some (r, if u.2.isZero then CF.real 0 else CF.scale (1 / q.toFloat) (CF.mul r (quo u.2 u.1)))
  | .exp a => do let u ← dualAt fn x a; let e := CF.exp u.1; some (e, CF.mul e u.2)
  | .log a => do let u ← dualAt fn x a; some (CF.log u.1, if u.2.isZero then CF.real 0 else quo u.2 u.1)
  | .fn (.par i) _ => some (CF.real (parFloat i), CF.real 0)
  | .fn g a => do fn g (← dualAt fn x a)

/-- Value and derivative of `a` at the real point `x`. -/
def dual (x : Float) : CExpr → Option Dual :=
  dualAt (fun g u => dualAt (fun _ _ => none) u (.ofFn g .var)) (CF.real x, one)

/-- `a = b` up to rounding. -/
def near (a b : CF) : Bool :=
  let d := (parts (sub a b))
  let s := (parts a).1.abs + (parts a).2.abs
  fin a && fin b && d.1.abs + d.2.abs ≤ 1e-7 * s + 1e-11

/-- A simple rational number close to `x`. -/
def rat? (x : Float) : Option ℚ :=
  let d := 1e-9 * x.abs + 1e-11
  if x.abs ≤ d then some 0 else if !(x.abs < 1e6) then none else
    let q := Sides.simplest 30 (x - d) (x + d)
    if q.den ≤ 5000 then some q else none

/-- Points close to `x`. -/
def around (x : Float) : List Float := [0, 1, -1, 2, -2, 3, -3].map fun k => x + 0.013 * k * (1 + x.abs)

/-! ### Constants -/

def mulC : CExpr → CExpr → CExpr
  | .const a, .const b => .const (a * b)
  | a, b => if a = .const 0 ∨ b = .const 0 then .const 0 else if a = .const 1 then b else if b = .const 1 then a else .mul a b
def sign (a : CExpr) : Option Float := (dual 0 a).map fun u => (parts u.1).1

/-- `exp (i π / q)`. -/
def turn : ℕ → Option (CExpr × CExpr)
  | 2 => some (.const 0, .const 1)
  | 3 => some (.const (1 / 2), .mul (.const (1 / 2)) (.root (.const 3) 2))
  | 4 => some (.mul (.const (1 / 2)) (.root (.const 2) 2), .mul (.const (1 / 2)) (.root (.const 2) 2))
  | 5 =>
    let s : CExpr := .root (.const 5) 2
    some (.mul (.const (1 / 4)) (.add s (.const 1)), .mul (.mul (.const (1 / 8)) (.add s (.const (-1)))) (.root (.add (.const 10) (.mul (.const 2) s)) 2))
  | 6 => some (.mul (.const (1 / 2)) (.root (.const 3) 2), .const (1 / 2))
  | _ => none

/-- The real and imaginary part of a constant with square roots, and with other roots of real numbers. -/
def split : CExpr → Option (CExpr × CExpr)
  | .const c => some (.const c, .const 0)
  | .I => some (.const 0, .const 1)
  | .pi => some (.pi, .const 0)
  | .fn (.par i) a => some (.fn (.par i) a, .const 0)
  | .add a b => do let u ← split a; let v ← split b; some (addC u.1 v.1, addC u.2 v.2)
  | .neg a => do let u ← split a; some (negC u.1, negC u.2)
  | .mul a b => do let u ← split a; let v ← split b; some (times u v)
  | .div a b => do
    let u ← split a; let v ← split b
    let n := addC (mulC v.1 v.1) (mulC v.2 v.2)
    let w := times u (v.1, negC v.2)
    some (.div w.1 n, if w.2 = .const 0 then w.2 else .div w.2 n)
  | .pow a n => do let u ← split a; some ((List.range n).foldl (fun p _ => times p u) (.const 1, .const 0))
  | .root a q => do
    let u ← split a
    let s ← sign u.1
    if u.2 = .const 0 then
      if 0 ≤ s then some (.root u.1 q, .const 0) else do
        let r : CExpr := .root (negC u.1) q
        let t ← turn q
        some (mulC r t.1, mulC r t.2)
    else if q ≠ 2 then none else do
      let t ← sign u.2
      let h (e : CExpr) : CExpr := .root (.mul (.const (1 / 2)) e) 2
      let m ← if u.1 = .const 0 then some (if t < 0 then negC u.2 else u.2) else
        let n := addC (mulC u.1 u.1) (mulC u.2 u.2)
        (sign n).map fun n' => match rat? n'.sqrt with
          | some c => .const c
          | none => .root n 2
      some (h (addC m u.1), if t < 0 then negC (h (addC m (negC u.1))) else h (addC m (negC u.1)))
  | _ => none
where
  times (u v : CExpr × CExpr) : CExpr × CExpr :=
    (addC (mulC u.1 v.1) (negC (mulC u.2 v.2)), addC (mulC u.1 v.2) (mulC u.2 v.1))

/-- `a + i b` for the square root of a complex constant and for the other roots of a negative one. -/
def constRoot (r : CExpr) (q : ℕ) : CExpr :=
  let e : CExpr := .root r q
  if hasVar r then e else match split r, split e with
    | some (a, b), some (u, v) => if b = .const 0 ∧ (q = 2 ∨ v = .const 0) then e else addC u (mulC .I v)
    | _, _ => e

/-! ### Logs of conjugate arguments -/

/-- A root of degree 3 or more, or one under another. -/
def deep : CExpr → Bool
  | .const _ | .I | .pi | .var => false
  | .add a b | .mul a b | .div a b => deep a || deep b
  | .neg a | .pow a _ | .log a | .exp a | .fn _ a => deep a
  | .root (.const _) q => 2 < q
  | .root _ _ => true

def summands : CExpr → List CExpr
  | .add a b => summands a ++ summands b
  | .neg a => (summands a).map negC
  | a => [a]

/-- `(c, y, r)` for `c log (y + r)` with constants `c` and `r`. -/
def conj? : CExpr → Option (CExpr × CExpr × CExpr)
  | .log (.add y r) => if hasVar y && !hasVar r then some (.const 1, y, r) else none
  | .neg a => (conj? a).map fun t => (negC t.1, t.2)
  | .mul a b => if !hasVar a then (conj? b).map fun t => (mulC a t.1, t.2) else none
  | _ => none

def gauss (a : CF) : Option (ℚ × ℚ) := do some (← rat? (parts a).1, ← rat? (parts a).2)
def gaussE (c : ℚ × ℚ) : CExpr := addC (.const c.1) (mulC (.const c.2) .I)

/-- `c log ∏ (y + rᵢ)` for the logs with the same rational or Gaussian factor `c`, if the coefficients of the product are such numbers and the `rᵢ` are not
simple. The roots of a polynomial come one by one. -/
def joinConj (A : CExpr) : CExpr :=
  let l := (summands A).map fun t => (t, do
    let (c, y, r) ← conj? t
    let c ← gauss (← dual 0 c).1
    some (c, y, r, (← dual 0 r).1))
  let keys := (l.filterMap fun t => t.2.map fun t => (t.1, t.2.1)).dedup
  let (rest, new) := keys.foldl (fun (acc : List (CExpr × Option ((ℚ × ℚ) × CExpr × CExpr × CF)) × List CExpr) k =>
    let mine (t : CExpr × Option ((ℚ × ℚ) × CExpr × CExpr × CF)) : Bool := t.2.any fun t => t.1 = k.1 && t.2.1 = k.2
    let g := (acc.1.filter mine).filterMap (·.2)
    if g.length < 2 || !g.any (deep ·.2.2.1) then acc else
      let p := g.foldl (fun (p : List CF) t => ((p.map (CF.mul t.2.2.2)) ++ [CF.real 0]).zipWith CF.add (CF.real 0 :: p)) [one]
      match p.mapM gauss with
      | none => acc
      | some p => (acc.1.filter (!mine ·), .mul (gaussE k.1) (.log ((p.zipIdx.foldl (fun e ci => addC e (mulC (gaussE ci.1) (.pow k.2 ci.2))) (.const 0)))) :: acc.2)) (l, [])
  if new = [] then A else (new ++ rest.map (·.1)).foldr addC (.const 0)

/-! ### Relations -/

/-- `s` with every root and log replaced by `g`, from the inside out. -/
def walk (g : CExpr → CExpr) : CExpr → CExpr
  | .add a b => .add (walk g a) (walk g b)
  | .mul a b => .mul (walk g a) (walk g b)
  | .div a b => .div (walk g a) (walk g b)
  | .neg a => .neg (walk g a)
  | .pow a n => .pow (walk g a) n
  | .exp a => .exp (walk g a)
  | .root a q => g (.root (walk g a) q)
  | .log a => g (.log (walk g a))
  | e => e

/-- The number `k` with `kᵠ` rational, for the value `k` of a quotient of roots. -/
def rootConst (k : CF) (q : ℕ) : Option CExpr := do
  let (a, b) := parts k
  let c ← rat? ((List.range q).foldl (fun p _ => p * (a.abs + b.abs)) 1)
  let r : CExpr := if c = 1 then .const 1 else .root (.const c) q
  if b.abs ≤ 1e-9 * a.abs then some (if a < 0 then negC r else r)
  else if a.abs ≤ 1e-9 * b.abs then some (mulC (if b < 0 then .neg .I else .I) r) else none

/-- The root `e` through one of the roots `l`, if their quotient or product is constant near the point. -/
def viaRoot (pts : List Float) (l : List (CExpr × ℕ)) (e : CExpr) : CExpr :=
  match e with
  | .root r q =>
    if !hasVar r || l.contains (r, q) then e else
      let val (u : CExpr) : Option (List CF) := pts.mapM fun x => (dual x u).map (·.1)
      let try_ (v : CExpr) (inv : Bool) : Option CExpr := do
        let a ← val e
        let b ← val (.root v q)
        let k := (a.zip b).map fun ab => if inv then CF.mul ab.1 ab.2 else quo ab.1 ab.2
        let k0 ← k.head?
        if !k.all (near k0) then none else do
          let c ← rootConst k0 q
          some (if inv then .div c (.root v q) else mulC c (.root v q))
      ((l.filter (·.2 = q)).findSome? fun v => (try_ v.1 false).orElse fun _ => try_ v.1 true).getD e
  | e => e

/-- The logs in an expression, not those inside others. -/
def logs : CExpr → List CExpr
  | .add a b | .mul a b | .div a b => logs a ++ logs b
  | .neg a | .pow a _ | .root a _ => logs a
  | .log a => if hasVar a then [.log a] else []
  | _ => []

/-- The logs and inverse functions in an integrand, without those in exponents: `exp (log u) = u` leaves none. -/
def targets : Expr → List Expr
  | const _ | var | pi => []
  | add a b | mul a b | div a b => targets a ++ targets b
  | neg a | pow a _ | root a _ => targets a
  | exp _ => []
  | log a => if a.hasVar then log a :: targets a else []
  | fn g a => if a.hasVar && [.arctan, .artanh, .arcsin, .arsinh].contains g then fn g a :: targets a else targets a

/-- The solution of `Σ mᵢⱼ eⱼ = bᵢ` for the first equations, by elimination; each row is `(m, b)`. -/
def solve : ℕ → List (List CF × CF) → Option (List CF)
  | 0, _ => some []
  | n + 1, rows => do
    let size (r : List CF × CF) : Float := r.1.head?.elim 0 fun a => let p := parts a; p.1.abs + p.2.abs
    let p := rows.foldl (fun p r => if size p < size r then r else p) ([], one)
    let a ← p.1.head?
    if !(1e-12 < size p) then none else
      let rest := (rows.filter fun r => !(r.1.zip p.1).all fun uv => uv.1.re == uv.2.re && uv.1.im == uv.2.im).map fun r =>
        let k := quo (r.1.headD one) a
        (((r.1.zip p.1).drop 1).map fun uv => sub uv.1 (CF.mul k uv.2), sub r.2 (CF.mul k p.2))
      let e ← solve n rest
      some (quo (sub p.2 (((p.1.drop 1).zip e).foldl (fun s uv => CF.add s (CF.mul uv.1 uv.2)) (CF.real 0))) a :: e)

/-- `r + s i` for a value that is one with simple `r` and `s`. -/
def gauss? (a : CF) : Option CExpr := do
  let (u, v) := parts a
  let r ← rat? u
  let s ← rat? v
  if 24 < r.den ∨ 24 < s.den then none else some (addC (.const r) (mulC (.const s) .I))

/-- `log q + i π r`. -/
def logConst? (a : CF) : Option CExpr := do
  let (u, v) := parts a
  let q ← rat? (Float.exp (2 * u))
  let r ← rat? (v / 3.141592653589793)
  if q ≤ 0 ∨ 24 < r.den then none else
    some (addC (if q = 1 then .const 0 else .mul (.const (1 / 2)) (.log (.const q))) (mulC (.const r) (.mul .I .pi)))

/-- `t = Σ eⱼ log wⱼ + k` near the point, for the logs `ws`: the last one through the others and `t`, spelled `t'`. -/
def relation (pts : List Float) (t t' : CExpr) (ws : List CExpr) : Option (CExpr × CExpr) := do
  let last ← ws.getLast?
  let b ← pts.mapM (dual · t)
  let m ← pts.mapM fun x => ws.mapM (dual x)
  if !(b.all fun v => fin v.1 && fin v.2) || !(m.all (·.all fun v => fin v.1 && fin v.2)) then none else
  let rows := (m.zip b).map fun rb => (rb.1.map (·.2), rb.2.2)
  let e ← solve ws.length rows
  let sum (l : List CF) : CF := (l.zip e).foldl (fun s uv => CF.add s (CF.mul uv.1 uv.2)) (CF.real 0)
  if !rows.all fun r => near r.2 (sum r.1) then none else
  let c ← e.mapM gauss?
  let c' ← c.getLast?
  let e' ← e.getLast?
  if c.contains (.const 0) then none else
  let k := sub (← b.head?).1 (sum ((← m.head?).map (·.1)))
  let k ← logConst? (quo k e')
  let s := (ws.zip c).dropLast.foldl (fun s wc => addC s (negC (mulC wc.2 wc.1))) t'
  some (last, addC (if c' = .const 1 then s else .div s c') (negC k))

/-- The logs of `A` through those of `f`: first one log each, then a log or an inverse function of `f` through up to three logs of `A`. With
`keep`, the inverse functions of `f` stay in one piece wherever `A` has their logs. -/
def viaLogs (keep : Bool) (pts : List Float) (f : Expr) (A : CExpr) : CExpr :=
  let own : List (CExpr × CExpr) := (targets f).dedup.map fun t => (.complexify t, match t with
    | fn g u => .fn g (.complexify u)
    | t => .complexify t)
  let A := ((own.filter fun t => !keep || t.1 = t.2).flatMap (logs ·.1)).dedup.foldl (fun A t => if (logs A).contains t then A else
    match (logs A).dedup.findSome? fun w => relation pts t t [w] with
    | some (w, e) => walk (fun u => if u = w then e else u) A
    | none => A) A
  (own.foldl (fun (r : CExpr × List CExpr) t =>
    let ts := logs t.1
    let ws := (logs r.1).dedup.filter (!r.2.contains ·)
    if (ts.all (logs r.1).contains && !(keep && t.1 ≠ t.2)) || 12 < ws.length then (r.1, ts ++ r.2) else
      let own := if ts.all ws.contains then [ts] else []
      match (own ++ [1, 2, 3].flatMap fun n => ws.sublistsLen n).findSome? (relation pts t.1 t.2) with
      | some (w, e) => (walk (fun u => if u = w then e else u) r.1, ts ++ r.2)
      | none => r) (A, [])).1

end Align

open Align in
/-- An antiderivative `A` of `f` with the logs and roots of `f` where that is possible, and the sample points where `A′ = f`. `keep`: as in `viaLogs`. -/
def align (f : Expr) (A : CExpr) (pts : List ℚ) (keep : Bool := false) : CExpr × List ℚ :=
  let f' := CExpr.complexify f
  -- `A′ / f`
  let ratio (x : Float) : Option CF := do
    let u ← dual x A
    let v ← dual x f'
    if fin u.2 && fin v.1 && !v.1.isZero then some (quo u.2 v.1) else none
  let l := pts.filterMap fun x => (ratio (ratF x)).map (x, ·)
  let units : List (CF × CExpr) := [(one, .const 1), (CF.neg one, .const (-1)), (CF.turn one, .neg .I), (CF.neg (CF.turn one), .I)]
  match units.findSome? fun u => (l.find? fun xr => near u.1 xr.2 && (around (ratF xr.1)).all fun x => (ratio x).any (near u.1)).map (·, u) with
  | none => (A, pts)
  | some ((x, _), u) =>
    let near' := around (ratF x)
    let good := (l.filter fun xr => near u.1 xr.2).map (·.1)
    let A := walk (fun e => match e with
      | .root r q => constRoot r q
      | e => e) A
    let roots := ((radicandsOf f').filter fun v => CExpr.hasVar v.1).dedup
    let A := joinConj (walk (viaRoot near' roots) A)
    (mulC u.2 (viaLogs keep near' f A), x :: good.filter (· ≠ x) ++ pts.filter fun y => !good.contains y && (ratio (ratF y)).isNone)
where
  radicandsOf : CExpr → List (CExpr × ℕ)
    | .const _ | .I | .pi | .var => []
    | .add x y | .mul x y | .div x y => radicandsOf x ++ radicandsOf y
    | .root x q => (x, q) :: radicandsOf x
    | .neg x | .pow x _ | .log x | .exp x | .fn _ x => radicandsOf x

end AntiderivCheck.RealForm
