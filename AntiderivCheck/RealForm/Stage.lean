import AntiderivCheck.RealForm.Short
import AntiderivCheck.RealForm.Sides

/-!
# The real-form stage

`realForm f A`: a real expression `F` for the complex antiderivative `A` of the real integrand `f`, accepted only when
`checkWith` proves `F′ = f`. The theorem behind an accepted answer is `RealForm.hasDerivAt_of_realForm`.

In this check and its theorem `log` is `log |·|`, so they do not tell `log x` from `log (-x)`, or `artanh u` from `artanh (1 / u)`. The printed
answer comes from `AnswerC.ofRealForm` (`RealForm/AnswerC.lean`), whose theorem is about principal complex values and does tell them apart.
-/

namespace AntiderivCheck.RealForm

open Expr Topology

set_option linter.unusedSectionVars false
variable [ParVal]

/-- `lowF`, if the result is equal to `f`. -/
def lowest (f : Frac) : M Frac := do
  match ← Short.try_ (do let g ← lowF f; if (← fsub f g).1 = [] then pure g else throw "not equal") with
  | some (g, s) => set s; pure g
  | none => pure f

/-- The atoms of a product for which `p` holds. -/
def monoPart (p : ℕ → Bool) (m : Mono) : Mono := Mono.trim (m.zipIdx.map fun ei => if p ei.2 then ei.1 else 0)

/-- `g` without the terms that are constant also when multiplied by `h`. -/
def dropConst (at_ : ℕ → Expr) (h : Mono) (g : Frac) : Frac :=
  let const (m : Mono) : Bool := Short.isConst at_ (Frac.ofPoly [(1, m)])
  if Short.isConst at_ (Frac.ofPoly g.2) ∧ const h = true then (g.1.filter fun t => !const t.2, g.2) else g

/-- `n / d` as a sum over the products of the atoms with `isHd`, each coefficient in lowest terms. Additive constants are dropped. -/
def partsBy (isHd : ℕ → Bool) (f : Frac) : M (List (Frac × Mono)) :=
  let l := f.1.map fun t => (monoPart isHd t.2, t.1, monoPart (!isHd ·) t.2)
  (l.map (·.1)).dedup.foldlM (fun out h => do
    let g ← lowest (← mkF (PP.nz (l.filterMap fun t => if t.1 = h then some t.2 else none)) f.2)
    let g := dropConst (← Short.look) h g
    pure (if g.1 = [] then out else out ++ [(g, h)])) []

/-- The products of logs and arctangents; functions in the denominator belong to the coefficients. -/
def parts (f : Frac) : M (List (Frac × Mono)) := do
  let s ← get
  if !(inTable s f.1 && inTable s f.2) then throw "atom"
  let hd := s.atoms.zipIdx.map fun ei => Order.isHead ei.1 && !(PP.vars f.2).contains ei.2
  partsBy (hd.getD · false) f

def write (l : List (Frac × Mono)) : M Expr := do
  if (← get).conv.short then Short.assemble l else do
    let at_ ← Short.look
    pure (l.foldl (fun e t => sadd e (if t.2 = [] then fracF at_ t.1 else smulE (fracF at_ t.1) (termE at_ (1, t.2)))) (const 0))

def coFnsIf (b : Bool) (f : Frac) : M Frac := if b then Short.coFns f else pure f

/-- The sum of the parts. With `Conv.short` in the shortest spelling, else multiplied out. -/
def assemble (f : Frac) : M Expr := do
  let f ← Short.orient f
  let f ← coFnsIf (← get).conv.short f
  write (← parts f)

/-! ## Positive factors of radicands -/

def radicands : Expr → List Expr
  | const _ | var | pi => []
  | add x y | mul x y | div x y => radicands x ++ radicands y
  | root x _ => x :: radicands x
  | neg x | pow x _ | log x | exp x | fn _ x => radicands x

def cRadicands : CExpr → List CExpr
  | .const _ | .I | .pi | .var => []
  | .add x y | .mul x y | .div x y => cRadicands x ++ cRadicands y
  | .root x _ => x :: cRadicands x
  | .neg x | .pow x _ | .log x | .exp x | .fn _ x => cRadicands x

/-- The integers under roots. -/
def cInts : CExpr → List ℕ
  | .const _ | .I | .pi | .var => []
  | .add x y | .mul x y | .div x y => cInts x ++ cInts y
  | .root (.const c) _ => [c.num.natAbs * c.den]
  | .root x _ | .neg x | .pow x _ | .log x | .exp x | .fn _ x => cInts x

/-- The arguments of logs inside exponents: `exp (r log a)` is a power of `a`. -/
def cBases (inExp : Bool) : CExpr → List CExpr
  | .const _ | .I | .pi | .var => []
  | .add x y | .mul x y | .div x y => cBases inExp x ++ cBases inExp y
  | .log x => if inExp then x :: cBases inExp x else cBases inExp x
  | .exp x => cBases true x
  | .root x _ | .neg x | .pow x _ | .fn _ x => cBases inExp x


/-- Coprime factors of the radicands `cs`, each with the sign it has at a sample point where all radicands are positive, or,
without `strict`, not zero; the sample point is returned as well. -/
def posBasisOf (strict : Bool) (pts : List ℚ) (args : List Expr) (cs : List CExpr) : List Expr × Option Float :=
  let go : M (List Frac) := cs.foldlM (init := []) fun acc c => fun s => match (ev c).run s with
    | .ok (v, s') => if v.2.1 = [] ∧ (Frac.rat? v.1).isNone then .ok (v.1 :: acc, s') else .ok (acc, s')
    | .error _ => .ok (acc, s)
  match go.run { atoms := #[var], rels := #[none], args := args } with
  | .error _ => ([], none)
  | .ok (fr, s) =>
    let atE (i : ℕ) : Expr := s.atoms.getD i var
    let fr := fr.dedup.filter fun u => !(PP.vars u.1 ++ PP.vars u.2).all fun i => isPiConst (atE i)
    let val (x : Float) (p : Poly) : Float := evalF x (polyE atE p)
    let at_ (ok : Float → Bool) : Option Float := (pts.map ratF).find? fun x => fr.all fun u => ok (val x u.1 * val x u.2)
    match at_ fun v => v > 0 || !strict && v < 0 with
    | none => ([], none)
    | some x0 =>
      let ps := (fr.flatMap fun u => [u.1, u.2]).flatMap fun p =>
        -- `1 - sin²` is the square of a cosine
        let sqs := (List.range s.rels.size).filterMap fun i => match s.rels.getD i none, s.atoms.getD i var with
          | some (_, nu, _), fn .cos _ => some (i, nu)
          | _, _ => none
        (factors p).flatMap fun t => sqs.foldl (fun l iq => l.flatMap fun u => match PP.div? u iq.2 with
          | some v => [Poly.atom iq.1, v]
          | none => [u]) [t.1]
      let b := ps.foldl (fun l p => refine 12 l (PP.smul (1 / PP.content p) p)) []
      -- the factors over the multi-quadratic numbers, in the spelling of `toE`
      let b := refineU (b.map (polyE atE))
      let e := (if b.length ≤ 6 then b else []).map fun p =>
        let p := if evalF x0 p < 0 then neg p else p
        match (do toE (← ev (CExpr.complexify p)).1 : M Expr).run s with
        | .ok (p', _) => p'
        | .error _ => p
      (e, some x0)

/-- `posBasisOf` for the radicands of `f` and `A` and those in `more`, at a sample point where the bases of powers are positive too if there is
one. With `signs`, a point where some are negative will do if there is no other. -/
def posBasis (pts : List ℚ) (args : List Expr) (f : Expr) (A : CExpr) (more : List Expr := []) (signs : Bool := false) :
    List Expr × Option Float :=
  let f := CExpr.complexify f
  let l := cRadicands f ++ cRadicands A ++ more.map CExpr.complexify
  let l' := cBases false f ++ cBases false A
  match posBasisOf true pts args (l ++ l').dedup with
  | (b, some x) => (b, some x)
  | _ => match posBasisOf true pts args l.dedup with
    | (b, some x) => (b, some x)
    | r => if signs then posBasisOf false pts args l.dedup else r

/-- An accepted answer. `cfg.pos` lists the choices of root branches: `√(a b)` was written `√a √b` for the factors in it. -/
structure Result where
  F : Expr
  cfg : Cfg
  /-- Did `checkWith cfg F f` succeed? -/
  ok : Bool
  /-- Sample points at which `F` and `f` are good and the choices hold, by rational bounds. Empty when the bounds do not reach,
  or when the integrand is real nowhere. -/
  pts : List ℚ

/-- The exponentials in an expression, inner ones first. -/
def expsOf : CExpr → List CExpr
  | .const _ | .I | .pi | .var => []
  | .add a b | .mul a b | .div a b => expsOf a ++ expsOf b
  | .neg a | .pow a _ | .root a _ | .log a | .fn _ a => expsOf a
  | .exp a => expsOf a ++ [.exp a]

/-- Common arguments of `exp`, `sin` and `cos` in `f` and `A`. -/
def commonArgs (f : Expr) (A : CExpr) (pos : List Expr) : List Expr :=
  let es := (expsOf (CExpr.complexify f) ++ expsOf A).dedup
  let rec go : ℕ → List Expr → List Expr
    | 0, args => args
    | n + 1, args =>
      let s := es.foldl (fun s e => match (ev e).run s with
        | .ok (_, s') => s'
        | .error _ => s) { atoms := #[var], rels := #[none], args := args, pos := pos }
      if s.seen = [] then args else go n (Plan.commonBasis (s.seen ++ args))
  if es = [] then [] else go 3 []

/-- The real and imaginary part of `A`, with the expressions that `f` takes to be positive. -/
def valueOf (f : Expr) (A : CExpr) : M C := do
  let seed : M Unit := fun s => match (ev (CExpr.complexify f)).run s with
    | .ok (_, s') => .ok ((), { s with pos := s'.pos })
    | .error _ => .ok ((), s)
  seed
  ev A

/-- The real part of `A`, spelled out, or with `both` also the imaginary part where there is one. -/
def written (f : Expr) (A : CExpr) (both : Bool) : M Expr := do
  let v ← valueOf f A
  let u ← settle v.1
  if !both || v.2.1 = [] then assemble u else
    let w ← settle v.2
    let u ← if u.1 = [] then pure (const 0) else assemble u
    pure (sadd u (smulE (root (const (-1)) 2) (← assemble w)))

/-! ### Arguments without poles -/

/-- Does `f` seem to have a value at `z`? Not if it has none close by, or grows towards `z`. -/
def tameAt (f : Expr) (z : Float) : Bool :=
  [-1e-4, 1e-4].all fun h =>
    let a := (evalF (z + h * (1 + z.abs)) f).abs
    let b := (evalF (z + h * (1 + z.abs) / 1000) f).abs
    b ≤ 5 * a + 1e-3

/-- Has the denominator `d` a zero where `f` has a value? -/
def poleIn (f d : Expr) : Bool := d.hasVar && (branchPoints [d]).any (tameAt f)

/-- `artanh (1 / u)` for `artanh u` and `-arctan (1 / u)` for `arctan u`, if `u` has a pole where `f` has a value, and `1 / u` has none. If both have
one, `artanh (2 n d / (n ^ 2 + d ^ 2)) / 2` for `artanh (n / d)` (`artanh_of_logs`). Only under constant factors, as the forms differ by constants. -/
def upright (f : Expr) : Expr → Expr
  | add a b => add (upright f a) (upright f b)
  | neg a => neg (upright f a)
  | mul a b => if !a.hasVar then mul a (upright f b) else if !b.hasVar then mul (upright f a) b else mul a b
  | div a b => if !b.hasVar then div (upright f a) b else div a b
  | fn g u => if g ≠ .artanh ∧ g ≠ .arctan then fn g u else
    let run : M Expr := do
      let v ← Short.read u
      let at_ ← Short.look
      let short (w : Frac) : M Expr := do pure (Order.sumE (← Short.shortest .arg [] w).2)
      if !poleIn f (polyE at_ v.2) then throw "" else
        if !poleIn f (polyE at_ v.1) then
          let w ← short (← finv v)
          pure (if g = .artanh then fn .artanh w else neg (fn .arctan w))
        else if g = .arctan then throw "" else
          let n := Frac.ofPoly v.1
          let d := Frac.ofPoly v.2
          pure (div (fn .artanh (← short (← fdiv (← fmul (Frac.ofPoly (PP.ofRat 2)) (← fmul n d)) (← fadd (← fmul n n) (← fmul d d))))) (const 2))
    match run.run { atoms := #[var], rels := #[none] } with
    | .ok (e, _) => e
    | .error _ => fn g u
  | e => e

/-- The candidate real form, not yet checked, and the expressions taken to be positive. -/
def candidate (f : Expr) (A : CExpr) (exact_ : Bool := false) (c : Conv := {}) : Except String (Expr × List Expr) := do
  let b := posBasis c.pts args₀ f A [] c.signs
  let b := if c.own = 1 ∨ c.own = 2 then ([], b.2) else b
  go b
where
  args₀ : List Expr := commonArgs f A []
  go (b : List Expr × Option Float) : Except String (Expr × List Expr) :=
  let (ps, pt) := b
  let args := commonArgs f A ps
  match (written f A (c.own ≠ 0)).run
    { atoms := #[var], rels := #[none], args := args, exact_ := exact_ || !c.rioboo,
      pos := ps, pt := pt, own := if c.own = 0 then [] else (radicands f).map canon, base := MQ.groups (cInts (CExpr.complexify f) ++ cInts A), conv := c } with
  | .error e => .error e
  | .ok (F, s) =>
    let l := s.pos.map canon
    .ok (order (if c.upright then upright f F else F), l.filter fun e => match e with
      | root u _ => canon u ∉ l
      | _ => true)

/-- Settings with which `a = b` passes, given that the expressions in `pos` are positive. The relations between logs take
time and are needed only where a log is multiplied by a function, so they come second. -/
def settingsEq (a b : Expr) (fuel : ℕ) (pos : List Expr) (lim : ℕ := 0) : Option { g : Cfg // checkEq g a b fuel lim = true ∧ g.pos = pos } :=
  let g (rel : Bool) : Cfg := { planEq pos a b rel with pos := pos }
  if h : checkEq (g false) a b fuel lim = true then some ⟨g false, h, rfl⟩ else
  if h : checkEq (g true) a b fuel lim = true then some ⟨g true, h, rfl⟩ else none

/-- Settings with which `F′ = f` passes. -/
def settings (f F : Expr) (fuel : ℕ) (pos : List Expr) : Option { g : Cfg // checkWith g F f fuel = true ∧ g.pos = pos } :=
  settingsEq (D F) f fuel pos

/-- Settings with only the assumptions that the check needs, found from the settings `g` that pass: without any, else
leaving out one after the other, longer ones first. -/
def needed (f F : Expr) (fuel : ℕ) (g : { g : Cfg // checkWith g F f fuel = true }) :
    { g : Cfg // checkWith g F f fuel = true } :=
  let try_ (l : List Expr) (g : { g : Cfg // checkWith g F f fuel = true }) : { g : Cfg // checkWith g F f fuel = true } :=
    let g' : Cfg := { plan l F f (g.1.logs ≠ []) with pos := l }
    -- a failing test can take much longer than a passing one; a root in `f` that is not in `F′` shows the failure at once
    let l := atoms (rw g'.close (D F))
    let hopeless := (atoms (rw g'.close f)).any fun a => match a with
      | root u _ => u.hasVar && !l.contains a
      | _ => false
    if hopeless || !checkEq g' (D F) f fuel 300 then g else if h : checkWith g' F f fuel = true then ⟨g', h⟩ else g
  let g := if g.1.pos.length < 2 then g else try_ [] g
  (g.1.pos.mergeSort fun a b => Order.le (Order.key b) (Order.key a)).foldl (fun g p => try_ (g.1.pos.filter (· ≠ p)) g) g

def attempt (f : Expr) (A : CExpr) (fuel : ℕ) (c : Conv) (exact_ : Bool) : Except String Result :=
  match candidate f A exact_ c with
  | .error e => .error e
  | .ok (F, pos) => match settings f F fuel pos with
    | none => .ok ⟨F, { pos := pos }, false, []⟩
    | some g =>
      let g := needed f F fuel ⟨g, g.2.1⟩
      .ok ⟨F, g, true, c.pts.filter (validAt g.1.pos [F, f])⟩

/-- The first accepted answer for the settings in the list, or else the first answer. -/
def firstOk (f : Expr) (A : CExpr) (fuel : ℕ) : List (Conv × Bool) → Except String Result
  | [] => .error "no settings"
  | c :: l => match attempt f A fuel c.1 c.2 with
    | .error e => .error e
    | .ok r => if r.ok then .ok r else match firstOk f A fuel l with
      | .ok r' => .ok (if r'.ok then r' else r)
      | .error _ => .ok r

/-- The stage: Rioboo's arctangents first, plain ones if that candidate does not pass; the shortest spelling first, the one multiplied
out if that does not pass. -/
def realForm (f : Expr) (A : CExpr) (fuel : ℕ := 12) (c : Conv := {}) : Except String Result :=
  let p : Conv := { c with short := false }
  firstOk f A fuel (if c.short then [(c, false), (p, false), (c, true), (p, true)] else [(p, false), (p, true)])

theorem exists_of_firstOk {f : Expr} {A : CExpr} {fuel : ℕ} :
    ∀ {l : List (Conv × Bool)} {r : Result}, firstOk f A fuel l = .ok r → ∃ c b, attempt f A fuel c b = .ok r
  | [], _, h => by cases h
  | c :: l, r, h => by
    unfold firstOk at h
    split at h
    · cases h
    · next r1 h1 =>
      split_ifs at h with h2
      · cases h; exact ⟨_, _, h1⟩
      · split at h
        · next r2 h3 =>
          split_ifs at h with h4
          · cases h; exact exists_of_firstOk h3
          · cases h; exact ⟨_, _, h1⟩
        · cases h; exact ⟨_, _, h1⟩

/-- **What an accepted answer means.** `F′ = f` at every real `x` where `F` and `f` are good and the expressions listed
in `cfg.pos` are positive. -/
theorem hasDerivAt_of_realForm {f : Expr} {A : CExpr} {fuel : ℕ} {c : Conv} {r : Result}
    (h : realForm f A fuel c = .ok r)
    (hr : r.ok = true) {x : ℝ} (hP : PosOK r.cfg x) (hF : Good r.F x) (hf : Good f x) :
    HasDerivAt (fun y => eval r.F y) (eval f x) x := by
  have key : ∀ {c : Conv} {b : Bool} {r : Result}, attempt f A fuel c b = .ok r → r.ok = true → PosOK r.cfg x → Good r.F x →
      HasDerivAt (fun y => eval r.F y) (eval f x) x := by
    intro c b r h hr hP hF
    unfold attempt at h
    split at h
    · cases h
    · split at h
      · cases h; cases hr
      · cases h
        exact hasDerivAt_of_checkWith (Subtype.prop (p := fun g : Cfg => checkWith g _ f fuel = true) _) hP hF hf
  obtain ⟨c, b, h⟩ := exists_of_firstOk h
  exact key h hr hP hF

theorem validAt_of_realForm {f : Expr} {A : CExpr} {fuel : ℕ} {c : Conv} {r : Result}
    (h : realForm f A fuel c = .ok r) {x₀ : ℚ} (hx : x₀ ∈ r.pts) : validAt r.cfg.pos [r.F, f] x₀ = true := by
  obtain ⟨c, b, h⟩ := exists_of_firstOk h
  unfold attempt at h
  split at h
  · cases h
  · split at h
    · cases h; cases hx
    · cases h; exact (List.mem_filter.1 hx).2

/-- **Non-vacuous form.** Around each point in `pts`, an accepted answer has derivative `f`. -/
theorem hasDerivAt_near_of_realForm {f : Expr} {A : CExpr} {fuel : ℕ} {c : Conv} {r : Result}
    (h : realForm f A fuel c = .ok r) (hr : r.ok = true) {x₀ : ℚ} (hx : x₀ ∈ r.pts) :
    ∀ᶠ y in 𝓝 (x₀ : ℝ), HasDerivAt (fun z => eval r.F z) (eval f y) y :=
  (eventually_validAt (validAt_of_realForm h hx)).mono fun y hy =>
    hasDerivAt_of_realForm h hr hy.2 (hy.1 _ (by simp)) (hy.1 _ (by simp))

/-! ## Printing and reading -/

/-- `F` as printed, for the positive expressions `pos`. By default it is read symbolically, and the choices of root branches are
listed. In the real reading, logs have bars and the conditions are listed; it holds where these are met, both sides are defined and
the derivative rule of each function applies (`Fn.Dom`). -/
def printWith (F : Expr) (pos : List Expr) (c : Conv := {}) : String := toStr F c ++ notes pos c
where
  notes (pos : List Expr) (c : Conv) : String :=
    let l := (pos.map fun e => toStr (Order.argE (Order.sum (Order.terms e)).1) c).dedup.mergeSort fun a b => a.length < b.length || a.length = b.length && a ≤ b
    if c.real then
        if l = [] then "" else "  for " ++ ", ".intercalate (l.map (· ++ " > 0"))
      else if l = [] then "" else "  branch choices: powers of products split at " ++ ", ".intercalate l

def Result.print (r : Result) (c : Conv := {}) : String := printWith r.F r.cfg.pos c

/-- The functions by their printed names. -/
def fnOf (n : String) : Option Fn :=
  [Fn.sin, .cos, .sinh, .cosh, .arctan, .arcsin, .arsinh, .artanh].find? (fnName · = n)

def ratOf (s : String) : Option ℚ :=
  match s.splitOn "/" with
  | [a] => a.toInt?.map fun n => (n : ℚ)
  | [a, b] => do let n ← a.toInt?; let d ← b.toInt?; if d = 0 then none else some ((n : ℚ) / d)
  | _ => none

/-- Read reverse Polish notation: `x`, `pi`, rationals, `add mul neg div exp log`, `pow n`, `root q`, function names, `par i`. -/
def ofRPN (toks : List String) : Option Expr := do
  let rec go : List String → List Expr → Option Expr
    | [], [e] => some e
    | [], _ => none
    | "x" :: l, st => go l (var :: st)
    | "pi" :: l, st => go l (pi :: st)
    | "add" :: l, b :: a :: st => go l (add a b :: st)
    | "mul" :: l, b :: a :: st => go l (mul a b :: st)
    | "div" :: l, b :: a :: st => go l (div a b :: st)
    | "neg" :: l, a :: st => go l (neg a :: st)
    | "exp" :: l, a :: st => go l (exp a :: st)
    | "log" :: l, a :: st => go l (log a :: st)
    | "pow" :: n :: l, a :: st => do go l (pow a (← n.toNat?) :: st)
    | "par" :: i :: l, st => do go l (par (← i.toNat?) :: st)
    | "root" :: n :: l, a :: st => do go l (root a (← n.toNat?) :: st)
    | t :: l, st => match fnOf t with
      | some f => match st with
        | a :: st => go l (fn f a :: st)
        | [] => none
      | none => do go l (const (← ratOf t) :: st)
  go toks []

end AntiderivCheck.RealForm
