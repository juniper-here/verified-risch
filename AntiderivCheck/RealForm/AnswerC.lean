import AntiderivCheck.Principal
import AntiderivCheck.RealForm.Sides
import AntiderivCheck.Simplify.Answer

/-!
# Answers in the symbolic reading

An `Answer` reads `log` as `log |·|`. `AnswerC f` is an answer `F`, or `i F`, for principal complex values (`evalC`): its theorem tells
`log x` from `log (-x)` and `artanh u` from `artanh (1 / u)`. `AnswerC.ofAnswer?` makes one from an `Answer` with two real checks, for the
real and the imaginary part; most often the first is the check of the `Answer` and the second is `0′ = 0`.

**On the real line.** All statements are about functions of a real variable `y` with principal complex values. The real branch points of `f`
and `F` together cut the line into intervals. A `Side` is a set of real points given by the signs of the arguments of logs and roots; it is a
union of such intervals, and `F′ = f` is proved at each of its points. `every` says that the numbers agree on all intervals. Nothing is
said about points off the real line, where the cuts of two forms can differ: `√(x + 1) √(-x)` and `√(-x - x²)` agree at every real `x`, but not
at every complex one.
-/

namespace AntiderivCheck

open Expr RealForm Filter Topology

set_option linter.unusedSectionVars false
variable [ParVal]

/-- `i` or `1`. -/
noncomputable def unit (im : Bool) : ℂ := if im then Complex.I else 1

/-- The positive expressions `pos` are positive at `y` and those in `dom` are good there. -/
def Region (pos dom : List Expr) (y : ℝ) : Prop := PosOK { pos := pos } y ∧ ∀ e ∈ dom, Good e y

/-- Real points with certain signs, at which `F`, or `i F`, has the derivative `f`; the rational points `pts` are among them. -/
structure Side (f F : Expr) (im : Bool) where
  pos : List Expr
  dom : List Expr
  holds : ∀ [ParVal], ∀ y : ℝ, Region pos dom y → HasDerivAt (fun z : ℝ => unit im * evalC F z) (evalC f y) y
  pts : List ℚ
  valid : ∀ x₀ ∈ pts, validAt pos dom x₀ = true

/-- **An antiderivative in the symbolic reading**: at each point of its `sides`, `F`, or `i F`, has the derivative `f`, both with principal
complex values. There is at least one such point, and with it a neighbourhood. -/
structure AnswerC (f : Expr) where
  im : Bool
  F : Expr
  /-- The choices of root branches: expressions taken to be positive. -/
  pos : List Expr
  /-- Do the numbers of `F′` and `f` agree on every interval between the branch points where `f` has a value? Then no choice is printed. -/
  every : Bool
  /-- Do they agree wherever the expressions in `pos` are positive? If not, the answer depends on a choice that `pos` does not name, such as
  `log (x²) = 2 log x`. -/
  named : Bool
  /-- And is it proved on each of these intervals? That the list of intervals is complete is not part of the theorem. -/
  proved : Bool
  /-- The answer in the reading `log |·|` that `F` comes from, if there is one. -/
  real : Option ((g : Expr) × Answer g)
  sides : List (Side f F im)
  pts_ne : sides.flatMap Side.pts ≠ []

namespace AnswerC

/-- `F′ = f` for real values, where the expressions in `pos` are positive and those in `dom` are good. -/
structure RealCheck (F f : Expr) where
  pos : List Expr
  dom : List Expr
  correct : ∀ [ParVal], ∀ x : ℝ, PosOK { pos := pos } x → (∀ e ∈ dom, Good e x) → HasDerivAt (fun y => eval F y) (eval f x) x

def RealCheck.ofCheck {g : Cfg} {F f : Expr} {fuel lim : ℕ} (h : checkEq g (D F) f fuel lim = true) : RealCheck F f :=
  ⟨g.pos, [F, f], fun x hP hd =>
    have hF := hd F (by simp)
    eval_eq_of_checkEq h hP (good_D F x hF) (hd _ (by simp)) ▸ hasDerivAt_D F x hF⟩

/-- By the answer `a`, or by a check with one of the lists `pos` of positive expressions. -/
def realCheck (a : Option ((g : Expr) × Answer g)) (pos : List (List Expr)) (F f : Expr) (fuel lim : ℕ) : Option (RealCheck F f) :=
  match a with
  | some ⟨g, a⟩ => if h : F = a.F ∧ f = g then
      some ⟨a.pos, F :: f :: a.dom, fun x hP hd => by
        obtain ⟨rfl, rfl⟩ := h
        exact a.correct x hP (fun e he => hd e (by simp [he])) (hd _ (by simp)) (hd _ (by simp))⟩
    else check
  | none => check
where
  check : Option (RealCheck F f) := pos.dedup.findSome? fun l => (settingsEq (D F) f fuel l lim).map fun s => .ofCheck s.2.1

theorem eventually_region {pos dom : List Expr} {y : ℝ} (h : Region pos dom y) : ∀ᶠ z in 𝓝 y, Region pos dom z := by
  have h1 : ∀ e ∈ pos.toFinset, ∀ᶠ z in 𝓝 y, Good e z ∧ 0 < eval e z := fun e he =>
    have := h.1 e (List.mem_toFinset.1 he)
    (eventually_good e this.1).and ((hasDerivAt_D e _ this.1).continuousAt.eventually (lt_mem_nhds this.2))
  have h2 : ∀ e ∈ dom.toFinset, ∀ᶠ z in 𝓝 y, Good e z := fun e he => eventually_good e (h.2 e (List.mem_toFinset.1 he))
  exact (((Filter.eventually_all_finset _).2 h1).and ((Filter.eventually_all_finset _).2 h2)).mono fun z hz =>
    ⟨fun e he => hz.1 e (List.mem_toFinset.2 he), fun e he => hz.2 e (List.mem_toFinset.2 he)⟩

/-- `F′ = f` for principal complex values, at every real point with the signs `s`, from the checks for the real and the imaginary part. -/
theorem holds_of {f F : Expr} {im : Bool} {s : Expr → Bool} {p q : ReIm} (hp : reim s f = some p) (hq : reim s F = some q)
    (r₁ : RealCheck q.u (if im then p.v else p.u)) (r₂ : RealCheck q.v (if im then minus p.u else p.v)) {y : ℝ}
    (h : Region (p.pos ++ q.pos ++ r₁.pos ++ r₂.pos).dedup (p.dom ++ q.dom ++ r₁.dom ++ r₂.dom).dedup y) :
    HasDerivAt (fun z : ℝ => unit im * evalC F z) (evalC f y) y := by
  have hF : (fun z : ℝ => unit im * evalC F z) =ᶠ[𝓝 y] fun z => unit im * cval (q.u, q.v) z := (eventually_region h).mono fun z hz => by
    simp only
    rw [reim_sound s z F hq (fun e he => (hz.1 e (by simp [he])).2) fun e he => hz.2 e (by simp [he])]
  obtain ⟨hP, hd⟩ := h
  have h1 := (r₁.correct y (fun e he => hP e (by simp [he])) fun e he => hd e (by simp [he])).ofReal_comp
  have h2 := (r₂.correct y (fun e he => hP e (by simp [he])) fun e he => hd e (by simp [he])).ofReal_comp
  refine HasDerivAt.congr_of_eventuallyEq ?_ hF
  refine ((h1.add (h2.mul_const Complex.I)).const_mul (unit im)).congr_deriv ?_
  rw [reim_sound s y f hp (fun e he => (hP e (by simp [he])).2) fun e he => hd e (by simp [he])]
  cases im
  · simp [unit, cval]
  · simp only [unit, cval, ite_true, eval_minus]; push_cast; linear_combination (-(eval p.u y : ℂ)) * Complex.I_mul_I

/-- Rational points at which the answer holds. -/
def pts {f : Expr} (r : AnswerC f) : List ℚ := r.sides.flatMap Side.pts

/-- **What an answer means** around each of its points. -/
theorem near {f : Expr} (r : AnswerC f) {x₀ : ℚ} (h : x₀ ∈ r.pts) :
    ∀ᶠ y in 𝓝 (x₀ : ℝ), HasDerivAt (fun z : ℝ => unit r.im * evalC r.F z) (evalC f y) y := by
  obtain ⟨s, _, hx⟩ := List.mem_flatMap.1 h
  exact (eventually_validAt (s.valid x₀ hx)).mono fun y hy => s.holds y ⟨hy.2, hy.1⟩

/-- The proof at `x`; the points in `pts` for which the same proof works are listed too. With `brief`, a check that takes long is left out. -/
def sideAt (f F : Expr) (im : Bool) (a : Option ((g : Expr) × Answer g)) (pos : List Expr) (pts : List ℚ) (fuel : ℕ) (brief : Bool) (x : ℚ) :
    Option (Side f F im) :=
  let s (u : Expr) : Bool := evalF (ratF x) u < 0
  match hp : reim s f, hq : reim s F with
  | some p, some q =>
    if !validAt (p.pos ++ q.pos).dedup (p.dom ++ q.dom).dedup x then none else
    if brief && 300 < Short.size (add (add p.u p.v) (add q.u q.v)) then none else
      let basis := posBasis [x] (commonArgs f (CExpr.complexify F) []) (add p.u p.v) (CExpr.complexify (add q.u q.v))
      let l := [pos, [], pos.map (signed s), basis.1].filter (·.all (0 < evalF (ratF x) ·))
      let lim := if brief then 200 else 0
      match realCheck a l q.v (if im then minus p.u else p.v) fuel lim, realCheck a l q.u (if im then p.v else p.u) fuel lim with
      | some r₂, some r₁ =>
        let ok (x : ℚ) : Bool := validAt (p.pos ++ q.pos ++ r₁.pos ++ r₂.pos).dedup (p.dom ++ q.dom ++ r₁.dom ++ r₂.dom).dedup x
        if ok x then some ⟨_, _, fun _ => holds_of hp hq r₁ r₂, pts.filter ok, fun _ hx => (List.mem_filter.1 hx).2⟩ else none
      | _, _ => none
  | _, _ => none

/-- `F`, or `i F`, as an answer for `f` in the symbolic reading, if it is one around some of the points `pts`. -/
def of? (f : Expr) (im : Bool) (F : Expr) (pos : List Expr) (a : Option ((g : Expr) × Answer g)) (pts : List ℚ) (fuel : ℕ := 12) :
    Option (AnswerC f) :=
  -- what decides about the proof at `x`
  let key (x : ℚ) : List Bool × Option (Expr × Expr × Expr × Expr) :=
    let s (u : Expr) : Bool := evalF (ratF x) u < 0
    (pos.map s, do
      let p ← reim s f
      let q ← reim s F
      some (p.u, p.v, q.u, q.v))
  let t := (pts ++ (intervals (signArgs f ++ signArgs F)).filter (!pts.contains ·)).map fun x => (x, agree f F im x)
  let pts := (t.filter (·.2 ≠ some false)).map (·.1)
  -- the sides, and the keys of points without a proof
  let r := pts.foldl (fun (r : List (Side f F im) × List (List Bool × Option (Expr × Expr × Expr × Expr))) x =>
    let k := key x
    if r.1.any (·.pts.contains x) || r.2.contains k then r else match sideAt f F im a pos pts fuel (r.1 ≠ []) x with
      | some s => (r.1 ++ [s], r.2)
      | none => (r.1, k :: r.2)) ([], [])
  let every := t.all (·.2 ≠ some false)
  let named := t.all fun xb => xb.2 ≠ some false || pos.any (evalF (ratF xb.1) · ≤ 0)
  let proved := t.all fun xb => xb.2 = none || r.1.any (·.pts.contains xb.1)
  if h : r.1.flatMap Side.pts = [] then none else some ⟨im, F, pos, every, named, every && proved, a, r.1, h⟩

/-- `log (-u)` for `log u` inside a function where `neg u`. The sign there is not a constant of integration: `log (log (1 - x))`. -/
def innerLogs (neg : Expr → Bool) (inner : Bool := false) : Expr → Expr
  | add a b => add (innerLogs neg inner a) (innerLogs neg inner b)
  | mul a b => mul (innerLogs neg inner a) (innerLogs neg inner b)
  | div a b => div (innerLogs neg inner a) (innerLogs neg inner b)
  | .neg a => .neg (innerLogs neg inner a)
  | pow a n => pow (innerLogs neg inner a) n
  | root a n => root (innerLogs neg true a) n
  | exp a => exp (innerLogs neg true a)
  | log a => let b := innerLogs neg true a; log (if inner && neg a then minus b else b)
  | fn f a => fn f (innerLogs neg true a)
  | e => e

/-- `a.F`, or `i a.F`, as an answer for `f` in the symbolic reading, with other signs in inner logs if it does not hold as it is. -/
def ofAnswer? (f : Expr) (im : Bool) {g : Expr} (a : Answer g) (fuel : ℕ := 12) : Option (AnswerC f) :=
  let of (F : Expr) := of? f im F a.pos (some ⟨g, a⟩) (a.pts ++ samplePts.filter (!a.pts.contains ·)) fuel
  (of a.F).orElse fun _ => (a.pts.take 2).findSome? fun x =>
    let F := innerLogs (fun u => evalF (ratF x) u < 0) false a.F
    if F = a.F then none else of (order F)

/-- Up to three real integrands `g` with `f = g` or `f = i g` at a point in `pts`, some radicand being negative there: `(x, im, g)`. -/
def realParts (pts : List ℚ) (f : Expr) : List (ℚ × Bool × Expr) :=
  let l := pts.filterMap fun x => do
    let p ← reim (fun u => evalF (ratF x) u < 0) f
    let (im, g) ← if p.v = const 0 then some (false, p.u) else if p.u = const 0 then some (true, p.v) else none
    let v := evalF (ratF x) g
    if g ≠ f && v - v == 0 then some (x, im, g) else none
  (l.foldl (fun (acc : List (ℚ × Bool × Expr)) t => if acc.any (·.2 = t.2) then acc else acc ++ [t]) []).take 3

/-- The first of these answers, for `f` or for a real `g` with `f = g` or `f = i g` somewhere, that is an answer for `f`. -/
def first (f : Expr) (fuel : ℕ) : List (Unit → Except String ((_ : Bool) × (g : Expr) × Answer g)) → Except String (AnswerC f)
  | [] => .error "no answer"
  | t :: l => match t () with
    | .error e => match first f fuel l with
      | .ok r => .ok r
      | .error _ => .error e
    | .ok ⟨im, _, a⟩ => match ofAnswer? f im a fuel with
      | some r => .ok r
      | none => match first f fuel l with
        | .ok r => .ok r
        | .error _ => .error "the signs in logs or roots do not agree"

/-- The answers that `make` finds for `f` and, only if that does not succeed, for its `realParts`. -/
def search (f : Expr) (fuel : ℕ) (c : Conv) (make : List (Unit → Except String (Answer f)))
    (part : ℚ → Bool → (g : Expr) → Conv → Except String (Answer g)) : Except String (AnswerC f) :=
  match first f fuel (make.map fun m _ => return ⟨false, f, ← m ()⟩) with
  | .ok r => .ok r
  | .error e => match first f fuel ((realParts c.pts f).map fun (x, im, g) _ =>
      return ⟨im, g, ← part x im g { c with signs := true, pts := x :: c.pts.filter (· ≠ x) }⟩) with
    | .ok r => .ok r
    | .error _ => .error e

/-- An answer that holds at every sample point where `f` has a value: with the roots of `f` alone if that works, or else one of the forms
`given`. -/
def everySide (f : Expr) (A : CExpr) (given : List Expr) (fuel : ℕ) (c : Conv) : Option (AnswerC f) :=
  let test (F : Expr) : Option (AnswerC f) := do
    let r ← of? f false F [] none c.pts fuel
    if r.every then
      let a := (settings f F fuel []).bind fun g => Answer.mk? c.pts F g.1.pos [] fun _ hP _ hF hf => hasDerivAt_of_checkWith g.2.1 hP hF hf
      some { r with real := a.map fun a => ⟨f, a⟩ }
    else none
  (([2, 3, 1].findSome? fun own => match candidate f A false { c with own := own } with
    | .error _ => none
    | .ok (F, _) => test F).orElse fun _ => given.findSome? fun F => (test (order F)).orElse fun _ => test F)

/-- For `f`, then with square roots of negative numbers in `A`, then for the real part of `f` at a point. -/
def ofParts (f : Expr) (A : CExpr) (fuel : ℕ) (c : Conv) : Except String (AnswerC f) :=
  search f fuel c
    [fun _ => Answer.ofRealForm f A fuel c,
      -- the same unless some radicand is negative at every sample point
      fun _ => if (posBasis c.pts [] f A).2.isSome then .error "" else Answer.ofRealForm f A fuel { c with signs := true }]
    fun _ im g c => Answer.ofRealForm g (if im then .neg (.mul .I A) else A) fuel c

/-- The answer of the real-form stage. With `c.exact`, one that holds only on one side of a branch point gives way to one that holds on both. -/
def ofRealForm (f : Expr) (A : CExpr) (fuel : ℕ := 12) (c : Conv := {}) (given : List Expr := []) : Except String (AnswerC f) :=
  let r := ofParts f A fuel c
  if r.toOption.any fun b => b.every || !c.exact then r else match everySide f A given fuel c with
    | some b => .ok b
    | none => r

/-- `F` or `i F`, with the branch choices. -/
def printC (im : Bool) (F : Expr) (pos : List Expr) (c : Conv := {}) : String :=
  let s := show_ c.real F
  (if im then (if s.1 = 0 then "i*(" ++ s.2 ++ ")" else timesI s.2) else s.2) ++ printWith.notes pos c
where
  /-- `i` times a printed product: after its sign and rational coefficient. -/
  timesI (s : String) : String :=
    if s.startsWith "-" then "-" ++ go (s.drop 1).toString else go s
  go (s : String) : String :=
    let num (l : List Char) : List Char × List Char := l.span Char.isDigit
    let (n, l) := num s.toList
    let (n, l) := match l with
      | '/' :: l' => match num l' with
        | (_, '^' :: _) => (n, l)
        | ([], _) => (n, l)
        | (d, r) => (n ++ '/' :: d, r)
      | _ => (n, l)
    let c := if n = ['1'] then "" else String.ofList n ++ "*"
    match n, l with
    | [], _ => "i*" ++ s
    | _, [] => c ++ "i"
    | _, '*' :: l => c ++ "i*" ++ String.ofList l
    | _, '/' :: l => c ++ "i/" ++ String.ofList l
    | _, _ => "i*" ++ s

/-- Values for the parameters `ps`, of both signs and in two orders of size: a sample for the choices that an answer makes for them. -/
def parDraws (ps : List ℕ) : List (ℕ → Option ℚ) :=
  let sizes : List ℚ := (List.range ps.length).map fun k => if k % 2 = 0 then (7 + 2 * k) / 5 else 5 / (6 + 2 * k)
  let signs : List (List ℚ) := (ps.map fun _ => 1) :: (ps.map fun _ => -1) :: (if ps.length = 1 then [] else ps.map fun i => ps.map fun j => if i = j then -1 else 1)
  signs.flatMap fun l => [sizes, sizes.reverse].map fun m i => (ps.zip (l.zipWith (· * ·) m)).lookup i

/-- The numbers near which the values of the parameters `ps` are taken. -/
def nearText (sep : String) (ps : List ℕ) : String := String.join (ps.filterMap fun i => (parNear i).map fun n =>
  s!"{sep}{toStr (par i)} = {n / 10 ^ 6}.{(toString (10 ^ 6 + n % 10 ^ 6)).drop 1}")

/-- The factors without `x`, but with parameters, of the denominators in `e`: where one of them is `0`, `e` has no value. -/
def parDenoms (e : Expr) : List Expr := (go e).dedup
where
  go : Expr → List Expr
    | .div a b => go a ++ go b ++ factors b
    | .add a b | .mul a b => go a ++ go b
    | .neg a | .pow a _ | .root a _ | .log a | .exp a | .fn _ a => go a
    | _ => []
  factors : Expr → List Expr
    | .mul a b => factors a ++ factors b
    | .div a _ | .neg a | .pow a _ | .root a _ => factors a
    | .exp _ => []
    | e => if e.hasVar || e.pars = [] then [] else
      let ps := (e.pars.dedup.mergeSort).map par
      match toRF ps e with
      | some (p, _) => (((Expr.factors p).filter fun q => (PP.rat? q.1).isNone).flatMap fun q =>
        if q.1.length < 2 then [q.1] else (Factor.irreducible q.1).filter fun q => (PP.rat? q).isNone).map fun q =>
          polyE ps (if (q.head?.map (·.1)).getD 1 < 0 then PP.neg q else q)
      | none => [e]

/-- With the choices of root branches, and with a point where the answer holds if these are not all choices. The parameters of `f` are symbols, and a root
or a log of an expression in them has the branch that it has for the values near which the answer is proved (`ParVal`). An expression in `pos` that is
not positive for other values is a choice as well, and it is printed if the numbers do not agree there. In the real reading, these values are printed. The values
of parameters for which the answer has no value although `f` can have one, as `a = -1` for `x ^ (a + 1) / (a + 1)`, are printed too. -/
def print {f : Expr} (r : AnswerC f) (c : Conv := {}) : String :=
  let ps := f.pars.dedup
  -- the points at which the numbers do not agree, for other values of the parameters
  let bad := if ps = [] then [] else (parDraws ps).flatMap fun v =>
    let f' := setPars v f
    let F' := setPars v r.F
    ((intervals (signArgs f' ++ signArgs F')).filter fun x => agree f' F' r.im x = some false).map fun x => (v, x)
  let fails (e : Expr) : Bool := bad.any fun (v, x) => evalF (ratF x) (setPars v e) ≤ 0
  let named := r.named && bad.all fun (v, x) => r.pos.any fun e => evalF (ratF x) (setPars v e) ≤ 0
  printC r.im r.F (r.pos.filter fun e => !r.every && branchPoints [e] ≠ [] || fails e) c ++
    (let l := ((parDenoms r.F).filter (· ∉ parDenoms f)).map (nonzero c)
     if l = [] then "" else "  where " ++ ", ".intercalate l.dedup) ++
    (if named then "" else s!"  near x = {ratStr (r.pts.headD 1)}" ++ nearText ", " ps) ++
    if c.real && ps ≠ [] then "  proved within 1/10^6 of" ++ nearText " " ps else ""
where
  nonzero (c : Conv) (e : Expr) : String := toStr (Order.argE (Order.sum (Order.terms e)).1) c ++ " ≠ 0"

end AnswerC

end AntiderivCheck
