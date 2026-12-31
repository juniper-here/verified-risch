import AntiderivCheck.RealForm.AnswerC

/-!
# Real part + i · imaginary part

An optional way to print an answer `F` for `f`: on the side of a point `x` where all logs, roots and functions in `F` have a definite sign,
principal values are written `F₁ + i F₂` with two real expressions, each in its shortest form. `Parts.near` says that their derivatives are
the real and the imaginary part of `f` near `x`. A part that is constant there is `0` here, and the text says that it is constant.
-/

namespace AntiderivCheck

open Expr RealForm Filter Topology

set_option linter.unusedSectionVars false
variable [ParVal]

/-- `F₁ + i F₂` is an antiderivative of `f` near `x`, with real `F₁` and `F₂`. -/
structure Parts (f : Expr) where
  x : ℚ
  F₁ : Expr
  F₂ : Expr
  near : ∀ [ParVal], ∀ᶠ y in 𝓝 (x : ℝ), HasDerivAt (fun z : ℝ => (eval F₁ z : ℂ) + eval F₂ z * Complex.I) (evalC f y) y

namespace Parts

/-- In the printing order, with the arguments of logs as they are. -/
def sorted (e : Expr) : Expr := Order.sumE (Order.sum (Order.terms e)).1

/-- Logs with positive arguments, and `artanh (1 / u)` for `artanh u` where `|u| > 1`; `s`: is it negative? The real values are the same. -/
def positive (s : Expr → Bool) : Expr → Expr
  | log a => let a := positive s a; log (if s a then sorted (neg a) else a)
  | fn .artanh a => let a := positive s a; fn .artanh (if s (add (const 1) (neg (pow a 2))) then sorted (div (const 1) a) else a)
  | add a b => add (positive s a) (positive s b)
  | mul a b => mul (positive s a) (positive s b)
  | div a b => div (positive s a) (positive s b)
  | neg a => neg (positive s a)
  | pow a n => pow (positive s a) n
  | exp a => exp (positive s a)
  | root a q => root (positive s a) q
  | fn f a => fn f (positive s a)
  | e => e

/-- A proof that `F′ = g` at the point `x`, for a real `g`, in one of the forms `l`. -/
def real? (g : Expr) (l : List (Expr × List Expr)) (fuel : ℕ) (x : ℚ) :
    Option { F : Expr // ∀ [ParVal], ∀ᶠ y in 𝓝 (x : ℝ), HasDerivAt (fun z => eval F z) (eval g y) y } :=
  l.findSome? fun (F, pos) => match settings g F fuel pos with
    | none => none
    | some s => if h : validAt s.1.pos [F, g] x = true then
        some ⟨F, (eventually_validAt h).mono fun _ hy => hasDerivAt_of_checkWith s.2.1 hy.2 (hy.1 _ (by simp)) (hy.1 _ (by simp))⟩
      else none

/-- The antiderivative `F` of `f` on the side of `x`. -/
def of? (f F : Expr) (x : ℚ) (fuel : ℕ := 12) (c : Conv := {}) : Option (Parts f) :=
  let s (u : Expr) : Bool := evalF (ratF x) u < 0
  match hp : reim s f, reim s F with
  | some p, some q =>
    let c := { c with pts := x :: c.pts.filter (· ≠ x) }
    -- the real forms of one part, the shortest first
    let forms (g G : Expr) : List (Expr × List Expr) :=
      if (settings g (const 0) fuel []).isSome then [(const 0, [])] else
        match realForm g (.complexify G) fuel c with
        | .ok r => [(sorted (positive s r.F), r.cfg.pos), (r.F, r.cfg.pos), (G, r.cfg.pos), (G, [])]
        | .error _ => [(G, [])]
    match real? p.u (forms p.u q.u) fuel x, real? p.v (forms p.v q.v) fuel x with
    | some F₁, some F₂ => if h : validAt p.pos p.dom x = true then
        some ⟨x, F₁.1, F₂.1, by
          refine ((eventually_validAt h).and (F₁.2.and F₂.2)).mono fun y hy => ?_
          rw [reim_sound s y f hp (fun e he => (hy.1.2 e he).2) hy.1.1]
          exact hy.2.1.ofReal_comp.add (hy.2.2.ofReal_comp.mul_const Complex.I)⟩
      else none
    | _, _ => none
  | _, _ => none

/-- `F₁ + i F₂` and where it holds; a constant part is left out. -/
def print {f : Expr} (r : Parts f) : String :=
  let re : Bool := r.F₁ ≠ const 0
  let im : Bool := r.F₂ ≠ const 0
  let i := AnswerC.printC true r.F₂ []
  let s := if !im then toStr r.F₁ else if !re then i else
    toStr r.F₁ ++ if i.startsWith "-" then " - " ++ (i.drop 1).toString else " + " ++ i
  let note := match re, im with
    | true, true => ""
    | true, false => ", imaginary part constant"
    | false, true => ", real part constant"
    | false, false => ", constant"
  s ++ s!"  (near x = {ratStr r.x}{note})"

end Parts

/-- The answer as real part + i · imaginary part near `x`, by default near its first point. -/
def AnswerC.parts {f : Expr} (r : AnswerC f) (x : ℚ := r.pts.headD 1) (fuel : ℕ := 12) (c : Conv := {}) : Option (Parts f) :=
  Parts.of? f (if r.im then mul (root (const (-1)) 2) r.F else r.F) x fuel c

end AntiderivCheck
