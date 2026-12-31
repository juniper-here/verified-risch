import VerifiedRisch.Dependent
import VerifiedRisch.R2CoverG0Step
import VerifiedRisch.RootKind

/-!
# A program that builds the tower of a list of steps

The input is a list of steps, each a logarithm, an exponential or a root of a polynomial, over expressions (`Ex`) in `x`, named constants and earlier
steps. `buildTower` returns a tower (`TCode`: its procedures, as code) and the code of every step on it. `TowerBuild` proves that the codes have the
values of the steps in any differential field where the steps satisfy their equations.

* A step that is not new is rewritten: `log u = y + c` (`logIn`), `(exp u)ⁿ = c v` (`expGen`), and a root is an element of the field or needs a constant
  (`rootKind`).
* When a constant is missing (`Built.need`), the tower is started again over a larger field of constants. The constant is named by an expression in `x` and
  the steps whose value is constant, such as `log(2x) − log(x)`, and all constants are coded again after a restart. So no map between fields of
  constants is needed.
* A missing constant has a rank, read off the step that asks for it, and the ranks go down from one start to the next (`Rank.Lt`). So there is no limit on the
  number of starts. `Stop` lists the reasons to give up.
* The constants come from a `ConstSupply`: fields of constants as code, a way to add one more constant, the code of a constant expression, and a choice of
  one that vanishes among several expressions, which says which factor of a polynomial belongs to the root.
* The logarithms on the curves are those of genus `0` (`covFunG0`). `TCode.chk` tests that a root's curve has genus `0`; other roots are refused.
-/

namespace VerifiedRisch

open R2 FKt

/-! ### Expressions -/

/-- Expressions in `x`, named constants `κ`, and the steps. -/
inductive Ex (κ : Type) where
  | x
  | rat (q : ℚ)
  | const (c : κ)
  | step (i : ℕ)
  | add (a b : Ex κ)
  | mul (a b : Ex κ)
  | neg (a : Ex κ)
  | inv (a : Ex κ)
  deriving Repr

namespace Ex

variable {κ : Type}

/-- `Σ pᵢ gⁱ`. -/
def horner (g : Ex κ) : List (Ex κ) → Ex κ
  | [] => rat 0
  | c :: p => add c (mul g (horner g p))

/-- `aⁿ`. -/
def pow (a : Ex κ) : ℕ → Ex κ
  | 0 => rat 1
  | n + 1 => mul a (pow a n)

/-- The first named constant for which there is no code. -/
def missing (has : Ex κ → Bool) : Ex κ → Option (Ex κ)
  | const c => if has (const c) then none else some (const c)
  | add a b | mul a b => (missing has a).orElse fun _ ↦ missing has b
  | neg a | inv a => missing has a
  | _ => none

end Ex

/-- A step: `log u`, `exp u`, or a root of the polynomial with coefficients `p`. -/
inductive TStep (κ : Type) where
  | log (u : Ex κ)
  | exp (u : Ex κ)
  | root (p : List (Ex κ))
  deriving Repr

/-! ### Towers as code -/

/-- A tower as code: its procedures, a test that the logarithms on the curve of a root are known, and an expression for every code. -/
structure TCode (κ : Type) where
  α : Type
  P : RischOps α
  X : ExtOps α
  chk : GPoly α → Bool
  toEx : α → Ex κ

namespace TCode

variable {κ : Type} (T : TCode κ)

/-- The value of a polynomial at `g`. -/
def polyEx (g : Ex κ) (p : GPoly T.α) : Ex κ := .horner g (p.map T.toEx)

/-- The value of a rational function at `g`. -/
def fracEx (g : Ex κ) (c : GFrac T.α) : Ex κ := .mul (T.polyEx g c.1) (.inv (T.polyEx g c.2))

/-- Adjoin a root `g` of `F`. -/
def alg (F : GPoly T.α) (g : Ex κ) : TCode κ where
  α := GPoly T.α
  P := algOps T.P T.X F
  X := T.X.alg T.P.O F
  chk G := match towerPrim T.P.O F G with
    | some (_, H) => T.chk H
    | none => true
  toEx := T.polyEx g

/-- Are the logarithms on the curve `F` over `K(t)` known? For a curve of genus `0` they are. -/
def chkStep (exp : Bool) (η : T.α) (D : StepData T.α) (F : GPoly (GFrac T.α)) : Bool :=
  let G := (closExt T.P exp η F).1
  let O₂ := (T.P.O.algExt G).nmonomial (ktW (T.P.O.algExt G) exp (D.eta G))
  let F₂ := stepPoly T.P T.X exp η D F
  let n := degOf O₂ F₂
  let fs := scaleRow n (algOps T.P T.X G) O₂ (scaleDen n (algOps T.P T.X G) O₂ F₂) F₂
  T.chk G && g0Chk n (T.P.O.algExt G) fs (oW0 (T.P.O.algExt G) n fs)

/-- Adjoin `x` to a field of constants. -/
def x : TCode κ where
  α := GFrac T.α
  P := xOps T.P
  X := T.X.step T.P false T.P.O.one (xStep T.P T.X (covFunG0 T.P T.X))
  chk := T.chkStep false T.P.O.one (xStep T.P T.X (covFunG0 T.P T.X))
  toEx := T.fracEx .x

/-- Adjoin `g = log u` or `g = exp u`. -/
def ext (exp : Bool) (u : T.α) (g : Ex κ) : TCode κ where
  α := GFrac T.α
  P := ktOps T.P exp u
  X := T.X.step T.P exp (ktEta T.P.O exp u) (ktStep T.P T.X exp u (covFunG0 T.P T.X))
  chk := T.chkStep exp (ktEta T.P.O exp u) (ktStep T.P T.X exp u (covFunG0 T.P T.X))
  toEx := T.fracEx g

end TCode

/-- An element of `K` in `K(t)`. -/
def fracC {α : Type} (O : COps α) (a : α) : GFrac α := ([a], [O.one])

/-- `t`. -/
def fracT {α : Type} (O : COps α) : GFrac α := (tPoly O, [O.one])

/-! ### The steps -/

/-- A field of constants as code: the procedures, an expression for every code, and the codes of constant expressions. -/
structure ConstCode (κ : Type) where
  α : Type
  P : RischOps α
  fac : GPoly α → List (GPoly α)
  toEx : α → Ex κ
  ofEx : Ex κ → Option α

/-- Where the constants come from. `add s e` is a field of constants that also has the constant `e`; `pick l` is the place of an expression in `l`
whose value is `0`. -/
structure ConstSupply (κ : Type) where
  S : Type
  code : S → ConstCode κ
  add : S → Ex κ → Option S
  pick : List (Ex κ) → Option ℕ

/-- A tower, the codes of the constants and of `x`, and those of the steps so far. -/
structure BState (κ : Type) where
  T : TCode κ
  cst : Ex κ → Option T.α
  xc : T.α
  cs : List T.α

/-- Reasons to stop without a tower. -/
inductive Stop (κ : Type) where
  /-- A step refers to a later one. -/
  | later
  /-- `log 0`. -/
  | logZero
  /-- A root of the polynomial `0`. -/
  | rootZero
  /-- No factor of the polynomial was shown to be the one that vanishes. -/
  | factor
  /-- A root whose curve has genus 1 or more: the logarithms on it are not known. -/
  | genus
  /-- The constant `e` has no code, although it is named in the input or lies in the field of constants. -/
  | noCode (e : Ex κ)
  /-- No field with the constant `e` was found. -/
  | noField (e : Ex κ)
  deriving Repr

/-- How far a missing constant is from the end: the number of steps from the one that asks for it, its exponent `n` if it is an exponential, whether the
constant is for `(exp u)ⁿ` itself, and the degree of the root. -/
abbrev Rank := ℕ × ℕ × ℕ × ℕ

/-- The lexicographic order. -/
def Rank.Lt (a b : Rank) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ (a.2.2.1 < b.2.2.1 ∨ a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2))

instance : DecidableRel Rank.Lt := fun a b ↦ by unfold Rank.Lt; infer_instance

lemma Rank.lt_iff {a b : Rank} : a.Lt b ↔ Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) a b := by
  simp only [Rank.Lt, Prod.lex_def]

lemma Rank.wf : WellFounded Rank.Lt := by
  have h := WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))
  exact Subrelation.wf (fun h ↦ Rank.lt_iff.1 h) h

instance : WellFoundedRelation Rank := ⟨Rank.Lt, Rank.wf⟩

/-- The result of a step: a value, a missing constant with the number of the step that asks for it and the rest of its rank, or a reason to stop. -/
inductive Built (κ : Type) (β : Type 1) : Type 1 where
  | ok (b : β)
  | need (i : ℕ) (r : ℕ × ℕ × ℕ) (e : Ex κ)
  | stop (w : Stop κ)

/-- The next step. -/
def Built.bind {κ : Type} {β γ : Type 1} (r : Built κ β) (f : β → Built κ γ) : Built κ γ :=
  match r with
  | .ok b => f b
  | .need i r e => .need i r e
  | .stop w => .stop w

/-- The least power `n > 0` of `exp u` that is an element `v` of the field up to a constant. -/
def expGen {α : Type} (P : RischOps α) (u : α) : Option (ℕ × α) :=
  (expIn P u).bind fun r ↦ (List.range r.1.natAbs).findSome? fun k ↦
    (kerGen P (P.O.neg (P.O.mul (P.O.natCast (k + 1)) (P.O.deriv u)))).map fun v ↦ (k + 1, v)

namespace BState

variable {κ : Type}

/-- `C(x)`. -/
def start (C : ConstCode κ) : BState κ where
  T := TCode.x ⟨C.α, C.P, constExt C.P C.fac, fun _ ↦ true, C.toEx⟩
  cst e := (C.ofEx e).map (fracC C.P.O)
  xc := fracT C.P.O
  cs := []

variable (B : BState κ)

/-- The next step, as an expression. -/
def cur : Ex κ := .step B.cs.length

/-- The code of an expression. -/
def code : Ex κ → Option B.T.α
  | .x => some B.xc
  | .rat q => some (ratCode B.T.P.O q)
  | .const c => B.cst (.const c)
  | .step i => B.cs[i]?
  | .add a b => do return B.T.P.O.add (← code a) (← code b)
  | .mul a b => do return B.T.P.O.mul (← code a) (← code b)
  | .neg a => do return B.T.P.O.neg (← code a)
  | .inv a => do return B.T.P.O.inv (← code a)

/-- The code of an expression. -/
def eval (e : Ex κ) (f : B.T.α → Built κ (BState κ)) : Built κ (BState κ) :=
  match B.code e with
  | some c => f c
  | none => match e.missing fun c ↦ (B.cst c).isSome with
    | some k => .stop (.noCode k)
    | none => .stop .later

/-- The step has the code `c`. -/
def push (c : B.T.α) : BState κ := { B with cs := B.cs ++ [c] }

/-- The step has the code `c` in the tower `T`, into which `f` maps the tower so far. -/
def grow (T : TCode κ) (f : B.T.α → T.α) (c : T.α) : BState κ := ⟨T, fun e ↦ (B.cst e).map f, f B.xc, B.cs.map f ++ [c]⟩

/-- The code of the constant `k`, or it is missing. -/
def withConst (r : ℕ × ℕ × ℕ) (k : Ex κ) (f : B.T.α → Built κ (BState κ)) : Built κ (BState κ) :=
  match B.cst k with
  | some d => f d
  | none => .need B.cs.length r k

/-- The step is a root of the irreducible polynomial `q`; `n` is for the rank. -/
def addIrr (n : ℕ) (q : GPoly B.T.α) : Built κ (BState κ) :=
  match rootKind B.T.P B.T.X q with
  | .old r => .ok (B.push r)
  | .new => if B.T.chk q then .ok (B.grow (B.T.alg q B.cur) (fun a ↦ [a]) (tPoly B.T.P.O)) else .stop .genus
  | .const z _ => .need B.cs.length (n, 0, degOf B.T.P.O q) (B.T.polyEx B.cur z)

/-- The step is a root of `p`. -/
def addRoot (pick : List (Ex κ) → Option ℕ) (n : ℕ) (p : GPoly B.T.α) : Built κ (BState κ) :=
  if GPoly.trim B.T.P.O p = [] then .stop .rootZero else
    match B.T.X.fac p with
    | [q] => B.addIrr n q
    | qs => match (pick (qs.map (B.T.polyEx B.cur))).bind (qs[·]?) with
      | some q => B.addIrr n q
      | none => .stop .factor

/-- The step is `log u`. -/
def addLog (u : B.T.α) : Built κ (BState κ) :=
  if B.T.P.O.isZero u then .stop .logZero else
    match logIn B.T.P u with
    | none => .ok (B.grow (B.T.ext false u B.cur) (fracC B.T.P.O) (fracT B.T.P.O))
    | some y => B.withConst (0, 0, 0) (.add B.cur (.neg (B.T.toEx y))) fun d ↦ .ok (B.push (B.T.P.O.add d y))

/-- The step is `exp u`. -/
def addExp (pick : List (Ex κ) → Option ℕ) (u : B.T.α) : Built κ (BState κ) :=
  match expGen B.T.P u with
  | none => .ok (B.grow (B.T.ext true u B.cur) (fracC B.T.P.O) (fracT B.T.P.O))
  | some (n, v) => B.withConst (n, 1, 0) (.mul (B.cur.pow n) (.inv (B.T.toEx v))) fun d ↦
    let w := B.T.P.O.mul d v
    if n = 1 then .ok (B.push w)
    else B.addRoot pick n (B.T.P.O.neg w :: (List.replicate (n - 1) B.T.P.O.zero ++ [B.T.P.O.one]))

/-- The codes of a list of expressions. -/
def evalList : List (Ex κ) → (List B.T.α → Built κ (BState κ)) → Built κ (BState κ)
  | [], f => f []
  | e :: es, f => B.eval e fun c ↦ evalList es fun cs ↦ f (c :: cs)

/-- **One step.** -/
def add (pick : List (Ex κ) → Option ℕ) : TStep κ → Built κ (BState κ)
  | .log u => B.eval u B.addLog
  | .exp u => B.eval u (B.addExp pick)
  | .root p => B.evalList p (B.addRoot pick 0)

/-- All steps, one after the other. -/
def run (pick : List (Ex κ) → Option ℕ) : List (TStep κ) → BState κ → Built κ (BState κ)
  | [], B => .ok B
  | s :: ss, B => (B.add pick s).bind (run pick ss)

end BState

/-- Starts from the constants `s`, for missing constants of rank below `r`. -/
def buildFrom {κ : Type} (Q : ConstSupply κ) (steps : List (TStep κ)) (r : Rank) (s : Q.S) : Built κ (BState κ) :=
  match BState.run Q.pick steps (.start (Q.code s)) with
  | .need i r' e =>
    if _h : Rank.Lt (steps.length - i, r') r then
      match Q.add s e with
      | some s' => buildFrom Q steps (steps.length - i, r') s'
      | none => .stop (.noField e)
    else .stop (.noCode e)
  | r => r
termination_by r

/-- **The tower of a list of steps** over the constants `s`. -/
def buildTower {κ : Type} (Q : ConstSupply κ) (steps : List (TStep κ)) (s : Q.S) : Built κ (BState κ) := buildFrom Q steps (steps.length + 1, 0, 0, 0) s

end VerifiedRisch
