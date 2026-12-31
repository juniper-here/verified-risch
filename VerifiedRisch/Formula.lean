import AntiderivCheck.RealForm.AnswerC
import VerifiedRisch.FormulaChange
import VerifiedRisch.TowerRootSupply

/-!
# From a formula to a printed answer

The input is a formula of `AntiderivCheck` (`Expr`).

1. `CExpr.complexify` writes it with exponentials, logarithms and roots.
2. `changes` rewrites it with fewer roots, exponentials or logarithms where it can (`FormulaChange`).
3. `read` lists the steps over `x` and the constants (`FormulaText`), and `towerAt` builds their tower at the first of some points where every step has a value.
4. The integrator of the tower decides, and `Back.answer` writes an elementary antiderivative with complex logarithms and exponentials.
5. `AnswerC.ofRealForm` finds a real form of it and checks the derivative.

Every stage gives a result or the reason why there is none (`Verdict`).

What is proved: a printed answer carries the proof that its derivative is the integrand (`AnswerC`). "Not elementary" is proved for the
integrand (`decide_notElem` in `ChangeSound`), after a change of the variable too, unless it is marked "one step unproved". The changes of the variable and
the writing of an answer are not verified, and an antiderivative that is not printed is not checked.
-/

namespace VerifiedRisch.Formula

open AntiderivCheck CTower

/-- What the path says about a formula. -/
inductive Verdict where
  /-- Elementary, with an antiderivative. -/
  | elem (F : Cx)
  /-- Elementary, but the antiderivative is not written as a formula. `same` as for `notElem`. -/
  | elemOnly (same : Bool) (why : String)
  /-- An antiderivative found although the logarithms on a curve of genus `1` or more are not all known: right if its derivative is. -/
  | found (F : Cx)
  /-- Not elementary near the value of `v` at `p`. `same`: this is proved for the formula itself, not only for the integrand after a change of the variable,
  and the integrand has a value there (`decide_notElem`). -/
  | notElem (same : Bool) (p : QI) (v : Cx)
  /-- No verdict. -/
  | refused (stage why : String)

/-- The points at which a tower is tried, `a + b i` as `(a, b)`. -/
def points : List QI := [(0, 0), (1, 0), (2, 0), (1 / 2, 0), (3, 0), (1 / 3, 0), (-1, 0), (-2, 0), (5, 0), (-1 / 2, 0), (3 / 5, 4 / 5), (0, 2)]

/-- The reason of a stop in words. -/
def why : Stop CExpr → String × String
  | .later => ("tower", "a step refers to a later one")
  | .logZero => ("tower", "log 0")
  | .rootZero => ("tower", "a root of the zero polynomial")
  | .factor => ("tower", "not shown which factor belongs to a root")
  | .genus => ("tower", "a curve of genus 1 or more")
  | .noCode _ => ("constants", "a constant without a code")
  | .noField _ => ("constants", "no field with a constant")

/-- The steps of a formula and the formula over them. -/
def steps (f : Cx) : Except String (Array Step × Ex CExpr) := do
  let (e, s) ← (read f).run { info := ({} : Info).collect f }
  return (s.steps.map (·.2), e)

/-- The steps one after the other, without the test that all logarithms on the curves are known, with more constants at most `fuel` times. -/
def runFree (Q : ConstSupply CExpr) (steps : List (TStep CExpr)) : ℕ → Q.S → Option (BState CExpr)
  | 0, _ => none
  | fuel + 1, s =>
    let free (B : BState CExpr) : BState CExpr := { B with T := { B.T with chk := fun _ ↦ true } }
    match steps.foldl (fun (r : Built CExpr (BState CExpr)) t ↦ r.bind fun B ↦ (free B).add Q.pick t) (Built.ok (BState.start (Q.code s))) with
    | .ok B => some B
    | .need _ _ e => (Q.add s e).bind (runFree Q steps fuel)
    | .stop _ => none

/-- The tower of a list of steps at `x₀` (`runFree`): "not elementary" means nothing in it. -/
def towerFree (x₀ : CExpr) (steps : List (TStep CExpr)) (fs : List (Ex CExpr)) : Option (BState CExpr) :=
  let es := ((steps.flatMap TStep.args ++ fs).flatMap Ex.consts).map piNorm
  match stepVals x₀ [] steps with
  | none => none
  | some vs => if h : rcOk (rootsFor es) = true ∧ (towerR (rootsFor es) es).check = true then runFree (supplyR x₀ (valFn vs)) steps 20 ⟨⟨es, h⟩, none⟩ else none

/-- Look for an antiderivative with the logarithms that are known. -/
def search (f : Cx) : Option Cx := do
  let (l, e) ← (steps f).toOption
  let ts := l.toList.map Step.step
  let p ← points.find? fun p ↦ (stepVals (.num p) [] ts).isSome
  match towerFree (.num p) ts [e] with
  | none => none
  | some B => match B.T.P.integrate (← B.code e) with
    | .nonElem => none
    | .elem g logs => (Back.answer B.T (l.map Step.form) g logs).toOption

/-- Is it shown that `e` has a value at `p`, where the steps have the values `vs`? -/
def hasValue (e : Ex CExpr) (p : QI) (vs : Option (List CExpr)) : Bool := vs.elim false fun vs ↦ e.reg (.num p) (valFn vs)

/-- The verdict of the tower of the steps `l` for the expression `e` in them, at the first of the points where every step has a value, and `e` has one or
not as `value` says. The next one is tried if the point lies on the branch cut of a root, so that no factor belongs to the root. -/
def decideAt (l : Array Step) (e : Ex CExpr) (value : Bool) : List QI → Verdict
  | [] => .refused "point" "no point where every step is shown to have a value"
  | p :: ps =>
    let ts := l.toList.map Step.step
    let vs := stepVals (.num p) [] ts
    if vs.isNone || hasValue e p vs != value then decideAt l e value ps else
    match towerAt (.num p) ts [e] with
    | .noValue => .refused "point" "no value"
    | .noConsts => .refused "constants" "no field for the constants of the integrand"
    | .stop .factor => match decideAt l e value ps with
      | .refused _ _ => .refused (why .factor).1 (why .factor).2
      | v => v
    | .stop w => .refused (why w).1 (why w).2
    | .ok B => match B.code e with
      | none => .refused "constants" "a constant of the integrand without a code"
      | some a => match B.T.P.integrate a with
        | .nonElem => .notElem value p .var
        | .elem g logs => match Back.answer B.T (l.map Step.form) g logs with
          | .ok F => .elem F
          | .error w => .elemOnly true w

/-- **Decide a formula** by the tower of its steps, at a point where the formula has a value if there is one among `points`. A pole with a residue is no
derivative of a meromorphic function at all, so "not elementary" would say nothing there. -/
def decideHere (f : Cx) : Verdict :=
  match steps f with
  | .error e => .refused "reading" e
  | .ok (l, e) => match decideAt l e true points with
    | .refused s w => match decideAt l e false points with
      | .refused _ _ => .refused s w
      | v => v
    | v => v

/-- **Decide a formula**, after changes of the variable. Without `tryAll`, `search` is not used. "Not elementary" for the changed integrand is confirmed
by `decideHere` for `pulled f`, which is a proof for `f` (`decide_notElem`). -/
def decide (f : Cx) (tryAll : Bool := true) : Verdict :=
  let ch := changes f
  if (({} : Info).collect ch.f).roots.any fun (w, n) ↦ (frac? (Scal.of f) w).elim false (genusPos (Scal.of f) n) then
    -- the tower would stop at such a curve, after a longer computation
    match if tryAll then search ch.f else none with
    | some F => .found (ch.back F)
    | none => .refused "tower" (why .genus).2
  else if ch.f = f then decideHere f else
  match decideHere ch.f with
  | .elem F => .elem (ch.back F)
  | .elemOnly _ w => .elemOnly false w
  | .notElem _ p _ => match decideHere (pulled f) with
    | .notElem true p _ => .notElem true p (pulledVar f)
    | .elem _ | .elemOnly _ _ => .refused "change of the variable" "it leads to another branch"
    | _ => match decideHere f with
      | .refused _ _ => .notElem false p (changes f).x
      | v => v
  | v => v

/-- The point of `notElem` in words. -/
def pointText (p : QI) (v : Cx) : String :=
  match Back.num (comp (.add (.const p.1) (.mul (.const p.2) .I)) v) with
  | none => "at an unknown point"
  | some (a, b) =>
    let t (a : Float) : String := let n := (a.abs * 10000 + 0.5).floor.toUInt64.toNat
      let d := ((toString (10000 + n % 10000)).drop 1).toString.toList.reverse.dropWhile (· = '0')
      (if a < 0 ∧ n ≠ 0 then "-" else "") ++ toString (n / 10000) ++ if d.isEmpty then "" else "." ++ String.ofList d.reverse
    "near x = " ++ t a ++ if b.abs < 5e-5 then "" else (if b < 0 then " - " else " + ") ++ t b.abs ++ "*i"

/-! ### Parameters

A parameter `a` runs as a number (`parConst`). Where a root of it is needed, as in `√(1 + a x²)`, or where `p` divides a number in the formula, it runs as a power of such a number,
which has the root. So the parameters are renumbered first, and the answer is written with the old numbers. A verdict is one for the parameters as symbols: a
printed answer has the integrand as its derivative for all values of the parameters near the numbers, so in the differential field with these symbols, and the roots
and logs have the branches that they have there; "not elementary" holds for the symbols by `withParams_notElem`. -/

/-- Renumber the parameters. -/
def renumber (σ : ℕ → ℕ) : Cx → Cx
  | .add a b => .add (renumber σ a) (renumber σ b)
  | .mul a b => .mul (renumber σ a) (renumber σ b)
  | .div a b => .div (renumber σ a) (renumber σ b)
  | .neg a => .neg (renumber σ a)
  | .pow a n => .pow (renumber σ a) n
  | .root a n => .root (renumber σ a) n
  | .exp a => .exp (renumber σ a)
  | .log a => .log (renumber σ a)
  | .fn (.par i) a => .fn (.par (σ i)) a
  | .fn f a => .fn f (renumber σ a)
  | a => a

/-- The parameters in a formula, each once. -/
def params (f : Cx) : List ℕ := (pars f).dedup

/-- The primes of the rational numbers in a formula, as numbers that they divide. -/
def nums : Cx → List ℕ
  | .add a b | .mul a b | .div a b => nums a ++ nums b
  | .neg a | .pow a _ | .root a _ | .exp a | .log a | .fn _ a => nums a
  | .const c => [c.num.natAbs, c.den]
  | _ => []

/-- Old and new numbers of the parameters that cannot run as `log p`: those of which a root is needed, and those whose prime divides a number in the formula, as in
`exp a − 23`, since `exp (log p) = p`. -/
def newNumbers (f : Cx) : List (ℕ × ℕ) :=
  let roots := (Scal.constsOf (changes f).f).filterMap fun | .root a n => some (params a, n) | _ => none
  let ps := params f
  let ns := (nums f).filter (· ≠ 0)
  let apart (j : ℕ) : Bool := (parPrime j).elim false fun p ↦ ns.all fun n ↦ n % p ≠ 0
  ps.foldl (fun l i ↦
    let m := ((roots.filter (·.1.contains i)).map (·.2)).foldl Nat.lcm 1
    let free (j : ℕ) : Bool := ((parPow j).elim false fun k ↦ k ≠ 1 && k % m = 0) && !ps.contains j && l.all (·.2 ≠ j) && apart j
    if m = 1 ∧ apart i ∨ parPow i ≠ some 1 then l else match (List.range 60).find? free with
      | some j => (i, j) :: l
      | none => l) []

/-- The number that the parameter `i` of `f` runs as. -/
def newNumber (f : Cx) (i : ℕ) : ℕ := ((newNumbers f).find? (·.1 = i)).elim i (·.2)

/-- Does `f` have a value where `v` has its value at the point `p`? -/
def hasValueAt (f : Cx) (p : QI) (v : Cx) : Bool := ((valueAt (some (.num p)) v).bind fun b => valueAt (some b) f).isSome

/-- The verdict of `by'` for a formula with parameters. "Not elementary" is proved if no two parameters run as one number and `f` has a value at the point. -/
def withParams (by' : Cx → Verdict) (f : Cx) : Verdict :=
  if params f = [] then by' f else
  let l := newNumbers f
  let σ (i : ℕ) := (l.find? (·.1 = i)).elim i (·.2)
  let back (i : ℕ) := (l.find? (·.2 = i)).elim i (·.1)
  match by' (renumber σ f) with
  | .elem F => .elem (renumber back F)
  | .found F => .found (renumber back F)
  | .notElem s p v => .notElem (s && Decidable.decide ((params f).map σ).Nodup && hasValueAt (renumber σ f) p v) p v
  | v => v

/-- A verdict as text, `(verdict, details)`; an antiderivative goes to `ans`. "Not elementary" is proved near a point that the details name, and for parameters
that are transcendental over the other constants and each other: `1 / (1 + x ^ a)` is elementary for each rational `a`. -/
def said (f : Expr) (v : Verdict) (ans : Cx → Bool → String × String) : String × String :=
  let g := RealForm.CExpr.complexify f
  let ps := params g
  let mark (same : Bool) := (if ps = [] then "" else " for symbolic parameters") ++ if same then "" else ", one step unproved"
  match v with
  | .refused s w => (s!"refused: {s}: {w}", "")
  | .notElem s p v => ("not elementary" ++ mark s, pointText p v ++ if ps = [] then "" else
      ", with " ++ ", ".intercalate (ps.map fun i ↦ RealForm.toStr (.fn (.par i) (.const 0))) ++ " transcendental over the other constants" ++ if ps.length = 1 then "" else " and each other")
  | .elemOnly s w => ("elementary" ++ (if ps = [] then "" else " for symbolic parameters") ++ ", not written" ++ (if s && ps = [] then "" else ", one step unproved"), w)
  | .elem F => note ps (ans F true)
  | .found F => note ps (ans F false)
where
  note (ps : List ℕ) (r : String × String) : String × String := if ps ≠ [] ∧ r.1 = "elementary" then (r.1 ++ " for symbolic parameters", r.2) else r

/-- The verdict alone, as text. -/
def verdict (f : Expr) (by' : Cx → Verdict := decide) : String × String :=
  said f (withParams by' (RealForm.CExpr.complexify f)) fun _ _ ↦ ("an antiderivative, not checked", "")

/-- **The answer of the path as text**: `(verdict, details)`. -/
def run (f : Expr) (c : RealForm.Conv := {}) (by' : Cx → Verdict := decide) : String × String :=
  said f (withParams by' (RealForm.CExpr.complexify f)) fun F known ↦ match AnswerC.ofRealForm f F 12 c with
    | .ok r => ("elementary", text r)
    | .error e => (if known then "an antiderivative, not checked" else "refused: an antiderivative was found, but the check of its derivative failed", e)
where
  /-- The printed answer, with the points around which its derivative is proved if these are not on all the intervals on which its numbers agree. -/
  text {f : Expr} (r : AnswerC f) : String :=
    r.print c ++ if r.proved || !r.every then "" else "  proved around x = " ++ ", ".intercalate (r.sides.filterMap fun s ↦ s.pts.head?.map RealForm.ratStr)

end VerifiedRisch.Formula
