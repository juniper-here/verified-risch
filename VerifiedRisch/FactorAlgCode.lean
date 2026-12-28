import VerifiedRisch.FinExt
import VerifiedRisch.AlgLevel
import VerifiedRisch.R2PrimEltSpec

/-!
# Factors over `K[y]/(F)`: the code (Trager's method)

For `p` over `L = K[y]/(F)` (`facAlg`):

1. `Q = p / gcd(p, p′)`, the squarefree part;
2. the first shift `s` (`≤ (n d)²`) for which the norm `N_s(Z) = Norm(Q(Z − s y))` is squarefree;
   the norm is interpolated from the values `Norm(Q(i − s y))` at `i = 0, …, n d` (`faNormPoly`);
3. the irreducible factors `g` of `N_s` over `K` (the procedure `fac`);
4. for each `g`, `d = gcd(Q(Z − s y), g)` over `L`; when it is not constant, `d(Z + s y)` made monic.
-/

open Polynomial

namespace VerifiedRisch

section Code

variable {α : Type*} (O : COps α)

/-- The generator `y` of `K[y]/(F)`. -/
def faY : GPoly α := [O.zero, O.one]

/-- A constant of `K` as an element of `K[y]/(F)`. -/
def faConst (c : α) : GPoly α := [c]

/-- Horner evaluation of `p` at `x`. -/
def faEval {β : Type*} (A : COps β) (p : GPoly β) (x : β) : β :=
  p.foldr (fun a acc ↦ A.add a (A.mul x acc)) A.zero

/-- `P(Z − c)`. -/
def faShift {β : Type*} (A : COps β) (c : β) (P : GPoly β) : GPoly β :=
  P.foldr (fun a acc ↦ GPoly.add A [a] (GPoly.mul A acc [A.neg c, A.one])) []

/-- The first `n` coordinates of `w`. -/
def faCoords (n : ℕ) (w : GPoly α) : List α := (List.range n).map fun j ↦ w.getD j O.zero

/-- The rows of the matrix of multiplication by `a` on `K[y]/(F)`, in the basis `1, y, …, yⁿ⁻¹`. -/
def faRows (Fc : GPoly α) (n : ℕ) (a : GPoly α) : List (List α) :=
  (List.range n).map fun i ↦
    faCoords O n (GPoly.algRed O Fc (GPoly.mul O (GPoly.monomial O i O.one) a))

/-- The norm `K[y]/(F) → K` of `a`, as the determinant of the matrix of multiplication. -/
def faNorm (Fc : GPoly α) (n : ℕ) (a : GPoly α) : α := R2.detK O n (faRows O Fc n a)

/-- The norm of `Q(Z − s y)`, interpolated from its values at `0, …, n d`. -/
def faNormPoly (Fc : GPoly α) (n : ℕ) (Q : GPoly (GPoly α)) (s : ℕ) : GPoly α :=
  let A := O.algExt Fc
  R2.interp O ((List.range (n * (Q.length - 1) + 1)).map fun i ↦
    faNorm O Fc n (faEval A Q (A.add (A.natCast i) (A.neg (A.mul (A.natCast s) (faY O))))))

/-- The first shift `s ≤ (n d)²` whose norm polynomial is squarefree. -/
def faGoodShift (Fc : GPoly α) (n : ℕ) (Q : GPoly (GPoly α)) : ℕ :=
  ((List.range ((n * (Q.length - 1)) ^ 2 + 1)).find? fun s ↦
    R2.sqfreeP O (faNormPoly O Fc n Q s)).getD 0

/-- The monic associate. -/
def faMonic {β : Type*} (A : COps β) (q : GPoly β) : GPoly β :=
  GPoly.smul A (A.inv (GPoly.lead A (GPoly.trim A q))) (GPoly.trim A q)

/-- The shift `s y` as an element of `K[y]/(F)`. -/
def faC (Fc : GPoly α) (s : ℕ) : GPoly α :=
  (O.algExt Fc).mul ((O.algExt Fc).natCast s) (faY O)

/-- `Q(Z − s y)`. -/
def faQs (Fc : GPoly α) (Q : GPoly (GPoly α)) (s : ℕ) : GPoly (GPoly α) :=
  faShift (O.algExt Fc) (faC O Fc s) Q

/-- The common factor of `Q(Z − s y)` and a factor `g` of the norm polynomial. -/
def faD (Fc : GPoly α) (Q : GPoly (GPoly α)) (s : ℕ) (g : GPoly α) : GPoly (GPoly α) :=
  GPoly.gcd (O.algExt Fc) (faQs O Fc Q s) (g.map (faConst))

/-- The factor over `K[y]/(F)` of `Q` found from the factor `g` of the norm polynomial, if any. -/
def faCand (Fc : GPoly α) (Q : GPoly (GPoly α)) (s : ℕ) (g : GPoly α) : Option (GPoly (GPoly α)) :=
  if (GPoly.trim (O.algExt Fc) (faD O Fc Q s g)).length ≤ 1 then none
  else some (faMonic (O.algExt Fc) (faShift (O.algExt Fc) ((O.algExt Fc).neg (faC O Fc s))
    (faD O Fc Q s g)))

end Code

/-- Factors over `K[y]/(F)`, from factors over `K` (Trager). -/
def facAlg {α : Type*} (O : COps α) (fac : GPoly α → List (GPoly α)) (Fc : GPoly α)
    (p : GPoly (GPoly α)) : List (GPoly (GPoly α)) :=
  let A := O.algExt Fc
  if GPoly.trim A p = [] then []
  else
    let Q := GPoly.div A p (GPoly.gcd A p (GPoly.derivX A p))
    let n := (GPoly.trim O Fc).length - 1
    let s := faGoodShift O Fc n Q
    (fac (faNormPoly O Fc n Q s)).filterMap (faCand O Fc Q s)

end VerifiedRisch
