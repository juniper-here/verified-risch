import VerifiedRisch.CodeEval
import VerifiedRisch.FinExt
import VerifiedRisch.AlgLevel
import VerifiedRisch.R2PrimEltSpec
import VerifiedRisch.R2Moeb
import VerifiedRisch.R2HermStep

/-!
# Factors over `K[y]/(F)`: the code (Trager's method)

For `p` over `L = K[y]/(F)` (`facAlg`):

1. `Q = p / gcd(p, p′)`, the squarefree part, made monic (so that the norm has small coefficients);
2. the first shift `s` (`≤ (n d)²`) for which the norm `N_s(Z) = Norm(Q(Z − s y))` is squarefree;
   the norm is interpolated from the values `Norm(Q(i − s y))` at `i = 0, …, n d` (`faNormPoly`);
3. the irreducible factors `g` of `N_s` over `K` (the procedure `fac`);
4. for each `g`, `d = gcd(Q(Z − s y), g)` over `L`; when it is not constant, `d(Z + s y)` made monic.
-/

open Polynomial

namespace VerifiedRisch

section Code

variable {α : Type*} (O : COps α)

/-- A constant of `K` as an element of `K[y]/(F)`. -/
def faConst (c : α) : GPoly α := [c]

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
    faNorm O Fc n (horner A id (A.add (A.natCast i) (A.neg (A.mul (A.natCast s) (R2.tPoly O)))) Q))

/-- The first shift `s ≤ (n d)²` whose norm polynomial is squarefree. -/
def faGoodShift (Fc : GPoly α) (n : ℕ) (Q : GPoly (GPoly α)) : ℕ :=
  ((List.range ((n * (Q.length - 1)) ^ 2 + 1)).find? fun s ↦
    R2.sqfreeP O (faNormPoly O Fc n Q s)).getD 0

/-- The shift `s y` as an element of `K[y]/(F)`. -/
def faC (Fc : GPoly α) (s : ℕ) : GPoly α :=
  (O.algExt Fc).mul ((O.algExt Fc).natCast s) (R2.tPoly O)

/-- `Q(Z − s y)`. -/
def faQs (Fc : GPoly α) (Q : GPoly (GPoly α)) (s : ℕ) : GPoly (GPoly α) :=
  R2.shiftP (O.algExt Fc) ((O.algExt Fc).neg (faC O Fc s)) Q

/-- The common factor of `Q(Z − s y)` and a factor `g` of the norm polynomial. -/
def faD (Fc : GPoly α) (Q : GPoly (GPoly α)) (s : ℕ) (g : GPoly α) : GPoly (GPoly α) :=
  GPoly.gcd (O.algExt Fc) (faQs O Fc Q s) (g.map (faConst))

/-- The factor over `K[y]/(F)` of `Q` found from the factor `g` of the norm polynomial, if any. -/
def faCand (Fc : GPoly α) (Q : GPoly (GPoly α)) (s : ℕ) (g : GPoly α) : Option (GPoly (GPoly α)) :=
  if (GPoly.trim (O.algExt Fc) (faD O Fc Q s g)).length ≤ 1 then none
  else some (R2.monicC (O.algExt Fc) (R2.shiftP (O.algExt Fc) (faC O Fc s) (faD O Fc Q s g)))

end Code

/-- Factors of the squarefree part, made monic. -/
def facSqfree {β : Type*} (A : COps β) (fac : GPoly β → List (GPoly β)) (p : GPoly β) : List (GPoly β) :=
  if GPoly.trim A p = [] then [] else fac (R2.monicC A (GPoly.div A p (GPoly.gcd A p (GPoly.derivX A p))))

/-- Factors over `K[y]/(F)`, from factors over `K` (Trager). -/
def facAlg {α : Type*} (O : COps α) (fac : GPoly α → List (GPoly α)) (Fc : GPoly α) : GPoly (GPoly α) → List (GPoly (GPoly α)) :=
  facSqfree (O.algExt Fc) fun Q ↦
    let n := (GPoly.trim O Fc).length - 1
    let s := faGoodShift O Fc n Q
    (fac (faNormPoly O Fc n Q s)).filterMap (faCand O Fc Q s)

end VerifiedRisch
