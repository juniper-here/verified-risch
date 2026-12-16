import VerifiedRisch.R2InfRes
import VerifiedRisch.R2ResCode

/-!
# A primitive element of the residue algebra at infinity (milestone 2, step 7): the code

The residue algebra `R̄` (`resTable`, structure constants `c_ijl`) is an `n`-dimensional
`K`-algebra. When it is reduced (no place over infinity is ramified) it is `K[Y]/(m)` for a
squarefree `m` of degree `n`, and then the Risch equations of step 7 at infinity are equations on
the (possibly reducible) curve `m(Y) = 0` over `K`. This file finds such a presentation:

* `rMul`: the product in `R̄`; `mulMatK v`: the matrix of multiplication by `v`;
* `charPolyK`: `det(Z − M)`, by elimination at `n + 1` points and interpolation;
* `primElt`: the first `v_s = Σᵢ sⁱ w̄ᵢ` (`s = 0, 1, …, N`) with a squarefree characteristic
  polynomial, which then has degree `n`, so `v_s` generates `R̄`; `none` within the fuel means
  that `R̄` is not reduced (ramification at infinity) or the fuel is too small;
* `toPowers`: the coordinates of an element in the basis `1, v, …, v^(n−1)` (Cramer's rule).

`charPolyK` is proved correct in `R2LinAlgSpec` (`toPoly_charPolyK`), and `primElt` with
`n³` tries succeeds on a reduced algebra in `R2PrimEltSpec` (`primElt_isSome`).
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α) (n : ℕ)

/-- `Σ_k f k` over `k < N`, in `α`. -/
def sumA (f : ℕ → α) (N : ℕ) : α := (List.range N).foldl (fun a k ↦ O.add a (f k)) O.zero

/-- The product of `u` and `v` in `R̄`. -/
def rMul (c : List (List (List α))) (u v : List α) : List α :=
  (List.range n).map fun l ↦ sumA O (fun i ↦ sumA O (fun j ↦
    O.mul (O.mul (u.getD i O.zero) (v.getD j O.zero)) (((c.getD i []).getD j []).getD l O.zero))
    n) n

/-- The unit vector `w̄ᵢ`. -/
def unitK (i : ℕ) : List α := (List.range n).map fun j ↦ if j = i then O.one else O.zero

/-- The matrix of multiplication by `v`: row `i` holds the coordinates of `w̄ᵢ v`. -/
def mulMatK (c : List (List (List α))) (v : List α) : List (List α) :=
  (List.range n).map fun i ↦ rMul O n c (unitK O n i) v

/-- `det(Z − M)`. -/
def charPolyK (M : List (List α)) : GPoly α :=
  interp O ((List.range (n + 1)).map fun z ↦ detK O n ((List.range n).map fun i ↦
    (List.range n).map fun j ↦
      O.add (if i = j then O.natCast z else O.zero) (O.neg ((M.getD i []).getD j O.zero))))

/-- `v_s = Σᵢ sⁱ w̄ᵢ`. -/
def vS (s : ℕ) : List α := (List.range n).map fun i ↦ O.natCast (s ^ i)

/-- Whether `m` is squarefree (`gcd(m, m′)` is a constant). -/
def sqfreeP (m : GPoly α) : Bool :=
  (GPoly.trim O (GPoly.gcd O m (derivX O m))).length ≤ 1

/-- The first `v_s`, `s ≤ N`, with a squarefree characteristic polynomial, and that polynomial. -/
def primElt (c : List (List (List α))) (N : ℕ) : Option (List α × GPoly α) :=
  ((List.range (N + 1)).map fun s ↦ (vS O n s, charPolyK O n (mulMatK O n c (vS O n s)))).find?
    fun p ↦ sqfreeP O p.2

/-- The powers `1, v, …, v^(n−1)` (`one`: the unit of `R̄`, `resOne`). -/
def powsK (c : List (List (List α))) (one v : List α) : List (List α) :=
  (List.range n).map fun k ↦ (List.range k).foldl (fun p _ ↦ rMul O n c p v) one

/-- The coordinates `a` of `u` in the basis `1, v, …, v^(n−1)` (`u = Σ a_k v^k`), by Cramer's
rule: `a_k = det(P with row k replaced by u) / det P`, `P` the rows of the powers. -/
def toPowers (c : List (List (List α))) (one v u : List α) : List α :=
  let P := powsK O n c one v
  let d := O.inv (detK O n P)
  (List.range n).map fun k ↦ O.mul (detK O n (P.set k u)) d

end VerifiedRisch.R2
