import VerifiedRisch.NormFrac
import VerifiedRisch.IndNorm
import VerifiedRisch.ExpSpecBound
import VerifiedRisch.PrimSpecBound
import VerifiedRisch.PolyPrde
import VerifiedRisch.NormalPart
import RischTragerBronstein.Computable.GSplitX

/-!
# The parametric Risch equation over `K(t)`: the code

`prdeKt P exp η a bs` solves `y′ + a y = Σ cᵢ bᵢ` over `K(t)`, `t′ = η t` (`exp`) or `t′ = η`,
from `P`, the procedures of `K`:

1. `a = A₀ / Q` in lowest terms with `Q` monic, `bᵢ = Gᵢ / H` over a common denominator;
2. the denominator `E = H Q^B S` of every solution `y = W / E` (`IndNorm` for `B`; `S = tᴺ` at an
   exponential level, `1` otherwise);
3. the polynomial equation `A W′ + B W = Σ cᵢ Ĝᵢ` with `A = Q H E`, `B = A₀ H E − Q H E′`,
   `Ĝᵢ = Q E² Gᵢ`, and a bound `n` on `deg W` (`ktDeg`);
4. `polyPrde` for `deg W ≤ n`: the solutions are `W = Σ πₚ Wₚ` for constant parameters `π`
   meeting linear conditions, `π₀ … π_{k−1}` being the `cᵢ`.

The answer: `hs = [Wₚ / E]`, and the conditions on `(c, d)`: `cᵢ = dᵢ` and `polyPrde`'s, read
with `π = d`.
-/

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- `t′`: `η t` at an exponential level, `η` at a primitive one. -/
def ktW (exp : Bool) (η : α) : GPoly α := if exp then [O.zero, η] else [η]

/-- The constant part of `t′`. -/
def ktW0 (exp : Bool) (η : α) : α := if exp then O.zero else η

/-- The coefficient of `t` in `t′`. -/
def ktW1 (exp : Bool) (η : α) : α := if exp then η else O.zero

/-- Powers of a polynomial code. -/
def gpow (p : GPoly α) : ℕ → GPoly α
  | 0 => [O.one]
  | k + 1 => GPoly.mul O (gpow p k) p

/-- A common denominator: `(H, [G₁, …])` with `bᵢ = Gᵢ / H`. `H` is the least common multiple
of the denominators (up to a constant): `lcm(d, H') = d · (H' / g)`, `g = gcd(d, H')`. -/
def comDen : List (GFrac α) → GPoly α × List (GPoly α)
  | [] => ([O.one], [])
  | b :: bs =>
    let r := comDen bs
    let g := GPoly.gcd O b.2 r.1
    let u := GPoly.div O r.1 g
    let v := GPoly.div O b.2 g
    (GPoly.mul O b.2 u, GPoly.mul O b.1 u :: r.2.map (GPoly.mul O v))

/-- `λ = B_δ / A_δ`, `δ = deg A`: the exponential level's special degree data. -/
def ktLam (A B : GPoly α) : α :=
  O.mul (B.getD (A.length - 1) O.zero) (O.inv (A.getD (A.length - 1) O.zero))

/-- `β = ((t B)_δ − (t A)_δ λ) / A_δ`: the primitive level's special degree data. -/
def ktBt (A B : GPoly α) : α :=
  O.mul (O.add ((O.zero :: B).getD (A.length - 1) O.zero)
    (O.neg (O.mul ((O.zero :: A).getD (A.length - 1) O.zero) (ktLam O A B))))
    (O.inv (A.getD (A.length - 1) O.zero))

/-- The bound on `deg W` for `A W′ + B W = Σ cᵢ Gᵢ` (`A`, `B` trimmed, `A ≠ 0`). -/
def ktDeg (P : RischOps α) (exp : Bool) (η : α) (A B : GPoly α) (Gs : List (GPoly α)) : ℕ :=
  if A.length < B.length then (Gs.map List.length).foldr max 0 - 1 - (B.length - 1)
  else if exp then max (expSpecBound (P.logDerivRel (P.O.neg (ktLam P.O A B)) [P.O.neg η]))
      ((Gs.map List.length).foldr max 0 - 1 - (A.length - 1))
  else max (primSpecBound P (ktBt P.O A B) η) ((Gs.map List.length).foldr max 0 + 1 - (A.length - 1))

/-- The number of parameters to report: every form and every condition fits. -/
def ktLen (k : ℕ) (st : PSt α) : ℕ := ((st.qs ++ st.rows).map List.length).foldr max k

/-- The data of the reduction: `(A₀, Q, H, Gs, E)`. -/
def ktData (P : RischOps α) (exp : Bool) (η : α) (a : GFrac α) (bs : List (GFrac α)) :
    GPoly α × GPoly α × GPoly α × List (GPoly α) × GPoly α :=
  let O := P.O
  let w := ktW O exp η
  let A0 := (normFrac O a).1
  let Q := (normFrac O a).2
  let H := (comDen O (bs.map (normFrac O))).1
  let Gs := (comDen O (bs.map (normFrac O))).2
  let Bi := indBound P Q A0 (GPoly.derivT O w Q)
  let g0 := O.mul (A0.headD O.zero) (O.inv (Q.headD O.zero))
  let N := max (GPoly.splitX O H).1
    (if O.isZero (Q.headD O.zero) then 0 else expSpecBound (P.logDerivRel (O.neg g0) [η]))
  let S := if exp then GPoly.monomial O N O.one else [O.one]
  (A0, Q, H, Gs, GPoly.mul O (GPoly.mul O H (gpow O Q Bi)) S)

/-- The polynomial equation: `(A, B, [Ĝᵢ])`. -/
def ktPoly (O : COps α) (w A0 Q H E : GPoly α) (Gs : List (GPoly α)) :
    GPoly α × GPoly α × List (GPoly α) :=
  (GPoly.trim O (GPoly.mul O (GPoly.mul O Q H) E),
    GPoly.trim O (GPoly.sub O (GPoly.mul O (GPoly.mul O A0 H) E)
      (GPoly.mul O (GPoly.mul O Q H) (GPoly.derivT O w E))),
    Gs.map fun G ↦ GPoly.mul O (GPoly.mul O Q (gpow O E 2)) G)

/-- **The parametric Risch equation over `K(t)`.** -/
def prdeKt (P : RischOps α) (exp : Bool) (η : α) (a : GFrac α) (bs : List (GFrac α)) :
    List (GFrac α) × List (List (GFrac α)) :=
  let O := P.O
  let d := ktData P exp η a bs
  let E := d.2.2.2.2
  let p := ktPoly O (ktW O exp η) d.1 d.2.1 d.2.2.1 E d.2.2.2.1
  let st := polyPrde P (ktW0 O exp η) (ktW1 O exp η) p.1 p.2.1 p.2.2
    (ktDeg P exp η p.1 p.2.1 p.2.2)
  let k := bs.length
  ((List.range (ktLen k st)).map fun q ↦ (st.qs.map fun ρ ↦ ρ.getD q O.zero, E),
    (List.range k).map (fun i ↦
      (fAdd O (fUnit O i) (fSmul O (O.neg O.one) (fUnit O (k + i)))).map (liftC O)) ++
    st.rows.map fun ρ ↦ (List.replicate k O.zero ++ ρ).map (liftC O))

end VerifiedRisch
