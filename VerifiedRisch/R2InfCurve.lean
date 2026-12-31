import VerifiedRisch.R2InfRde
import VerifiedRisch.R2NormCodeB

/-!
# Oracles for the residue algebra at infinity (milestone 2, step 7): the code

`infPrde` needs, at each weighted degree, the solutions of `δ(V) + f V = Σ cₚ hₚ` in the residue
algebra `R̄` at infinity (`f ∈ K`, `hₚ ∈ R̄` in the coordinates of `w̄`). `splitPrde` handles a
split `R̄`; this file handles the others.

* `constPrde`: when `K`'s derivation is zero (the constants), `δ` is `K`-linear on `R̄`, with
  matrix `R` (`δ(w̄ᵢ) = Σⱼ Rᵢⱼ w̄ⱼ`, `resDeriv`), so the equation is linear: one new parameter per
  coordinate of `V`, one condition per coordinate.
* `curvePrde`: when `K = k(x)` (`x′ = η` or `η x` over `k`) and `R̄` is reduced, `R̄` is a curve
  over `K`: a primitive element `v` (`primElt`) with squarefree characteristic polynomial `m`
  gives `R̄ = K[Z]/(m)`, and `δ` is the unique extension of `K`'s derivation (unique as `m` is
  squarefree). Scaling `θ = L Z` (`L` the common denominator of `m`'s coefficients) makes the
  equation monic with coefficients in `k[x]`, and `rdeAuto` one level down solves the equation
  there, with `f ∈ k(x)` (poles allowed) and the oracle `mkR` for that curve's own residue
  algebras (`constPrde` when `k` is the constants). Each parameter of the inner solution (the
  `cₚ` among them) becomes a new parameter, with the conditions `cₚ = dₚ` and the inner ones.
  When `R̄` is not reduced (ramification at infinity), no primitive element is found and
  nothing is returned: `R2InfRam` handles that case.

`constPrde` meets the oracle spec (`R2InfOracleSpec.constPrde_spec`); `curvePrde` has no proofs
yet.
-/

namespace VerifiedRisch.R2

open Ech

variable {α : Type*} (O : COps α) (n : ℕ)

/-- **The oracle over the constants**: `V = Σ dᵢ w̄ᵢ`, with the conditions
`Σᵢ dᵢ (Rᵢⱼ + f [i = j]) − Σₚ cₚ hₚⱼ = 0`. -/
def constPrde (R : List (List α)) (f : α) (hs : List (List α)) :
    List (List α) × List (List α) :=
  ((List.range n).map (unitK O n),
    (List.range n).map fun j ↦ hs.map (fun h ↦ O.neg (h.getD j O.zero)) ++
      (List.range n).map fun i ↦
        O.add ((R.getD i []).getD j O.zero) (if i = j then f else O.zero))

/-- The oracle over the constants for the curve `fs` (basis `o`, normal at infinity with `e`),
`x′ = η` or `η x`. -/
def constR (exp : Bool) (η : α) (fs : Row α) (o : Ord α) (e : List ℤ) :
    α → List (List α) → List (List α) × List (List α) :=
  constPrde O n (resDeriv O n fs (ktW O exp η) o e)

variable {β : Type*} (Pi : RischOps β) (O : COps (GFrac β))

/-- A fraction with a zero denominator (which denotes `0`) becomes `0 / 1`. -/
def fixDen (x : GFrac β) : GFrac β := if GPoly.isZero Pi.O x.2 then ([], [Pi.O.one]) else x

/-- `Σ uₖ Zᵏ` as an element of the curve `θ = L Z`: `(D, [cₖ])` for `(1/D) Σ cₖ θᵏ`. -/
def toInner (L : GPoly β) (u : List (GFrac β)) : El β :=
  let ds := (List.range n).map fun k ↦
    GPoly.mul Pi.O (fixDen Pi (u.getD k O.zero)).2 (gpow Pi.O L k)
  let D := ds.foldl (lcmP Pi.O) [Pi.O.one]
  (D, (List.range n).map fun k ↦
    GPoly.mul Pi.O (fixDen Pi (u.getD k O.zero)).1 (GPoly.div Pi.O D (ds.getD k [Pi.O.one])))

/-- The coordinates `uₖ` (`Σ uₖ Zᵏ`) of `(1/d) Σ cₖ θᵏ`, `θ = L Z`. -/
def ofInner (L : GPoly β) (z : El β) : List (GFrac β) :=
  (List.range n).map fun k ↦
    O.mul (GPoly.mul Pi.O (ent k z.2) (gpow Pi.O L k), [Pi.O.one]) (O.inv (z.1, [Pi.O.one]))

/-- The residue at infinity of `θⁱ / t^d`, `d` the weighted degree of `θⁱ`: a candidate for the
primitive element with small coefficients (for `θ³ + x θ t² + t³`, `θ/t`, with
`m = Z³ + x Z + 1`). -/
def resTheta {α : Type*} (O : COps α) (o : Ord α) (e : List ℤ) (i : ℕ) : List α :=
  let q := toW O n o ([O.one], eRow O n i)
  resOf O n e (GPoly.mul O q.1 (GPoly.monomial O (wdegEl O n e q).toNat O.one), q.2)

/-- A primitive element: the first of `cands`, then of the `v_s` (`s ≤ M`), whose characteristic
polynomial is squarefree, with that polynomial. -/
def primEltC {α : Type*} (O : COps α) (c : List (List (List α))) (cands : List (List α))
    (M : ℕ) : Option (List α × GPoly α) :=
  match (cands.map fun u ↦ (u, charPolyK O n (mulMatK O n c u))).find? (sqfreeP O ·.2) with
  | some p => some p
  | none => primElt O n c M

/-- The inner curve of a reduced residue algebra (table `c`; `cands`, then `M` tries for the
primitive element):
the primitive element `v`, the scaling `L`, the curve `θⁿ + Σ fsᵢ θⁱ` over `k[x]` and its basis
normal at infinity. -/
structure Inner (β : Type*) where
  v : List (GFrac β)
  L : GPoly β
  fs : Row β
  o : Ord β
  e : List ℤ

/-- A common denominator `L` of the coefficients of `m`. -/
def scaleDen (m : GPoly (GFrac β)) : GPoly β :=
  (List.range n).foldl (fun l i ↦ lcmP Pi.O l (fixDen Pi (m.getD i O.zero)).2) [Pi.O.one]

/-- The coefficients `Lⁿ⁻ⁱ mᵢ` of the equation of `θ = L Z`, for a root `Z` of the monic `m` of degree `n`. -/
def scaleRow (L : GPoly β) (m : GPoly (GFrac β)) : Row β :=
  (List.range n).map fun i ↦ GPoly.trim Pi.O (GPoly.mul Pi.O (GPoly.mul Pi.O
    (fixDen Pi (m.getD i O.zero)).1 (GPoly.div Pi.O L (fixDen Pi (m.getD i O.zero)).2))
    (gpow Pi.O L (n - i - 1)))

/-- The inner curve, computed once per residue algebra. -/
def inner (c : List (List (List (GFrac β)))) (cands : List (List (GFrac β))) (M : ℕ) :
    Option (Inner β) := do
  let (v, m) ← primEltC n O c cands M
  let L := scaleDen n Pi O m
  let fs := scaleRow n Pi O L m
  let (o, e) ← normBasis Pi.O n fs
  pure ⟨v, L, fs, o, e⟩

/-- **The oracle for a reduced residue algebra over `k(x)`** (table `c`, unit `one`, inner
curve `I`). -/
def curvePrde (exp : Bool) (η : β)
    (mkR : ℕ → Row β → Ord β → List ℤ → β → List (List β) → List (List β) × List (List β))
    (c : List (List (List (GFrac β)))) (one : List (GFrac β)) (I : Option (Inner β))
    (f : GFrac β) (hs : List (List (GFrac β))) : List (List (GFrac β)) × List (List (GFrac β)) :=
  match I with
  | none => ([], [])
  | some I =>
    let gs := hs.map fun h ↦ toInner n Pi O I.L (toPowers O n c one I.v h)
    let r := rdeAuto n I.fs Pi (mkR n I.fs I.o I.e) exp η I.o I.e (f.1, f.2) gs
    let k := hs.length
    let pw := powsK O n c one I.v
    let sols := (List.range r.2.np).map fun p ↦
      let z := ofW Pi.O I.o (r.1, r.2.ys.map fun y ↦ y.map fun φ ↦ φ.getD p Pi.O.zero)
      let u := ofInner n Pi O I.L z
      (List.range n).map fun i ↦
        sumA O (fun l ↦ O.mul (u.getD l O.zero) ((pw.getD l []).getD i O.zero)) n
    let lift : List β → List (GFrac β) := List.map (liftC Pi.O)
    (sols, (List.range k).map (fun p ↦
        fAdd O (fUnit O p) (fSmul O (O.neg O.one) (fUnit O (k + p)))) ++
      (r.2.rows.filter fun ρ ↦ !ρ.all Pi.O.isZero).map fun ρ ↦
        lift (ρ.take k) ++ List.replicate k O.zero ++ lift (ρ.drop k))

end VerifiedRisch.R2
