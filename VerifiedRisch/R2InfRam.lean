import VerifiedRisch.R2InfCurve

/-!
# Ramification at infinity (milestone 2, step 7): the code

When a place over infinity is ramified, the residue algebra `R̄ = O_∞ / t⁻¹ O_∞` has nilpotents:
there is no primitive element, and the equation `δ(V) + f V = Σ cₚ hₚ` in `R̄` is not one on a
curve. Following Bronstein's Puiseux expansions in `t^(−1/r)`, we pass to `s = t^(1/E)` (`E` a
multiple of every ramification index, e.g. `lcm(1, …, n)`):

* the curve `fs(θ, s^E)` over `K(s)` (`spread`) is unramified over `s = ∞`, so its residue
  algebra `R̄ₛ` is reduced and has an oracle (`curvePrde`, `splitPrde`, `constPrde`);
* `R̄` embeds in `Rₛ = O_∞,ₛ / s^(−E)`, the `E` levels `ε^k R̄ₛ` (`ε = 1/s`, `k < E`), by the
  expansions of the `w̃ᵢ = t^(eᵢ) wᵢ` in the basis `w̃ˢ` of the `s`-curve normal at infinity
  (`iotaM`);
* the derivation keeps the levels' filtration: `D(ε^k b) = ε^k (δₛ(b) − k (s′/s) b) + (higher
  levels)`, `s′/s = η/E` (exponential `t`) or `≡ 0` (primitive `t`). So the equation is
  triangular: level `k` is `δₛ(b_k) + (f − k s′/s) b_k = (level k of Σ cₚ hₚ) − (what the
  levels `< k` give)`, solved by `R̄ₛ`'s oracle, with `f − k η/E ∈ K` (no twist by units of
  `R̄`, which is the point of `s`);
* the solutions in `Rₛ` that come from `R̄` are those whose coordinates off the pivots of the
  embedding agree with the values the pivots give (`pivots`, Cramer's rule): conditions with
  coefficients in `K`, which `PRDESpec` allows.

The derivation on the `s`-curve: `D(c) = c^∂ + s′ ∂ₛc` for `c ∈ K[s]`, with `s′ = (η/E) s` or
`(η/E) s^(1−E)`; `elDerivM` computes `m D(a)` for `m = 1` or `s^(E−1)`, which is polynomial.
`R2RamSpec.ramPrde_spec`: in coordinates (the embedding and the level derivation as hypotheses,
`RamFacts`), `ramPrde` meets the oracle specification. No other proofs yet.
-/

namespace VerifiedRisch.R2

open Ech

variable {α : Type*} (O : COps α) (n : ℕ)

/-- `p(s^E)`. -/
def spread (E : ℕ) (p : GPoly α) : GPoly α :=
  if p.isEmpty then [] else
    (List.range ((p.length - 1) * E + 1)).map fun k ↦
      if k % E = 0 then p.getD (k / E) O.zero else O.zero

/-- An element with `t = s^E`. -/
def spreadEl (E : ℕ) (a : El α) : El α := (spread O E a.1, a.2.map (spread O E))

/-- `m c^∂ + w ∂ₛ c`: `m D(c)` for `D(s) = w / m`. -/
def dPs (m w c : GPoly α) : GPoly α :=
  GPoly.add O (GPoly.mul O m (GPoly.mapD O c)) (GPoly.mul O w (GPoly.derivX O c))

variable (fs : Row α)

/-- `m a′` on the curve `fs`, given `m θ′` (`thp`) and `dP = m D` on coefficients. -/
def elDerivM (dP : GPoly α → GPoly α) (thp a : El α) : El α :=
  let cD := a.2.map dP
  let cY := mkRow n fun j ↦ GPoly.smul O (O.natCast (j + 1)) (ent (j + 1) a.2)
  let num := elAdd O ([O.one], cD) (elMul O n fs ([O.one], cY) thp)
  elAdd O (GPoly.mul O num.1 a.1, num.2) (GPoly.mul O a.1 a.1, rNeg O (rSmul O (dP a.1) a.2))

/-- `w̃ᵢ = t^(eᵢ) wᵢ` as an element (integral at infinity). -/
def wTilde (o : Ord α) (e : List ℤ) (i : ℕ) : El α :=
  let r := o.2.getD i []
  let ei := e.getD i 0
  if 0 ≤ ei then (o.1, rSmul O (GPoly.monomial O ei.toNat O.one) r)
  else (GPoly.mul O o.1 (GPoly.monomial O (-ei).toNat O.one), r)

/-- The coefficients of `s⁰, s⁻¹, …, s^(−(E−1))` in `c(s) sᵃ / q(s)` at infinity. -/
def expandInf (q c : GPoly α) (a : ℤ) (E : ℕ) : List α :=
  let S := c.length + a.natAbs + E + q.length
  let u := invSer O q S
  let dq := (GPoly.trim O q).length - 1
  (List.range E).map fun k ↦
    (coefInf O u dq (c.map fun x ↦ [x]) a (-(k : ℤ))).getD 0 O.zero

/-- The coordinates in the levels `ε^k w̃ˢ_l` (index `k n + l`) of an element integral at
`s = ∞`, the `s`-curve's basis `oS`, normal with `eS`. -/
def levels (oS : Ord α) (eS : List ℤ) (E : ℕ) (a : El α) : List α :=
  let q := toW O n oS a
  let ex := (List.range n).map fun l ↦ expandInf O q.1 (ent l q.2) (-eS.getD l 0) E
  (List.range (n * E)).map fun idx ↦ (ex.getD (idx % n) []).getD (idx / n) O.zero

/-- The embedding `R̄ → Rₛ`: row `i` holds the levels of `w̃ᵢ`. -/
def iotaM (o : Ord α) (e : List ℤ) (oS : Ord α) (eS : List ℤ) (E : ℕ) : List (List α) :=
  (List.range n).map fun i ↦ levels O n oS eS E (spreadEl O E (wTilde O o e i))

/-- `C[j][l][m]`: the coefficient of `ε^m w̃ˢ_l` in `D(w̃ˢ_j)`, from `m D` (`dP`, `thp`). -/
def derivLevels (oS : Ord α) (eS : List ℤ) (E : ℕ) (m : GPoly α) (dP : GPoly α → GPoly α)
    (thp : El α) : List (List (List α)) :=
  (List.range n).map fun j ↦
    let d := elDerivM O n fs dP thp (wTilde O oS eS j)
    let lv := levels O n oS eS E (GPoly.mul O d.1 m, d.2)
    (List.range n).map fun l ↦ (List.range E).map fun k ↦ lv.getD (k * n + l) O.zero

/-- One row of the elimination: reduce `r` by the earlier pivot rows, and if some column
`< N` is left, add it (normalized) with that column as pivot. -/
def pivStep (N : ℕ) (acc : List (ℕ × List α)) (r : List α) : List (ℕ × List α) :=
  let r' := acc.foldl (fun r p ↦ fAdd O r (fSmul O (O.neg (r.getD p.1 O.zero)) p.2)) r
  match (List.range N).find? (fun a ↦ !O.isZero (r'.getD a O.zero)) with
  | none => acc
  | some a => acc ++ [(a, fSmul O (O.inv (r'.getD a O.zero)) r')]

/-- The pivot columns of `rows` (`N` columns), by Gaussian elimination. -/
def pivots (rows : List (List α)) (N : ℕ) : List ℕ :=
  (rows.foldl (pivStep O N) []).map (·.1)

/-- `a` with `Σ aₖ Pₖ = u` (`P` invertible, Cramer's rule). -/
def cramer (P : List (List α)) (u : List α) : List α :=
  let d := O.inv (detK O n P)
  (List.range n).map fun k ↦ O.mul (detK O n (P.set k u)) d

/-- `Hs`: the right-hand sides `Σ hₚ ι` as vectors of the `n E` coordinates. -/
def ramHs (E : ℕ) (iota hs : List (List α)) : List (List α) :=
  hs.map fun h ↦ (List.range (n * E)).map fun a ↦
    sumA O (fun i ↦ O.mul (h.getD i O.zero) ((iota.getD i []).getD a O.zero)) n

/-- The right-hand sides of level `k` for each solution found so far (`Xs`): the level `k` of
`Σ hₚ ι` (for the first `k0` slots), minus what the levels `< k` of `Xs` give. -/
def ramRhs (C : List (List (List α))) (Hs : List (List α)) (k0 E : ℕ) (Xs : List (List α))
    (k : ℕ) : List (List α) :=
  (List.range Xs.length).map fun π ↦ (List.range n).map fun l ↦
    O.add (if π < k0 then (Hs.getD π []).getD (k * n + l) O.zero else O.zero)
      (O.neg (sumA O (fun lv ↦ if lv < k then sumA O (fun j ↦
        O.mul ((Xs.getD π []).getD (lv * n + j) O.zero)
          (((C.getD j []).getD l []).getD (k - lv) O.zero)) n else O.zero) E))

/-- A solution of level `k` as a vector of `N` coordinates. -/
def ramNew (N k : ℕ) (b : List α) : List α :=
  (List.range N).map fun a ↦ if a / n = k then b.getD (a % n) O.zero else O.zero

/-- **Level `k`** of the triangular solve: the state is the solutions found so far (vectors of
`N = n E` coordinates, the first `k0` are the unused slots of the parameters `πₚ`) and the
conditions; `prdeS` solves level `k` with `f − k w1E`. -/
def ramStep (prdeS : α → List (List α) → List (List α) × List (List α)) (N : ℕ) (w1E : α)
    (C : List (List (List α))) (f : α) (Hs : List (List α)) (k0 E : ℕ)
    (st : List (List α) × List (List α)) (k : ℕ) : List (List α) × List (List α) :=
  let r := prdeS (O.add f (O.neg (O.mul (O.natCast k) w1E))) (ramRhs O n C Hs k0 E st.1 k)
  (st.1 ++ r.1.map (ramNew O n N k), st.2 ++ r.2.map (·.take (st.1.length + r.1.length)))

/-- The result: the solutions in `R̄`-coordinates by Cramer's rule on the pivot columns, and the
conditions that the coordinates off the pivots follow. -/
def ramFinal (N : ℕ) (iota : List (List α)) (k0 : ℕ) (st : List (List α) × List (List α)) :
    List (List α) × List (List α) :=
  let P := pivots O iota N
  let iP := iota.map fun row ↦ P.map fun a ↦ row.getD a O.zero
  let vOf : List α → List α := fun X ↦ cramer O n iP (P.map fun a ↦ X.getD a O.zero)
  (st.1.drop k0 |>.map vOf,
    st.2 ++ ((List.range N).filter (· ∉ P)).map fun a ↦ st.1.map fun X ↦
      O.add (X.getD a O.zero) (O.neg (sumA O (fun i ↦
        O.mul ((vOf X).getD i O.zero) ((iota.getD i []).getD a O.zero)) n)))

/-- **The oracle for a residue algebra with nilpotents**: `prdeS` the oracle of `R̄ₛ`, `w1E`
the shift `s′/s` per level (`η/E` or `0`), `iota` the embedding, `C` the derivation's levels. -/
def ramPrde (prdeS : α → List (List α) → List (List α) × List (List α)) (E : ℕ) (w1E : α)
    (iota : List (List α)) (C : List (List (List α))) (f : α) (hs : List (List α)) :
    List (List α) × List (List α) :=
  ramFinal O n (n * E) iota hs.length
    ((List.range E).foldl (ramStep O n prdeS (n * E) w1E C f (ramHs O n E iota hs) hs.length E)
      (List.replicate hs.length (List.replicate (n * E) O.zero), []))

/-- The data of the `s`-curve: its basis normal at infinity, `R̄`'s embedding, the derivation's
levels and the shift, for `t′ = η t` (`exp`) or `η`. -/
structure RamData (α : Type*) where
  fsS : Row α
  oS : Ord α
  eS : List ℤ
  iota : List (List α)
  C : List (List (List α))
  w1E : α

/-- **The `s`-curve**, `t = s^E`. -/
def ramData (exp : Bool) (η : α) (o : Ord α) (e : List ℤ) (E : ℕ) : Option (RamData α) := do
  let fsS := fs.map (spread O E)
  let (oS, eS) ← normBasis O n fsS
  let ηE := O.mul η (O.inv (O.natCast E))
  let m := if exp then [O.one] else GPoly.monomial O (E - 1) O.one
  let w := if exp then [O.zero, ηE] else [ηE]
  let th := spreadEl O E (thetaD O n fs (ktW O exp η))
  let thp := (th.1, rSmul O m th.2)
  pure ⟨fsS, oS, eS, iotaM O n o e oS eS E,
    derivLevels O n fsS oS eS E m (dPs O m w) thp, if exp then ηE else O.zero⟩

/-- The candidates for `E`: the divisors `> 1` of `lcm(1, …, n)`, ascending (every
ramification index at infinity is at most `n`, so `lcm(1, …, n)` always works). -/
def eCands (n : ℕ) : List ℕ :=
  let L := (List.range n).foldl (fun a i ↦ Nat.lcm a (i + 1)) 1
  (List.range (L + 1)).filter fun E ↦ 1 < E && L % E == 0

variable {β : Type*} (Pi : RischOps β) (O : COps (GFrac β))

/-- **The oracle at infinity for `K = k(x)`** (`x′ = ηx` or `ηx x`): `curvePrde` when `R̄` has a
primitive element (some `v_s`, `s ≤ n³`: over an algebraic closure the eigenvalues of `v_s`
are polynomials in `s` of degree `< n`, so at most `n(n−1)²/2` values of `s` are bad),
otherwise `ramPrde` on `s = t^(1/E)` with `curvePrde` for `R̄ₛ`, for the first `E` in
`eCands n` whose `R̄ₛ` has one; `mkR` the oracle one level down. -/
def xOracle (exp : Bool) (η : GFrac β) (expx : Bool) (ηx : β)
    (mkR : ℕ → Row β → Ord β → List ℤ → β → List (List β) → List (List β) × List (List β))
    (fs : Row (GFrac β)) (o : Ord (GFrac β)) (e : List ℤ) :
    GFrac β → List (List (GFrac β)) → List (List (GFrac β)) × List (List (GFrac β)) :=
  let cand (fs : Row (GFrac β)) (o : Ord (GFrac β)) (e : List ℤ) :=
    (List.range (n - 1)).map fun i ↦ resTheta n O o e (i + 1)
  let c := resTableG O n fs o e
  match primEltC n O c (cand fs o e) (n ^ 3) with
  | some _ =>
    curvePrde n Pi O expx ηx mkR c (resOne O n o e) (inner n Pi O c (cand fs o e) (n ^ 3))
  | none =>
    let try1 (E : ℕ) := (ramData O n fs exp η o e E).bind fun r ↦
      let cS := resTableG O n r.fsS r.oS r.eS
      (primEltC n O cS (cand r.fsS r.oS r.eS) (n ^ 3)).map fun _ ↦ (E, r, cS)
    match (eCands n).findSome? try1 with
    | none => fun _ _ ↦ ([], [])
    | some (E, r, cS) =>
      ramPrde O n (curvePrde n Pi O expx ηx mkR cS (resOne O n r.oS r.eS)
        (inner n Pi O cS (cand r.fsS r.oS r.eS) (n ^ 3))) E r.w1E r.iota r.C

end VerifiedRisch.R2
