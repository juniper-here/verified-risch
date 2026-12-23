import VerifiedRisch.R2Deriv

/-!
# Hermite reduction on a curve (milestone 2, step 5): the code

Bronstein (1990), pp. 132–134, after Trager (1984, ch. 4). The integrand is
`f = Σ Aᵢ wᵢ / D` (`w` an integral basis, `D ∈ K[t]`), and `E wᵢ′ = Σⱼ Mᵢⱼ wⱼ` (`derivMat`).
With `D = U V^(m+1)`, `V` the product of the irreducible factors of highest multiplicity
`m + 1 ≥ 2` (the last term of the gcd chain `D, gcd(D, D′), …`, `gcdChain`) and `E ∣ U V` (else
`D` and the `Aᵢ` are multiplied by `E / (E, U V)`), the `Bⱼ` of
`f = (Σ Bⱼ wⱼ / V^m)′ + Σ Cⱼ wⱼ / (U V^m)` solve, modulo `V`,

  `Aⱼ ≡ −m U V′ Bⱼ + (U V / E) Σᵢ Mᵢⱼ Bᵢ`,

whose matrix is invertible modulo `V` (Bronstein's Proposition 2.2), so `B` comes from the
adjugate and an inverse of the determinant modulo `V` (no factoring); then
`Cⱼ = (Aⱼ − U V Bⱼ′ − (U V / E) Σᵢ Mᵢⱼ Bᵢ + m U V′ Bⱼ) / V`. Each step lowers the highest
multiplicity, so `deg D` steps suffice.

`hermite` returns the parts `(V^m, B)` of the rational part and the remainder `(A, D)` with `D`
squarefree. `hermCheck` checks `f = Σ (B w / V^m)′ + A w / D` by differentiation. Proofs:
`R2HermSpec` (`hermite_spec`).
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α) (n : ℕ) (fs : Row α)

/-- The adjugate, by cofactors: `adj i j = (−1)^(i+j) det(M without row j and column i)`. -/
def adjL (rows : List (Row α)) : List (Row α) :=
  (List.range n).map fun i ↦ mkRow n fun j ↦
    let m := detL O (n - 1) ((rows.eraseIdx j).map (·.eraseIdx i))
    if (i + j) % 2 = 0 then m else GPoly.neg O m

/-- Divide a denominator and its numerators by their gcd. -/
def normQ (q : GPoly α × Row α) : GPoly α × Row α :=
  let g := q.2.foldl (fun g p ↦ GPoly.gcd O g p) q.1
  (GPoly.div O q.1 g, q.2.map fun p ↦ GPoly.trim O (GPoly.div O p g))

/-- Coordinates in the basis of `o` (`w = R θ⃗ / den`) of `c θ⃗ / h`: `(den c adj R) / (det R h)`. -/
def toW (o : Ord α) (e : El α) : GPoly α × Row α :=
  normQ O (GPoly.mul O (detL O n o.2) e.1, rSmul O o.1 (lcomb O e.2 (adjL O n o.2)))

/-- `c w⃗ / h` in the powers of `θ`. -/
def ofW (o : Ord α) (q : GPoly α × Row α) : El α := (GPoly.mul O q.1 o.1, lcomb O q.2 o.2)

/-- The least common multiple. -/
def lcmP (a b : GPoly α) : GPoly α := GPoly.div O (GPoly.mul O a b) (GPoly.gcd O a b)

/-- **The derivation matrix** `E wᵢ′ = Σⱼ Mᵢⱼ wⱼ`. -/
def derivMat (w : GPoly α) (o : Ord α) : GPoly α × List (Row α) :=
  let thp := thetaD O n fs w
  let ds := (List.range n).map fun i ↦ toW O n o (elDeriv O n fs w thp (o.1, o.2.getD i []))
  let E := ds.foldl (fun e d ↦ lcmP O e d.1) [O.one]
  (E, ds.map fun d ↦ (rSmul O (GPoly.div O E d.1) d.2).map (GPoly.trim O))

/-- **The gcd chain** `D, gcd(D, D′), gcd(G₁, G₁′), …`, as long as its terms are not constant
(`D′ = dD/dt`). In characteristic `0`, `pᵏ ∣ Gᵢ ⇔ pᵏ⁺ⁱ ∣ D` for `p` irreducible and `k ≥ 1`, so the
last term is the product of the irreducible factors of highest multiplicity, which is the length
of the chain (`R2HermChain`). -/
def gcdChain : ℕ → GPoly α → List (GPoly α)
  | 0, _ => []
  | k + 1, G =>
    if (GPoly.trim O G).length ≤ 1 then [] else G :: gcdChain k (GPoly.gcd O G (GPoly.derivX O G))

/-- `p` divided by its leading coefficient. -/
def monicC (p : GPoly α) : GPoly α :=
  GPoly.smul O (O.inv (GPoly.lead O (GPoly.trim O p))) (GPoly.trim O p)

/-- `p^k`. -/
def powP (p : GPoly α) : ℕ → GPoly α
  | 0 => [O.one]
  | k + 1 => GPoly.mul O (powP p k) p

/-- `p mod V`. -/
def modP (V p : GPoly α) : GPoly α := GPoly.trim O (GPoly.divMod O p V).2

/-- **One Hermite step** on `Σ Aᵢ wᵢ / D` (derivative `t′ = w`, matrix `(E, M)`): `none` when `D`
is squarefree, else the part `(V^m, B)` and the new `(A, D)`. -/
def hermStep (w : GPoly α) (EM : GPoly α × List (Row α)) (A : Row α) (D : GPoly α) :
    Option ((GPoly α × Row α) × (Row α × GPoly α)) :=
  let ch := gcdChain O D.length D
  let m := ch.length - 1
  if m = 0 then none else
  let V := monicC O (ch.getD m [O.one])
  let U0 := GPoly.div O D (powP O V (m + 1))
  let (E, M) := EM
  let Mf := GPoly.div O E (GPoly.gcd O E (GPoly.mul O U0 V))
  let U := GPoly.mul O Mf U0
  let A := A.map (GPoly.mul O Mf)
  let UVE := GPoly.div O (GPoly.mul O U V) E
  let V' := GPoly.derivT O w V
  let mUV' := GPoly.mul O (GPoly.mul O [O.natCast m] U) V'
  let N := (List.range n).map fun j ↦ mkRow n fun k ↦
    modP O V (GPoly.add O (if j = k then GPoly.neg O mUV' else [])
      (GPoly.mul O UVE (ent j (M.getD k []))))
  let dN := modP O V (detL O n N)
  let aN := adjL O n N
  let B := mkRow n fun k ↦
    let b := modP O V (sumN O (fun j ↦ GPoly.mul O (ent j (aN.getD k [])) (ent j A)) n)
    (solveBezout O dN V b).1
  let C := mkRow n fun j ↦
    let s := sumN O (fun i ↦ GPoly.mul O (ent i B) (ent j (M.getD i []))) n
    GPoly.div O (GPoly.add O (GPoly.sub O (GPoly.sub O (ent j A)
      (GPoly.mul O (GPoly.mul O U V) (GPoly.derivT O w (ent j B)))) (GPoly.mul O UVE s))
      (GPoly.mul O mUV' (ent j B))) V
  some ((powP O V m, B), (C, GPoly.mul O U (powP O V m)))

/-- **Hermite reduction**: the rational part as a list of `(V^m, B)` (`Σ B w / V^m`), and the
remainder `(A, D)`, `D` squarefree. -/
def hermite (w : GPoly α) (o : Ord α) (A : Row α) (D : GPoly α) :
    List (GPoly α × Row α) × (Row α × GPoly α) :=
  let EM := derivMat O n fs w o
  let rec go : ℕ → Row α → GPoly α → List (GPoly α × Row α) → List (GPoly α × Row α) × (Row α × GPoly α)
    | 0, A, D, acc => (acc, (A, D))
    | k + 1, A, D, acc =>
      match hermStep O n w EM A D with
      | none => (acc, (A, D))
      | some (g, (C, D')) => go k C D' (acc ++ [g])
  go D.length A D []

/-- **The check**: `Σ A w / D = Σ (B w / V^m)′ + Σ A' w / D'`. -/
def hermCheck (w : GPoly α) (o : Ord α) (A : Row α) (D : GPoly α) : Bool :=
  let (gs, (A', D')) := hermite O n fs w o A D
  let thp := thetaD O n fs w
  let rhs := gs.foldl (fun acc g ↦ elAdd O acc (elDeriv O n fs w thp (ofW O o g)))
    (ofW O o (D', A'))
  elIsZero O (elAdd O (ofW O o (D, A)) (elNeg O rhs))

end VerifiedRisch.R2
