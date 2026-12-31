import VerifiedRisch.KtEchMod
import RischTragerBronstein.Computable.GBezout

/-!
# Round 2 over K[t]: the code (milestone 2, step 4b/4c)

An order of `K(t)[y]/(F)` (`F` monic of degree `n` over `K[t]`, `θ` its root) is a pair `(d, N)`:
its basis is `w_k = (1/d) Σ_j N_kj θ^j`, with `N` in echelon form. Everything is computed over
`K[t]` only, with no splitting of the prime `p`:

* `pmul`: products in `K[t][θ]`, reduced by `F`;
* `solve`: coordinates in a triangular basis (forward substitution with exact division);
* `table`: the multiplication table of the basis `w`, `traceM` the trace form `Tr(w_i w_j)`;
* `kerMod`: the `c` with `Σ c_i M_i ≡ 0` modulo given moduli, read off an echelon form of
  `[M | 1]` and the moduli (`echMod`);
* `step`: the radical `I` of `pO` (trace form mod `p`), then `U = {z ∈ O : z I ⊆ pI}`; the new
  order is `(1/p) U`, or `none` when `U = pO` (then `O` is maximal at `p`);
* `intBasis`: start from `K[t][θ]`, take `p` the squarefree part of the discriminant, iterate;
* `intBasisT`: the same for `θ / h`, `h` the high powers in the coefficients of `F`.

The proofs are in the files that follow.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α)

/-- The row of length `len` with entries `f j`. -/
def mkRow (len : ℕ) (f : ℕ → GPoly α) : Row α := (List.range len).map f

/-- `f 0 + ⋯ + f (n - 1)`. -/
def sumN (f : ℕ → GPoly α) : ℕ → GPoly α
  | 0 => []
  | n + 1 => GPoly.add O (sumN f n) (f n)

/-- `Σ_k c_k • rows_k`. -/
def lcomb : Row α → List (Row α) → Row α
  | a :: c, r :: rs => rAdd O (rSmul O a r) (lcomb c rs)
  | _, _ => []

/-- The entry `(i, j)` of a matrix given by its rows. -/
def mat (L : List (Row α)) (i j : ℕ) : GPoly α := ent j (L.getD i [])

/-! ### Products in `K[t][θ]` -/

/-- `θ · v` for `v` of length `n`, using `θ^n = -(f_0 + ⋯ + f_{n-1} θ^{n-1})`. -/
def mulY (n : ℕ) (fs : Row α) (v : Row α) : Row α :=
  rAdd O ([] :: v.take (n - 1)) (rNeg O (rSmul O (ent (n - 1) v) fs))

/-- The product of `a` and `s` in `K[t][θ]` (`s` reduced). -/
def pmul (n : ℕ) (fs : Row α) : Row α → Row α → Row α
  | [], _ => []
  | a :: r, s => rAdd O (rSmul O a s) (mulY O n fs (pmul n fs r s))

/-! ### Triangular solve -/

/-- `c` with `Σ_k c_k rows_k = v`, for rows in echelon form starting at column 0. -/
def solve : List (Row α) → Row α → Row α
  | [], _ => []
  | r :: rs, v =>
    let c := (divMod O (ent 0 v) (ent 0 r)).1
    c :: solve (rs.map List.tail) (rAdd O v (rNeg O (rSmul O c r))).tail
termination_by L => L.length
decreasing_by simp

/-! ### Kernels modulo given moduli -/

/-- A common multiple of `q 0, …, q (m - 1)`. -/
def lcmN (q : ℕ → GPoly α) : ℕ → GPoly α
  | 0 => [O.one]
  | m + 1 =>
    let Q := lcmN q m
    let a := q m
    if GPoly.isZero O (divMod O Q a).2 then Q else GPoly.mul O Q (divMod O a (egcd O Q a).1).1

/-- The rows `[M_i | e_i]` for `i < n`. -/
def kerIn (m n : ℕ) (Ms : List (Row α)) : List (Row α) :=
  (List.range n).map fun i ↦ mkRow (m + n) fun j ↦ if j < m then mat Ms i j else if j = m + i then [O.one] else []

/-- Generators of `{c : Σ_i c_i M_i ≡ 0 mod q_j in each column j < m}`. The last `n` columns are reduced modulo a common multiple of the `q_j`. -/
def kerMod (m n : ℕ) (Ms : List (Row α)) (q : ℕ → GPoly α) : List (Row α) :=
  let Q := lcmN O q m
  ((echMod O ((List.range (m + n)).map fun j ↦ if j < m then q j else Q) (kerIn O m n Ms)).filter fun r ↦ (r.take m).all (GPoly.isZero O)).map
    (List.drop m)

/-! ### One Round 2 step -/

/-- An order: denominator and numerator rows. -/
abbrev Ord (α : Type*) := GPoly α × List (Row α)

variable (n : ℕ) (fs : Row α)

/-- The table: `tab i l` are the coordinates of `w_i w_l`. -/
def table (o : Ord α) : List (List (Row α)) :=
  o.2.map fun a ↦ o.2.map fun b ↦ solve O (o.2.map (rSmul O o.1)) (pmul O n fs a b)

/-- `tab i l`. -/
def tab (T : List (List (Row α))) (i l : ℕ) : Row α := (T.getD i []).getD l []

/-- `Tr(w_m) = Σ_l tab m l l`. -/
def trw (T : List (List (Row α))) (m : ℕ) : GPoly α := sumN O (fun l ↦ ent l (tab T m l)) n

/-- The trace form `Tr(w_i w_j)`, as rows. -/
def traceM (T : List (List (Row α))) : List (Row α) :=
  (List.range n).map fun i ↦ mkRow n fun j ↦
    sumN O (fun m ↦ GPoly.mul O (ent m (tab T i j)) (trw O n T m)) n

/-- Coordinates of `w_i · g` for `g` given by coordinates. -/
def mulW (T : List (List (Row α))) (i : ℕ) (g : Row α) : Row α :=
  lcomb O g ((List.range n).map (tab T i))

/-- `(x Tr)_j = Σ_k x_k Tr(w_k w_j)`. -/
def xTr (Tr : List (Row α)) (x : Row α) (j : ℕ) : GPoly α :=
  sumN O (fun k ↦ GPoly.mul O (ent k x) (mat Tr k j)) n

/-- The conditions for `z = Σ c_i w_i`: `z g ∈ pI` for each generator `g` of `I`. Columns come in
blocks of `2n` per generator: the coordinates of `w_i g` (mod `p`), then their traces against
`w_j` (mod `p²`). -/
def multRows (T : List (List (Row α))) (Tr : List (Row α)) (G : List (Row α)) : List (Row α) :=
  (List.range n).map fun i ↦ G.flatMap fun g ↦
    let x := mulW O n T i g
    mkRow (2 * n) fun j ↦ if j < n then ent j x else xTr O n Tr x (j - n)

/-- The moduli of `multRows`. -/
def multMod (p : GPoly α) (j : ℕ) : GPoly α := if j % (2 * n) < n then p else GPoly.mul O p p

/-- The rows spanning `U = {z ∈ O : z I ⊆ pI}`, in coordinates. -/
def uRows (p : GPoly α) (o : Ord α) : List (Row α) :=
  let T := table O n fs o
  let Tr := traceM O n T
  let G := kerMod O n n Tr fun _ ↦ p
  kerMod O (2 * n * G.length) n (multRows O n T Tr G) (multMod O n p)

/-- One step: `none` if `O` is maximal at `p`, else the order `(1/p) U`. -/
def step (p : GPoly α) (o : Ord α) : Option (Ord α) :=
  let U := uRows O n fs p o
  if U.all fun c ↦ c.all fun a ↦ GPoly.isZero O (divMod O a p).2 then none
  else some (GPoly.mul O p o.1, ech O n (U.map fun c ↦ lcomb O c o.2))

/-- Iterate `step` at most `fuel` times. -/
def loop (p : GPoly α) : ℕ → Ord α → Option (Ord α)
  | 0, _ => none
  | k + 1, o => match step O n fs p o with
    | none => some o
    | some o' => loop p k o'

/-! ### Determinant and the driver -/

/-- Delete column `j`. -/
def delCol (k j : ℕ) (r : Row α) : Row α := mkRow k fun i ↦ if i < j then ent i r else ent (i + 1) r

/-- The determinant of a `k × k` matrix by expansion along the first row. -/
def detLap : ℕ → List (Row α) → GPoly α
  | 0, _ => [O.one]
  | k + 1, rows =>
    sumN O (fun j ↦ GPoly.mul O (if j % 2 = 0 then ent j (rows.headD []) else
      GPoly.neg O (ent j (rows.headD []))) (detLap k (rows.tail.map (delCol k j)))) (k + 1)

/-- The determinant of a `(k + 1) × (k + 1)` matrix, over `q ^ k`, by fraction-free elimination: with a pivot `p` in the first column, the entries become
`(p a_ij - a_i0 a_0j) / q`, and `p` is the next `q`. None when a division has a remainder. -/
def detB : ℕ → GPoly α → List (Row α) → Option (GPoly α)
  | 0, _, rows => some (ent 0 (rows.getD 0 []))
  | k + 1, q, rows =>
    match (List.range (k + 2)).find? fun i ↦ !GPoly.isZero O (ent 0 (rows.getD i [])) with
    | none => some []
    | some i =>
      let r0 := rows.getD i []
      let p := ent 0 r0
      let L := (List.range (k + 1)).map fun a ↦
        let r := rows.getD (if a + 1 = i then 0 else a + 1) []
        (List.range (k + 1)).map fun b ↦ divMod O (GPoly.sub O (GPoly.mul O p (ent (b + 1) r)) (GPoly.mul O (ent 0 r) (ent (b + 1) r0))) q
      if L.all fun l ↦ l.all fun x ↦ GPoly.isZero O x.2 then
        (detB k p (L.map (·.map Prod.fst))).map fun d ↦ if i = 0 then d else GPoly.neg O d
      else none

/-- **The determinant** of a `k × k` matrix. -/
def detL : ℕ → List (Row α) → GPoly α
  | 0, _ => [O.one]
  | k + 1, rows => (detB O k [O.one] rows).getD (detLap O (k + 1) rows)

/-- The power basis `K[t][θ]`. -/
def ord0 : Ord α := ([O.one], (List.range n).map fun i ↦ mkRow n fun j ↦ if j = i then [O.one] else [])

/-- The discriminant of `K[t][θ]`. -/
def disc : GPoly α := detL O n (traceM O n (table O n fs (ord0 O n)))

/-- The squarefree part of the discriminant. -/
def discRad : GPoly α := let D := disc O n fs; GPoly.div O D (GPoly.gcd O D (derivX O D))

/-- **Integral basis** (fuel-bounded; the proofs give enough fuel). -/
def intBasis (fuel : ℕ) : Option (Ord α) := loop O n fs (discRad O n fs) fuel (ord0 O n)

/-- **Integral basis**, with the fuel the proofs show is enough: the length of the
discriminant, which exceeds its degree. -/
def intBasisR : Option (Ord α) := intBasis O n fs (disc O n fs).length

/-! ### A root without its high powers

If `h ^ (n - j)` divides `f_j` for all `j`, then `θ = h θ₁`, where `θ₁` is a root of the polynomial with the coefficients `f_j / h ^ (n - j)`. Round 2 for `θ₁`
does not have to find the powers of `h` one by one. -/

/-- **The gcd chain** `D, gcd(D, D′), gcd(G₁, G₁′), …`, as long as its terms are not constant
(`D′ = dD/dt`). In characteristic `0`, `pᵏ ∣ Gᵢ ⇔ pᵏ⁺ⁱ ∣ D` for `p` irreducible and `k ≥ 1`, so the
last term is the product of the irreducible factors of highest multiplicity, which is the length
of the chain (`R2HermChain`). -/
def gcdChain : ℕ → GPoly α → List (GPoly α)
  | 0, _ => []
  | k + 1, G =>
    if (GPoly.trim O G).length ≤ 1 then [] else G :: gcdChain k (GPoly.gcd O G (GPoly.derivX O G))

/-- The product of a list of polynomials. -/
def prodC (Ps : List (GPoly α)) : GPoly α := Ps.foldr (GPoly.mul O) [O.one]

/-- The product of the `p ^ ⌊v / e⌋`, for the irreducible `p` in `f` with exponent `v`. -/
def rootPart (e : ℕ) (f : GPoly α) : GPoly α :=
  let ch := gcdChain O f.length f
  (List.range (ch.length / e)).foldl (fun a i ↦ let m := (i + 1) * e - 1; GPoly.mul O a (GPoly.div O (ch.getD m []) (ch.getD (m + 1) [O.one]))) [O.one]

/-- The largest `h` with `h ^ (n - j) ∣ f_j` for all `j` (nothing rests on this). -/
def rootContent : GPoly α :=
  (((List.range n).filter fun j ↦ !GPoly.isZero O (ent j fs)).map fun j ↦ rootPart O (n - j) (ent j fs)).foldl (GPoly.gcd O) []

/-- An order in the powers of `θ₁`, `θ = h θ₁`, written in the powers of `θ`. -/
def widen (h : GPoly α) (o : Ord α) : Ord α :=
  (GPoly.mul O o.1 (prodC O (List.replicate (n - 1) h)), o.2.map fun r ↦ mkRow n fun j ↦ GPoly.mul O (ent j r) (prodC O (List.replicate (n - 1 - j) h)))

/-- **Integral basis**: Round 2 for `θ / h`. -/
def intBasisT : Option (Ord α) :=
  let h := rootContent O n fs
  let q := (List.range n).map fun j ↦ divMod O (ent j fs) (prodC O (List.replicate (n - j) h))
  if (GPoly.trim O h).length ≤ 1 || !q.all fun x ↦ GPoly.isZero O x.2 then intBasisR O n fs
  else (intBasisR O n (q.map Prod.fst)).map (widen O n h)

end VerifiedRisch.R2
