import VerifiedRisch.KtEch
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
  `[M | 1]` stacked on the moduli;
* `step`: the radical `I` of `pO` (trace form mod `p`), then `U = {z ∈ O : z I ⊆ pI}`; the new
  order is `(1/p) U`, or `none` when `U = pO` (then `O` is maximal at `p`);
* `intBasis`: start from `K[t][θ]`, take `p` the squarefree part of the discriminant, iterate.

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

/-- The rows `[M_i | e_i]` for `i < n` and `[q_j e_j | 0]` for `j < m`. -/
def kerIn (m n : ℕ) (Ms : List (Row α)) (q : ℕ → GPoly α) : List (Row α) :=
  (List.range n).map (fun i ↦ mkRow (m + n) fun j ↦
      if j < m then mat Ms i j else if j = m + i then [O.one] else []) ++
    (List.range m).map (fun j ↦ mkRow (m + n) fun k ↦ if k = j then q j else [])

/-- Generators of `{c : Σ_i c_i M_i ≡ 0 mod q_j in each column j < m}`. -/
def kerMod (m n : ℕ) (Ms : List (Row α)) (q : ℕ → GPoly α) : List (Row α) :=
  ((ech O (m + n) (kerIn O m n Ms q)).filter fun r ↦ (r.take m).all (GPoly.isZero O)).map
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
def detL : ℕ → List (Row α) → GPoly α
  | 0, _ => [O.one]
  | k + 1, rows =>
    sumN O (fun j ↦ GPoly.mul O (if j % 2 = 0 then ent j (rows.headD []) else
      GPoly.neg O (ent j (rows.headD []))) (detL k (rows.tail.map (delCol k j)))) (k + 1)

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
def intBasisT : Option (Ord α) := intBasis O n fs (disc O n fs).length

end VerifiedRisch.R2
