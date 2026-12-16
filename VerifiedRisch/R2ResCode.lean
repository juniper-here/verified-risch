import VerifiedRisch.R2IdealCode

/-!
# The residue polynomial on a curve (milestone 2, step 6d): the code

For `ω = (G/D) dx` with `G` integral (coordinates `G_i(x)` in the basis `w` of the integral
closure, multiplication table `T`) and `D ∈ K[x]` squarefree of degree `d`, the residues of `ω`
over the roots of `D` are, up to branch indices, the values of `G/D′` at the places over those
roots (Trager's thesis, ch. 5, Theorem 2). Those values are the roots of

  `R(Z) = det(Z · D′ − G)` on `Ō / D Ō`,

a `K`-space of dimension `n d` with basis `x^j w_i` (`i < n`, `j < d`): over a root `a` of `D`,
`Ō / (x − a) Ō` is the product of the local rings of the places over `a`, and multiplication by
`Z D′ − G` has determinant `Π_P (Z D′(a) − G(P))^(e_P)`. Unlike Trager's double resultant, this
needs only linear algebra over `K`.

`resPoly` returns `R(Z)` (a polynomial over `K`, by `detL`: cofactor expansion, fine for small
`n d`). Proofs are not written yet.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α) (n : ℕ)

/-- `p mod D`, padded to `d` coefficients. -/
def modD (D p : GPoly α) (d : ℕ) : List α :=
  let r := (GPoly.divMod O p D).2
  (List.range d).map fun j ↦ r.getD j O.zero

/-- The coordinates of an element (coordinates `c_i(x)` in `w`) of `Ō / D Ō` in the basis
`x^j w_i`, index `i d + j`. -/
def flatMod (D : GPoly α) (d : ℕ) (c : Row α) : List α :=
  (List.range n).flatMap fun i ↦ modD O D (ent i c) d

/-- The rows of `Z D′ − G` on `Ō / D Ō`: entry `[−g, δ]` stands for `δ Z − g`. -/
def resRows (T : List (List (Row α))) (D : GPoly α) (G : Row α) : List (Row α) :=
  let d := D.length - 1
  let D' := GPoly.derivX O D
  (List.range n).flatMap fun i ↦ (List.range d).map fun j ↦
    let xj : GPoly α := List.replicate j O.zero ++ [O.one]
    let g := flatMod O n D d (mkRow n fun l ↦ GPoly.mul O xj (ent l (mulW O n T i G)))
    let δ := flatMod O n D d (mkRow n fun l ↦ if l = i then GPoly.mul O xj D' else [])
    (List.range (n * d)).map fun m ↦ [O.neg (g.getD m O.zero), δ.getD m O.zero]

/-- **The residue polynomial** `R(Z) = det(Z D′ − G)` on `Ō / D Ō`. -/
def resPoly (T : List (List (Row α))) (D : GPoly α) (G : Row α) : GPoly α :=
  detL O (n * (D.length - 1)) (resRows O n T D G)

/-- `c mod D`, coordinatewise. -/
def rowMod (D : GPoly α) (c : Row α) : Row α :=
  mkRow n fun i ↦ (GPoly.divMod O (ent i c) D).2

/-- `g^k mod D Ō`, by repeated squaring (coordinates in `w`). -/
def powMod (T : List (List (Row α))) (D : GPoly α) (g : Row α) : ℕ → Row α
  | 0 => rowMod O n D (mkRow n fun i ↦ if i = 0 then [O.one] else [])
  | k + 1 =>
    let h := powMod T D g ((k + 1) / 2)
    let h2 := rowMod O n D (mulC O n T h h)
    if (k + 1) % 2 = 0 then h2 else rowMod O n D (mulC O n T h2 g)
  decreasing_by omega

/-- **The residue ideal** `J_r = (G − r D′)ᵏ Ō + D Ō`: on the places over the roots of `D`
where `G/D′ = r` it has the order of `D`, elsewhere order `0`, once `k` is at least every branch
index (`k = n` will do). The constant `r D′` is put on `w₀`, so the basis must start with
`w₀ = 1` (it does in the examples; not yet proved for `intBasisT`). -/
def resIdeal (T : List (List (Row α))) (D : GPoly α) (G : Row α) (r : α) (k : ℕ) : Idl α :=
  let D' := GPoly.derivX O D
  let g := mkRow n fun i ↦ GPoly.add O (ent i G) (if i = 0 then GPoly.smul O (O.neg r) D' else [])
  idAdd O n (idGen O n T [O.one] [powMod O n T D g k])
    ([O.one], (idOne O n).2.map (rSmul O D))

end VerifiedRisch.R2
