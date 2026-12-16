import VerifiedRisch.R2InfRes
import VerifiedRisch.PolyForm
import VerifiedRisch.R2InfPrim

/-!
# The Risch equation at infinity: the top-down loop (milestone 2, step 7): the code

We look for all `Y = Σᵢ yᵢ wᵢ` (`yᵢ ∈ K[t]`, `w` an integral basis normal at infinity with
exponents `e`) and constants `c` with `a Y′ + b Y = Σₘ cₘ Gₘ` (`a, b ∈ K[t]`, `Gₘ` integral, given
by coordinates in `w`), `t′ = w₀ + w₁ t`, and `Y` of weighted degree `≤ N`: in the basis
`w̃ᵢ = t^(eᵢ) wᵢ`, `Y = Σ_{j ≤ N} tʲ Vⱼ` with `Vⱼ` in the `K`-span of the `w̃ᵢ`.

As in `PolyPrde`, the unknowns are linear forms in constant parameters (the first ones are the
`cₘ`), found from the top down. With `δ = max (deg a) (deg b)`, the coefficient of `t^(j+δ)` in
`a Y′ + b Y − Σ cₘ Gₘ`, read in the residue algebra `R̄` at infinity, involves `Vⱼ` only through
`a_δ (δ_R(V̄ⱼ) + j w₁ V̄ⱼ) + b_δ V̄ⱼ` (`δ_R`: `resDeriv`, `w₁ = t′/t` at infinity). So
* if `deg a < deg b`, `V̄ⱼ = −R / b_δ`;
* otherwise `δ_R(V) + (j w₁ + b_δ/a_δ) V = −R/a_δ` is a parametric Risch equation in `R̄`, solved
  by the oracle `prdeR` (same shape as `RischOps.prde`, with elements of `R̄` as coordinate
  vectors), which adds parameters and linear conditions.

The coordinate `i` of `Vⱼ` is the coefficient of `t^(j+eᵢ)` in `yᵢ`; when `j + eᵢ < 0` it must
vanish (a condition). At the end every coefficient of `E (a Y′ + b Y − Σ cₘ Gₘ)` in the basis `w`
(`derivMat`: `E wᵢ′ = Σⱼ Mᵢⱼ wⱼ`) becomes a condition, so every choice of parameters meeting the
conditions is a solution. Completeness rests on the degree bound `N` and on the oracle. No proofs
yet.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} (O : COps α)

/-- The sum of two polynomials whose coefficients are forms. -/
def fpAdd : List (List α) → List (List α) → List (List α)
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => fAdd O a b :: fpAdd p q

/-- `A p` for `A ∈ K[t]` and `p` with form coefficients. -/
def fpMul (A : GPoly α) (p : List (List α)) : List (List α) :=
  (List.range (A.length + p.length)).map fun k ↦
    fSum O ((List.range (k + 1)).map fun i ↦ fSmul O (A.getD i O.zero) (p.getD (k - i) []))

/-- `p′` for `t′ = w₀ + w₁ t`. -/
def fpDer (w0 w1 : α) (p : List (List α)) : List (List α) :=
  (List.range p.length).map fun l ↦ dqForm O w0 w1 p l

/-- The power series `1 / Ẽ(z)` to order `S`, `Ẽ(z) = z^(deg E) E(1/z)`: coefficient `s` of
`1/E` at infinity is that of `t^(−deg E − s)`. -/
def invSer (E : GPoly α) (S : ℕ) : List α :=
  let Q := (GPoly.trim O E).reverse
  let q0 := O.inv (Q.getD 0 O.zero)
  (List.range (S + 1)).foldl (fun u s ↦
    let acc := (List.range s).foldl (fun a i ↦
      O.add a (O.mul (Q.getD (i + 1) O.zero) (u.getD (s - 1 - i) O.zero))) O.zero
    u ++ [O.mul (if s = 0 then O.one else O.neg acc) q0]) []

/-- The coefficient of `t^L` in `R(t) tᵃ / E` (`u = invSer E S`, `dE = deg E`), as a form. -/
def coefInf (u : List α) (dE : ℕ) (R : List (List α)) (a L : ℤ) : List α :=
  fSum O ((List.range R.length).map fun (m : ℕ) ↦
    let s : ℤ := (m : ℤ) + a - L - dE
    if 0 ≤ s then fSmul O (u.getD s.toNat O.zero) (R.getD m []) else [])

variable (n : ℕ)

/-- `E (a Y′ + b Y − Σ cₘ Gₘ)` in the basis `w`, `Y = Σ yᵢ wᵢ`, `cₘ` the parameter `m`. -/
def resid (w0 w1 : α) (EM : GPoly α × List (Row α)) (a b : GPoly α) (Gs : List (Row α))
    (ys : List (List (List α))) : List (List (List α)) :=
  let E := EM.1
  (List.range n).map fun j ↦
    let yj := ys.getD j []
    let dY := fpAdd O (fpMul O E (fpDer O w0 w1 yj))
      ((List.range n).foldl (fun s i ↦ fpAdd O s (fpMul O (mat EM.2 i j) (ys.getD i []))) [])
    let rhs := (List.range Gs.length).foldl (fun s m ↦ fpAdd O s
      (fpMul O (GPoly.neg O (GPoly.mul O E (ent j (Gs.getD m [])))) [fUnit O m])) []
    fpAdd O (fpMul O a dY) (fpAdd O (fpMul O (GPoly.mul O E b) yj) rhs)

/-- The state: the coordinates `yᵢ` (form coefficients), the conditions, the number of
parameters. -/
structure ISt (α : Type*) where
  ys : List (List (List α))
  rows : List (List α)
  np : ℕ

/-- Add `tʲ V` (in the basis `w̃`) to `Y`: `V_i` goes to the coefficient of `t^(j+eᵢ)` in `yᵢ`,
or becomes a condition when `j + eᵢ < 0`. -/
def addV (e : List ℤ) (j : ℤ) (V : List (List α)) (st : ISt α) : ISt α :=
  (List.range n).foldl (fun st i ↦
    let k := j + e.getD i 0
    if 0 ≤ k then
      { st with ys := st.ys.set i (fpAdd O (st.ys.getD i [])
          (List.replicate k.toNat [] ++ [V.getD i []])) }
    else { st with rows := st.rows ++ [V.getD i []] }) st

/-- The last index `q ≥ k` with `ρ_q ≠ 0`. -/
def pivotFrom (k : ℕ) (ρ : List α) : Option ℕ :=
  ((List.range ρ.length).filter fun q ↦ k ≤ q && !O.isZero (ρ.getD q O.zero)).getLast?

/-- `ρ / ρ_q`, when all its entries are constants (then `π_q = −Σ_{i≠q} (ρᵢ/ρ_q) πᵢ`). -/
def constRow (q : ℕ) (ρ : List α) : Option (List α) :=
  let r := fSmul O (O.inv (ρ.getD q O.zero)) ρ
  if r.all fun c ↦ O.isZero (O.deriv c) then some r else none

/-- Substitute `π_q = −Σ_{i≠q} rᵢ πᵢ` (`r_q = 1`) into a form and drop `π_q`. -/
def substF (q : ℕ) (r f : List α) : List α :=
  (fAdd O f (fSmul O (O.neg (f.getD q O.zero)) r)).eraseIdx q

/-- One elimination: the first condition with constant coefficients (after scaling) and a
pivot among the parameters `≥ k` (so the `cₘ` stay) removes that parameter. -/
def elimOne (k : ℕ) (st : ISt α) : Option (ISt α) :=
  let ok : ℕ → Bool := fun i ↦ match pivotFrom O k (st.rows.getD i []) with
    | some q => (constRow O q (st.rows.getD i [])).isSome
    | none => false
  match (List.range st.rows.length).find? ok with
  | none => none
  | some i =>
    let ρ := st.rows.getD i []
    match pivotFrom O k ρ with
    | none => none
    | some q => match constRow O q ρ with
      | none => none
      | some r => some
        { ys := st.ys.map (·.map (substF O q r))
          rows := ((st.rows.eraseIdx i).map (substF O q r)).filter fun ρ ↦ !ρ.all O.isZero
          np := st.np - 1 }

/-- Eliminate parameters by conditions with constant coefficients, as long as one remains
(fuel: the number of conditions). The solutions are the same, with fewer parameters. -/
def elimC (k : ℕ) : ℕ → ISt α → ISt α
  | 0, st => st
  | m + 1, st => match elimOne O k st with
    | some st' => elimC k m st'
    | none => st

/-- One step of the loop, at weighted degree `j`. -/
def iStep (prdeR : α → List (List α) → List (List α) × List (List α)) (w0 w1 : α)
    (EM : GPoly α × List (Row α)) (e : List ℤ) (a b : GPoly α) (Gs : List (Row α))
    (j : ℤ) (st : ISt α) : ISt α :=
  let δ := max a.length b.length - 1
  let R := resid O n w0 w1 EM a b Gs st.ys
  let S := (R.map List.length).foldr max 0 + (e.map Int.natAbs).foldr (· + ·) 0 + (j + δ).natAbs
  let u := invSer O EM.1 S
  let dE := (GPoly.trim O EM.1).length - 1
  let Rj := (List.range n).map fun i ↦ coefInf O u dE (R.getD i []) (-e.getD i 0) (j + δ)
  if a.length < b.length then
    addV O n e j (Rj.map (fSmul O (O.neg (O.inv (b.getD δ O.zero))))) st
  else
    let ia := O.inv (a.getD δ O.zero)
    let f := O.add (O.mul (intC O j) w1) (O.mul (b.getD δ O.zero) ia)
    let hs := (List.range st.np).map fun p ↦
      (List.range n).map fun i ↦ O.neg (O.mul ((Rj.getD i []).getD p O.zero) ia)
    let r := prdeR f hs
    let V := (List.range n).map fun i ↦
      fSum O ((List.range r.1.length).map fun l ↦
        fSmul O ((r.1.getD l []).getD i O.zero) (fUnit O (st.np + l)))
    addV O n e j V
      { st with rows := st.rows ++ r.2.map (·.take (st.np + r.1.length))
                np := st.np + r.1.length }

/-- The steps for `j = N, N − 1, …, N − s + 1`. -/
def iRun (prdeR : α → List (List α) → List (List α) × List (List α)) (w0 w1 : α)
    (EM : GPoly α × List (Row α)) (e : List ℤ) (a b : GPoly α) (Gs : List (Row α))
    (N : ℤ) : ℕ → ISt α → ISt α
  | 0, st => st
  | s + 1, st =>
    let st' := iStep O n prdeR w0 w1 EM e a b Gs N st
    iRun prdeR w0 w1 EM e a b Gs (N - 1) s (elimC O Gs.length st'.rows.length st')

/-- **The parametric Risch equation at infinity**, for weighted degree `≤ N`: the coordinates of
`Y` as forms, the conditions (every coefficient of the final residual among them) and the number
of parameters. -/
def infPrde (prdeR : α → List (List α) → List (List α) × List (List α)) (w0 w1 : α)
    (EM : GPoly α × List (Row α)) (e : List ℤ) (a b : GPoly α) (Gs : List (Row α)) (N : ℤ) :
    ISt α :=
  let jmin := (e.map (fun x ↦ -x)).foldr min N
  let steps := (N - jmin + 1).toNat
  let st := iRun O n prdeR w0 w1 EM e a b Gs N steps ⟨List.replicate n [], [], Gs.length⟩
  { st with rows := st.rows ++ (resid O n w0 w1 EM a b Gs st.ys).flatten }

/-- **An oracle for a split residue algebra.** When `R̄` has a basis of constant orthogonal
idempotents `εᵢ = Σⱼ Pᵢⱼ w̄ⱼ` (each place over infinity has residue field `K`), with
`Q = P⁻¹`, the equation `δ_R(V) + f V = Σ cₚ hₚ` is `uᵢ′ + f uᵢ = Σ cₚ (hₚ Q)ᵢ` on each
coordinate `V = Σ uᵢ εᵢ`, solved by `K`'s own `prde`; the new parameters of the coordinates are
put one block after another. -/
def splitPrde (prde : α → List α → List α × List (List α)) (P Q : List (List α)) (f : α)
    (hs : List (List α)) : List (List α) × List (List α) :=
  let np := hs.length
  let rs := (List.range n).map fun i ↦
    prde f (hs.map fun h ↦ sumA O (fun j ↦ O.mul (h.getD j O.zero) ((Q.getD j []).getD i O.zero)) n)
  let offs := (List.range n).map fun i ↦ ((rs.take i).map fun r ↦ r.1.length).foldr (· + ·) 0
  let sols := (List.range n).flatMap fun i ↦ ((rs.getD i ([], [])).1).map fun u ↦
    (List.range n).map fun j ↦ O.mul u ((P.getD i []).getD j O.zero)
  let rows := (List.range n).flatMap fun i ↦ ((rs.getD i ([], [])).2).map fun ρ ↦
    ρ.take np ++ List.replicate (offs.getD i 0) O.zero ++ ρ.drop np
  (sols, rows)

end VerifiedRisch.R2
