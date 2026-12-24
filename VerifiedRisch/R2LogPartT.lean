import VerifiedRisch.R2CertDiv
import VerifiedRisch.T3MmHalts
import VerifiedRisch.ExtHaltN
import VerifiedRisch.R2CurveProb
import VerifiedRisch.R2NormCodeB
import VerifiedRisch.T3IBCert
import VerifiedRisch.R2LogCode
import VerifiedRisch.T3LiftMargin
import VerifiedRisch.T3Canon
import VerifiedRisch.T3GcdRed

/-!
# The log part with the torsion order: the code (N7b, step 5)

`logPartT` is `logPart` (`R2LogCode`) with RTB's torsion test in place of the bound `B` of
`firstPrinc`. For constants a number field `K` (codes read in `ℚ[θ]/(f)` by `cv`):

1. the residues `rs` and the residue ideals `J_r`, as in `logPart`;
2. the curve problem `P0 = probR2 cv n kd fs (ofW oW (D, G))` (the curve and `(G/D) dx`), the field
   loop with roots of unity `extRunN` (fuel `fuel`), giving a number field `F' ⊇ K` with the
   special points, their branch certificates and a primitive `nLcm`-th root of unity `ζ`; the
   points are lifted once above the precision margin (`liftMargin`);
3. a global certificate `Tg` (`globalOfR2`: Round 2's basis normal at infinity, `normBasis`, in
   RTB's normal shape, with certificates lifted above RTB's precision bounds);
4. for every field coordinate `j₀` of `F'`: the multiplier search `mmLift` (sizes `< Bmax`), the
   place certificate `Pc` at the size found, `s`, `eL`, the integer exponents
   `m_r = −λ s coord_{j₀}(r)` (`λ` the common denominator), `Z = Πᵣ J_r^{m_r}`, and `torsOrd Z mm`.

Every step that the specification (`logPartT_spec`) needs is checked at run time: `D ≠ 0` trimmed,
the residue polynomial `≠ 0`, the global check, the lifted problem's validity, the place check, RTB's residue check `torsResCheckP`, the degree `Σ eL = cΓ`, that each
computed residue is `0` or one of the `r`, and that the fibres of `Pc` cover the roots of `D`.
-/

namespace VerifiedRisch.R2

open CPoly Sup Curves Puis NFC EllQuad.QCoords GPoly Ech

section Norm

variable {F : Type*} [Field F] [DecidableEq F]

/-- The first index with exponent `0`. -/
def idx0Of (es : List ℤ) : ℕ := es.findIdx fun e ↦ decide (e = 0)

/-- The transposition `(0 i₀)`. -/
def swap0 (i₀ j : ℕ) : ℕ := if j = 0 then i₀ else if j = i₀ then 0 else j

/-- `(lc D)⁻¹`. -/
def lcInv (D : CPoly F) : F := ((trim D).getLastD 1)⁻¹

/-- The monic denominator (canonical list). -/
def normDc (D : CPoly F) : CPoly F := canonP ((trim D).map (· * lcInv D))

/-- The basis in RTB's normal shape: `D` at index `0`, the rest swapped and divided by `lc D`
(in canonical form, `canonB`, the lists of RTB's `ofB`). -/
def normBc (n : ℕ) (Bs : List (BPoly F)) (D : CPoly F) (i₀ : ℕ) : List (BPoly F) :=
  (List.range n).map fun j ↦
    if j = 0 then [normDc D]
    else canonB ((Bs.getD (swap0 i₀ j) []).map fun p ↦ p.map (· * lcInv D))

/-- The pole orders at infinity, `δⱼ = −e_{swap j}`. -/
def normδL (n : ℕ) (es : List ℤ) (i₀ : ℕ) : List ℕ :=
  (List.range n).map fun j ↦ (-(es.getD (swap0 i₀ j) 0)).toNat

/-- The gcd of the denominator and of the entries of the rows other than `i₀` (the constant
function): after dividing by it nothing common is left (`coprime_red`). -/
def gcdRows (n i₀ : ℕ) (D : CPoly F) (Bs : List (BPoly F)) : CPoly F :=
  gcdAllC D (((List.range n).filter fun l ↦ l ≠ i₀).flatMap fun l ↦ Bs.getD l [])

/-- The gcd of Round 2's denominator and its non-constant rows, read in `F`. -/
def redG {α : Type*} (emb : α → F) (o : Ord α) (es : List ℤ) (n : ℕ) : CPoly F :=
  gcdRows n (idx0Of es) (cvP emb o.1) (o.2.map (cvB emb))

/-- The reduced denominator. -/
def redD {α : Type*} (emb : α → F) (o : Ord α) (es : List ℤ) (n : ℕ) : CPoly F :=
  quoC (redG emb o es n) (cvP emb o.1)

/-- The reduced numerators. -/
def redBs {α : Type*} (emb : α → F) (o : Ord α) (es : List ℤ) (n : ℕ) : List (BPoly F) :=
  (o.2.map (cvB emb)).map (·.map (quoC (redG emb o es n)))

/-- The special points with their branch certificates lifted above RTB's precision bound for
the denominator `Dc`. -/
def ptsR2 (Dc : CPoly F) (P : CurveProb F) : List (F × BranchCert F) :=
  P.pts.map fun ac ↦
    (ac.1, liftCert P.Fc P.n ac.1 ac.2 (max ac.2.prec (muD Dc ac.1 ac.2.N + ac.2.N)))

/-- The pole-order bound above infinity of the basis `Bc` over `Dc`. -/
def tIR2 (Dc : CPoly F) (Bc : List (BPoly F)) (P : CurveProb F) : ℕ :=
  ((List.range P.n).map fun j ↦ synDelta P.k Dc (Bc.getD j [])).foldr max 0

/-- The certificate above infinity, lifted above RTB's precision bound. -/
def infR2 (Dc : CPoly F) (Bc : List (BPoly F)) (P : CurveProb F) : BranchCert F :=
  liftCert (invB P.Fc P.k (P.k * P.n)) P.n 0 P.inf
    (max P.inf.prec (P.inf.N * tIR2 Dc Bc P + P.inf.N))

/-- **The global certificate of a curve problem from a basis normal at infinity** `(o, es)` (codes
read in `F` by `emb`), with the branch certificates lifted above RTB's precision bounds. The
fraction `Bⱼ/D` is first reduced by the gcd of `D` and the numerators, so that the roots of `D`
lie among those of the discriminant (RTB's cover polynomial). -/
def globalOfR2 {α : Type*} (emb : α → F) (o : Ord α) (es : List ℤ) (P : CurveProb F) :
    GlobalCert F :=
  let D := redD emb o es P.n
  let i₀ := idx0Of es
  let Bc := normBc P.n (redBs emb o es P.n) D i₀
  let Dc := normDc D
  let δL := normδL P.n es i₀
  ⟨P.Fc, P.n, P.k, P.k, ibCertOf P.n P.k Bc Dc δL (ptsR2 Dc P) (infR2 Dc Bc P), 0, [], [], [],
    [], 0⟩

end Norm

section Code

variable {α : Type*} (O : COps α) (n : ℕ)

/-- **The residues** of `logPart`: the distinct nonzero roots found. -/
def resL (cr : List α → List α) (T : List (List (Row α))) (D : GPoly α) (G : Row α) : List α :=
  dedupO O ((cr (resPoly O n T D G)).filter fun r ↦ !O.isZero r)

/-- The integer exponent `−λ c`. -/
def expOf (lam : ℕ) (c : ℚ) : ℤ := -((lam : ℚ) * c).num

variable {M : CPoly ℚ} [Fact (Irreducible (toPoly M))]

/-- **The checks** behind the specification, for one coordinate. -/
def certOK (D : GPoly α) (rs : List α) (emb : α → NF M)
    (P : CurveProb (NF M)) (Tg : GlobalCert (NF M)) (Pc : PlaceCert (NF M)) (eL : List ℕ) (s : ℕ)
    (j₀ : Fin (dim (NF M))) : Bool :=
  P.valid && Pc.check Tg.Fc Tg.n && torsResCheckP P Tg Pc (eL.map fun e : ℕ ↦ (e : ℤ)) s j₀ &&
    decide ((∑ j ∈ Finset.range Pc.fib.length, eL.getD j 0) = Pc.cΓ) &&
    (List.range Pc.fib.length).all (fun j ↦ (List.range Tg.n).all fun k ↦
      let ρ := P.resFin (Pc.fα j) (Pc.fc j) (Pc.apx j k) / Pc.fN j
      decide (ρ = 0) || rs.any fun r ↦ decide (ρ = emb r)) &&
    coverCheck (cvP emb D) Pc.αs

/-- One coordinate's answer: the coordinate's basis vector `bvec j₀`, the scale `λ s`, the ideal
`Z`, the multiplier `mm` and `torsOrd Z mm`. -/
abbrev CoordAns (α : Type*) (F : Type*) :=
  F × ℕ × Idl α × ℕ × Option (ℕ × GPoly α × Row α)

/-- **Genus `0`** (`∑ δ + 1 = n`): every divisor of degree `0` is principal, so the multiplier is
`1` and no search is needed. -/
def genusZero (Tg : GlobalCert (NF M)) : Bool :=
  decide ((∑ j ∈ Finset.range Tg.n, Tg.I.δL.getD j 0) + 1 = Tg.n)

/-- **The multiplier at size `B`**: `1` in genus `0`, else the two-prime search `mmLift`. -/
def mmSearch (Tg : GlobalCert (NF M)) (P : CurveProb (NF M))
    (ζf : NF M × BranchCert (NF M) → NF M) (j₀ : Fin (dim (NF M))) (B : ℕ) : Option ℕ :=
  if genusZero Tg then some 1 else mmLift Tg P ζf j₀ B

/-- **One coordinate**: the multiplier search, the place certificate at the size found, the
checks, `Z = Πᵣ J_r^{m_r}` and its torsion order. -/
def coordT (fs : Row α) (oW oI : Ord α) (T : List (List (Row α))) (D : GPoly α)
    (Js : List (Idl α)) (rs : List α) (emb : α → NF M) (P : CurveProb (NF M))
    (Tg : GlobalCert (NF M)) (ζf : NF M × BranchCert (NF M) → NF M) (Bmax : ℕ)
    (j₀ : Fin (dim (NF M))) : Option (CoordAns α (NF M)) :=
  match (List.range Bmax).findSome? (fun B ↦ (mmSearch Tg P ζf j₀ B).map fun mm ↦ (B, mm)) with
  | none => none
  | some (B, mm) =>
    let t := tOf Tg (PlCert.Ds P ζf j₀ 0) P.pts.length B
    let P' := liftP P t
    let Pc := PlCert.cert P' ζf j₀
    let s := PlCert.sP P' ζf j₀
    let eL := P'.pts.map (PlCert.eLP P' ζf j₀)
    let lam := denL (rs.map fun r ↦ (s : ℚ) * coord j₀ (emb r))
    let Z := idProdZ O n T Js (rs.map fun r ↦ expOf lam ((s : ℚ) * coord j₀ (emb r)))
    if certOK D rs emb P' Tg Pc eL s j₀ then
      some (bvec j₀, lam * s, Z, mm, torsOrd O n fs oW oI T Z mm)
    else none

/-- The answer of `logPartT`: the field `ℚ[γ]/(M′)` and one answer per coordinate. -/
abbrev LogAnsT (α : Type*) :=
  Σ M' : CPoly ℚ, Σ' _ : Kron.irredQ M' = true, List (CoordAns α (NF M'))

/-- **The log part with the torsion order.** `cv` reads the codes in `ℚ[θ]/(f)`; `kd` is the
problem's degree bound, `fuel` the field loop's, `Bmax` the multiplier search's. -/
def logPartT (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (cv : α → NF f)
    (cr : List α → List α) (fs : Row α) (oW oI : Ord α) (T : List (List (Row α)))
    (D : GPoly α) (G : Row α) (one : Row α) (kd fuel Bmax : ℕ) : Option (LogAnsT α) :=
  let rs := resL O n cr T D G
  let Js := rs.map fun r ↦ resIdeal O n T D G r n one
  let P0 := probR2 cv n kd fs (ofW O oW (D, G))
  match normBasis O n fs with
  | none => none
  | some (o, es) =>
  if !GPoly.isZero O D && (GPoly.trim O D).length == D.length &&
      !GPoly.isZero O (resPoly O n T D G) then
  if hS : P0.shapeOK = true then
    match extRunN f P0 hS fuel with
    | none => none
    | some ⟨M', hM', r, pts, inf, ζ⟩ =>
      haveI : Fact (Irreducible (toPoly M')) := ⟨Kron.irredQ_sound M' hM'⟩
      if hr : EllQuad.evalQK f r = 0 then
        let φ := CurveNF.embC f M' (r := r) (by rwa [EllQuad.evalQK_eq] at hr)
        let P := liftMargin (P0.baseChange φ P0.k pts inf)
        let emb : α → NF M' := fun a ↦ φ (cv a)
        let ζf : NF M' × BranchCert (NF M') → NF M' := fun ac ↦ ζ ^ (nLcm pts / ac.2.N)
        let Tg := globalOfR2 emb o es P
        if Tg.globalCheck = true then
          ((List.finRange (dim (NF M'))).mapM fun j₀ ↦
            coordT O n fs oW oI T D Js rs emb P Tg ζf Bmax j₀).map fun l ↦ ⟨M', hM', l⟩
        else none
      else none
  else none
  else none

end Code

end VerifiedRisch.R2
