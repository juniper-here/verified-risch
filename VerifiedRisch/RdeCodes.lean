import VerifiedRisch.CurveFirst
import VerifiedRisch.CurveIntegrate
import VerifiedRisch.RdeSearch
import VerifiedRisch.KtRat

/-!
# The Risch equation on the curve: the computation

For `y′ + a y = Σ cᵢ bᵢ` on the curve `L = K(x)[y]/(F)` (`K = ℚ(θ)`), every solution lies in an
explicit space (`rde_ansatz_gen`): `y = Σ_{i<n, e≤E} d_{ie} xᵉ yⁱ / Den` with constants `d_{ie}`,
where

* `Den = disc · Q_b · (D·disc)^{Mr}`: the discriminant of the curve, the product of the
  denominators of the `bᵢ`, and the denominator-times-discriminant of `a`'s problem to the power `Mr`, the bound on
  the positive rational residues of `a dx` (`brBound`);
* `E` bounds the `x`-degrees.

So `prdeCurve a bs` returns that basis (`hsCode`) and the linear conditions on `(c, d)` for
`Σ d_{ie} (h_{ie}′ + a h_{ie}) − Σ cᵢ bᵢ = 0`: reduced modulo `F`, expanded in powers of `y`
(rows over `K(x)`), denominators cleared and expanded in powers of `x` (rows over `K`).
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))

/-- The longest code in a list (a bound on degrees). -/
def maxLen {β : Type*} (l : List (List β)) : ℕ := (l.map List.length).foldr max 0

/-- A common denominator of the coefficients of `b`, and the numerators (as in `probOf`). -/
def bDen (b : GPoly (GFrac (NFK.NF f))) : GPoly (NFK.NF f) :=
  (comDen (nfOps f).O (b.map (normFrac (nfOps f).O))).1

def bNums (b : GPoly (GFrac (NFK.NF f))) : List (GPoly (NFK.NF f)) :=
  (comDen (nfOps f).O (b.map (normFrac (nfOps f).O))).2

/-- The product of the denominators of the `bᵢ`. -/
def qbCode (bs : List (GPoly (GFrac (NFK.NF f)))) : GPoly (NFK.NF f) :=
  (bs.map (bDen f)).foldr (GPoly.mul (nfOps f).O) [(nfOps f).O.one]

/-- A bound for `deg Wᵢ + k i` of the numerator of `Σ cⱼ bⱼ` over `qbCode`. -/
def dwOf (bs : List (GPoly (GFrac (NFK.NF f)))) : ℕ :=
  (bs.map fun b ↦ maxLen (bNums f b)).foldr max 0 + (bs.map fun b ↦ (bDen f b).length).sum +
    C0.k * maxLen bs

/-- The discriminant of the curve, over `K`. -/
def discK : GPoly (NFK.NF f) := (Curves.discRC C0.Fc C0.n C0.k).map (nfcToNfk f)

/-- `D · disc` of the problem of `a`, over `K`. -/
def ddK (a : GPoly (GFrac (NFK.NF f))) : GPoly (NFK.NF f) :=
  (mul (probOf f C0 a).D (Curves.discRC (probOf f C0 a).Fc (probOf f C0 a).n
    (probOf f C0 a).k)).map (nfcToNfk f)

variable (hS : C0.shapeOK = true)

/-- The residue bound of `a`. -/
def mrOf (a : GPoly (GFrac (NFK.NF f))) : ℕ :=
  CurveNF.brBound f (probOf f C0 a) (shapeOK_probOf f C0 hS a)

/-- The denominator of the ansatz. -/
def denCode (a : GPoly (GFrac (NFK.NF f))) (bs : List (GPoly (GFrac (NFK.NF f)))) :
    GPoly (NFK.NF f) :=
  GPoly.mul (nfOps f).O (discK f C0)
    (GPoly.mul (nfOps f).O (qbCode f bs) (gpow (nfOps f).O (ddK f C0 a) (mrOf f C0 hS a)))

/-- The bound on the `x`-degrees of the ansatz. -/
def degE (a : GPoly (GFrac (NFK.NF f))) (bs : List (GPoly (GFrac (NFK.NF f)))) : ℕ :=
  (qbCode f bs).length + mrOf f C0 hS a * (ddK f C0 a).length +
    (dwOf f C0 bs + 1 + mrOf f C0 hS a) +
    ((C0.n - 1) * (C0.n - 1) + (C0.n - 1)) * C0.degBC

/-- The code of `xᵉ yⁱ / Den`. -/
def basisCode (i e : ℕ) (den : GPoly (NFK.NF f)) : GPoly (GFrac (NFK.NF f)) :=
  List.replicate i (OX f).zero ++
    [(List.replicate e (nfOps f).O.zero ++ [(nfOps f).O.one], den)]

/-- **The ansatz basis.** -/
def hsCode (a : GPoly (GFrac (NFK.NF f))) (bs : List (GPoly (GFrac (NFK.NF f)))) :
    List (GPoly (GFrac (NFK.NF f))) :=
  let E := degE f C0 hS a bs
  let den := denCode f C0 hS a bs
  (List.range C0.n).flatMap fun i ↦ (List.range (E + 1)).map fun e ↦ basisCode f i e den

variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

/-- The columns: `−bᵢ` and `h′ + a h`. -/
def colsCode (a : GPoly (GFrac (NFK.NF f))) (bs : List (GPoly (GFrac (NFK.NF f)))) :
    List (GPoly (GFrac (NFK.NF f))) :=
  bs.map (OL f C0).neg ++ (hsCode f C0 hS a bs).map fun h ↦
    (OL f C0).add ((OL f C0).deriv h) ((OL f C0).mul a h)

/-- The rows over `K(x)`: the `yⁱ`-coefficients of the reduced columns. -/
def kxRows (a : GPoly (GFrac (NFK.NF f))) (bs : List (GPoly (GFrac (NFK.NF f)))) :
    List (List (GFrac (NFK.NF f))) :=
  let cs := colsCode f C0 hS a bs
  expandRows (OX f) cs.length (cs.map (GPoly.algRed (OX f) (fxCode f C0)))

/-- The rows over `K`: denominators cleared, expanded in powers of `x`. -/
def kRows (a : GPoly (GFrac (NFK.NF f))) (bs : List (GPoly (GFrac (NFK.NF f)))) :
    List (List (NFK.NF f)) :=
  let N := (colsCode f C0 hS a bs).length
  (kxRows f C0 hS a bs).flatMap fun ρ ↦ expandRows (nfOps f).O N
    (comDen (nfOps f).O (ρ.map (normFrac (nfOps f).O))).2

/-- **The Risch equation on the curve.** -/
def prdeCurve (a : GPoly (GFrac (NFK.NF f))) (bs : List (GPoly (GFrac (NFK.NF f)))) :
    List (GPoly (GFrac (NFK.NF f))) × List (List (GPoly (GFrac (NFK.NF f)))) :=
  (hsCode f C0 hS a bs, (kRows f C0 hS a bs).map (·.map (constL f)))

end CurveBar

end VerifiedRisch
