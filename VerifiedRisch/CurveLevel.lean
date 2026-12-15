import VerifiedRisch.CurveLdr
import VerifiedRisch.AlgConst

/-!
# The curve as a level of the tower

`curveOps` collects the curve's procedures (integration, the Risch equation, the log-derivative
test, constant roots and rational null spaces) and `curveField` their specifications, with
`ldrOk = IsEC`. `curveLevel` is the curve field `L = K(x)(y)` as a level: Theorem A holds on it
(`Level.decide`).
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}

/-- **The curve's procedures.** -/
def curveOps (hS : C0.shapeOK = true) (habs : AbsIrr f C0) : RischOps (GPoly (GFrac (NFK.NF f))) where
  O := OL f C0
  integrate := curveIntegrate hS habs
  prde := prdeCurve f C0 hS
  logDerivRel := ldrCurve hS habs
  intRoots := algIntRoots (xOps (nfOps f)) (fxCode f C0)
  ratRoots := algRatRoots (xOps (nfOps f)) (fxCode f C0)
  ratNull := curveRatNull C0
  cRoots := algCRoots (xOps (nfOps f)) (fxCode f C0)

variable [hi : Fact (Irreducible (FX f C0))] [hm : Fact (FX f C0).Monic]

lemma curve_intRoots_spec (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (p : List (GPoly (GFrac (NFK.NF f))))
    (hc : ∀ a ∈ p, ((ML f C0).sem a)′ = 0) (hp : GPoly.toPoly (ML f C0) p ≠ 0) (n : ℤ) :
    n ∈ algIntRoots (xOps (nfOps f)) (fxCode f C0) p ↔
      (GPoly.toPoly (ML f C0) p).eval (n : LC f C0) = 0 := by
  have : Fact (Irreducible (FbarX f C0)) := ⟨fbarX_irreducible hS habs⟩
  exact @adjoinVia_intRoots_spec _ _ _ _ _ _ (Level.baseNf f).R (fxCode f C0) (FX f C0) hi hm
    (toPoly_fxCode f C0) (curve_hconst f C0) p hc hp n

lemma curve_ratRoots_spec (p : List (GPoly (GFrac (NFK.NF f)))) (hp : GPoly.toPoly (ML f C0) p ≠ 0)
    (r : ℚ) : r ∈ algRatRoots (xOps (nfOps f)) (fxCode f C0) p ↔
      (GPoly.toPoly (ML f C0) p).eval (r : LC f C0) = 0 :=
  @adjoinVia_ratRoots_spec _ _ _ _ _ _ (Level.baseNf f).R (fxCode f C0) (FX f C0) hi hm
    (toPoly_fxCode f C0) p hp r

lemma curve_cRoots_spec (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (p : List (GPoly (GFrac (NFK.NF f))))
    (hc : ∀ a ∈ p, ((ML f C0).sem a)′ = 0) (hp : GPoly.toPoly (ML f C0) p ≠ 0) :
    (∀ u ∈ algCRoots (xOps (nfOps f)) (fxCode f C0) p, ((ML f C0).sem u)′ = 0 ∧
        (GPoly.toPoly (ML f C0) p).eval ((ML f C0).sem u) = 0) ∧
      ∀ c : LC f C0, c′ = 0 → (GPoly.toPoly (ML f C0) p).eval c = 0 →
        ∃ u ∈ algCRoots (xOps (nfOps f)) (fxCode f C0) p, (ML f C0).sem u = c := by
  have : Fact (Irreducible (FbarX f C0)) := ⟨fbarX_irreducible hS habs⟩
  exact @adjoinVia_cRoots_spec _ _ _ _ _ _ (Level.baseNf f).R (fxCode f C0) (FX f C0) hi hm
    (toPoly_fxCode f C0) (curve_hconst f C0) p hc hp

/-- **The curve's procedures meet their specifications.** -/
noncomputable def curveField (hS : C0.shapeOK = true) (habs : AbsIrr f C0) :
    RischField (LC f C0) (curveOps hS habs) where
  M := ML f C0
  integrate_spec := curveIntegrate_spec hS habs
  prde_spec := by
    have : Fact (FbarX f C0).Monic := ⟨fbarX_monic hS⟩
    have : Fact (Irreducible (FbarX f C0)) := ⟨fbarX_irreducible hS habs⟩
    exact prdeCurve_spec hS habs
  ldrOk := IsEC (LC f C0)
  ldrOk_add _ _ := isEC_add
  ldrOk_csmul c _ hc e := isEC_csmul c hc e
  ldrOk_deriv := isEC_deriv
  ldrOk_logDeriv := isEC_logDeriv
  logDerivRel_spec fc ws hW := ldrCurve_spec hS habs fc ws hW
  intRoots_spec := curve_intRoots_spec hS habs
  ratRoots_spec := curve_ratRoots_spec
  ratNull_spec := curveRatNull_spec
  cRoots_spec p hc hp := by
    dsimp only [curveOps]
    exact curve_cRoots_spec hS habs p hc hp

omit hi hm

/-- **The curve field `L = K(x)(y)` as a level** (`K = ℚ(θ)`, `x′ = 1`, `y` algebraic over
`K(x)` with an absolutely irreducible equation of the supported shape). -/
noncomputable def curveLevel (hS : C0.shapeOK = true) (habs : AbsIrr f C0) : Level :=
  haveI : Fact (Irreducible (FX f C0)) := ⟨fx_irreducible hS habs⟩
  haveI : Fact (FX f C0).Monic := ⟨fx_monic hS⟩
  { α := GPoly (GFrac (NFK.NF f))
    K := LC f C0
    P := curveOps hS habs
    R := curveField hS habs }

end CurveBar

end VerifiedRisch
