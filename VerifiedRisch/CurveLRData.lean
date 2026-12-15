import VerifiedRisch.CurveLR

/-!
# The curve over `ℚ(γ)`, realized in `LR`

`curveLR`: RTB's `CurveData` for the curve with constants `ℚ(γ)` (acting on `LR` through `γR`),
`x, y` those of the curve field, and `F` the curve with `θ ↦ r(γ)`. With `x′ = 1` and the
constants `ℚ(γ)` (`γR_deriv`), RTB's witness theorems apply in `LR`.
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))
variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]
variable {M : CPoly ℚ} [Fact (Irreducible (toPoly M))] (r : NFC.NF M)
variable [Fact (Irreducible (RL f C0 r))] [Fact (RL f C0 r).Monic]

/-- `ℚ(γ)` acting on `LR` through `γ ↦ z`. -/
@[instance_reducible]
noncomputable def γAlg : Algebra (NFC.NF M) (LR f C0 r) := (γR f C0 r).toAlgebra

/-- The constants `ℚ(γ)` (trivial derivation). -/
@[instance_reducible]
def nfMDiff : Differential (NFC.NF M) := ⟨0⟩

attribute [local instance] γAlg nfMDiff

lemma nfM_deriv (c : NFC.NF M) : c′ = 0 := rfl

noncomputable instance : DifferentialAlgebra (NFC.NF M) (LR f C0 r) :=
  ⟨fun c ↦ by
    change (γR f C0 r c)′ = γR f C0 r 0
    rw [γR_deriv, map_zero]⟩

/-- `x` and `y` in `LR`. -/
noncomputable def xR : LR f C0 r := algebraMap (LC f C0) (LR f C0 r) (xL f C0)
noncomputable def yR : LR f C0 r := algebraMap (LC f C0) (LR f C0 r) (AdjoinRoot.root (FX f C0))

lemma xR_deriv : (xR f C0 r)′ = 1 := by
  rw [xR, deriv_algebraMap, xL_deriv, map_one]

variable {r} (hr : aeval r (toPoly f) = 0)

/-- The curve over `ℚ(γ)`. -/
noncomputable def FR : (NFC.NF M)[X][X] := (Sup.toB C0.Fc).map (mapRingHom (CurveNF.embC f M hr))

/-- Coefficientwise, `(aeval x) ∘ embC` is `K(x) → LR`. -/
lemma aeval_xR_embC : (aeval (xR f C0 r)).toRingHom.comp (mapRingHom (CurveNF.embC f M hr)) =
    (algebraMap (RatFunc (NFK.NF f)) (LR f C0 r)).comp ((algebraMap (NFK.NF f)[X]
      (RatFunc (NFK.NF f))).comp (mapRingHom (nfConv f).symm.toRingHom)) := by
  refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
  · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C]
    change γR f C0 r _ = _
    rw [← RingHom.comp_apply, γR_comp f C0 r hr, RingHom.comp_apply, RatFunc.algebraMap_C,
      IsScalarTower.algebraMap_apply (NFK.NF f) (RatFunc (NFK.NF f)) (LR f C0 r),
      RatFunc.algebraMap_eq_C]
  · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X, RatFunc.algebraMap_X, xR, xL]
    exact (IsScalarTower.algebraMap_apply _ _ _ _).symm

lemma FR_root : ((FR f C0 hr).map (aeval (xR f C0 r)).toRingHom).eval (yR f C0 r) = 0 := by
  rw [FR, Polynomial.map_map, aeval_xR_embC f C0 hr, ← Polynomial.map_map, ← FX, yR,
    IsScalarTower.algebraMap_eq (RatFunc (NFK.NF f)) (LC f C0) (LR f C0 r), ← Polynomial.map_map,
    eval_map, eval₂_hom, eval_map, ← aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

lemma FR_monic (hS : C0.shapeOK = true) : (FR f C0 hr).Monic :=
  (CurveNF.shapeFacts C0 hS).2.1.1.map _

/-- **The curve stays irreducible over `ℚ(γ)`**, through an embedding `ℚ(γ) → K̄`. -/
lemma FR_irreducible (hS : C0.shapeOK = true) (habs : AbsIrr f C0) :
    Irreducible (FR f C0 hr) := by
  obtain ⟨j, hj⟩ := CurveNF.exists_lift_comp f M (ιb f) hr
  refine (FR_monic f C0 hr hS).irreducible_of_irreducible_map (mapRingHom j) _ ?_
  rw [FR, Polynomial.map_map, mapRingHom_comp, hj]
  exact habs

lemma xR_transcendental : Transcendental (NFC.NF M) (xR f C0 r) :=
  Differential.transcendental_of_deriv_ne_zero (nfM_deriv (M := M))
    (by rw [xR_deriv]; exact one_ne_zero)

/-- **The curve over `ℚ(γ)`, realized in `LR`.** -/
noncomputable def curveLR (hS : C0.shapeOK = true) (habs : AbsIrr f C0) :
    Curves.CurveData (NFC.NF M) (LR f C0 r) where
  x := xR f C0 r
  y := yR f C0 r
  F := FR f C0 hr
  htr := xR_transcendental f C0
  monic := FR_monic f C0 hr hS
  irr := curve_irr' _ _ (xR_transcendental f C0) _ (FR_monic f C0 hr hS)
    (FR_irreducible f C0 hr hS habs) (FR_root f C0 hr)
  root := FR_root f C0 hr

end CurveBar

end VerifiedRisch
