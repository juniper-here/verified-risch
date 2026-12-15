import VerifiedRisch.CurveConst
import VerifiedRisch.CurveMinR
import VerifiedRisch.CurveWitK
import VerifiedRisch.LdrBasic

/-!
# The curve field with `γ` adjoined

A curve witness lives over `ℚ(γ) = ℚ[z]/(M)`, with `θ ↦ r(γ)`. Over the curve field
`L = K(x)[y]/(F)`, `γ` has the minimal polynomial `R` of `γ` over `K` (`RL`, irreducible over `L`
by `irreducible_over_L`), and `LR = L[z]/(R)` is a differential field in which:

* `γR : ℚ(γ) → LR`, `γ ↦ z`, lands in the constants and extends `K → LR` along `θ ↦ r(γ)`;
* `curveLR`: the curve, over the constants `ℚ(γ)`, realized by `x, y ∈ L ⊆ LR`. Its
  irreducibility over `ℚ(γ)(x)` comes from `AbsIrr` through an embedding `ℚ(γ) → K̄`.

So RTB's witness can be read in `LR` with the identity embedding of `ℚ(γ)` (`CurveLRValid`).
-/

open Polynomial CPoly Differential

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))
variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

/-- The curve field `L`. -/
abbrev LC : Type := AdjoinRoot (FX f C0)

/-- The `x` of the curve field. -/
noncomputable def xL : LC f C0 := algebraMap (RatFunc (NFK.NF f)) (LC f C0) RatFunc.X

lemma xL_deriv : (xL f C0)′ = 1 := by
  rw [xL, deriv_algebraMap, ratFuncOfDeriv_X, vx_eq, map_one, map_one]

lemma nfL_deriv (c : NFK.NF f) : (algebraMap (NFK.NF f) (LC f C0) c)′ = 0 := by
  have := differentialAlgebra_ratFuncOfDeriv (vx f)
  rw [IsScalarTower.algebraMap_apply (NFK.NF f) (RatFunc (NFK.NF f)), deriv_algebraMap,
    deriv_algebraMap, nf_deriv, map_zero, map_zero]

variable {M : CPoly ℚ} [Fact (Irreducible (toPoly M))] (r : NFC.NF M)

/-- `R` over the curve field. -/
noncomputable def RL : (LC f C0)[X] :=
  (toPoly (CurveR.RK f M r)).map (algebraMap (NFK.NF f) (LC f C0))

omit [Fact (FX f C0).Monic] in
lemma RL_monic : (RL f C0 r).Monic := (CurveR.RK_monic f r).map _

lemma RL_irreducible [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic]
    {hr : aeval r (toPoly f) = 0} : Irreducible (RL f C0 r) :=
  irreducible_over_L f C0 _ (CurveR.RK_monic f r) (CurveR.RK_irreducible hr)

section LR

variable [Fact (Irreducible (RL f C0 r))] [Fact (RL f C0 r).Monic]

/-- **`L` with `γ` adjoined.** -/
abbrev LR : Type := AdjoinRoot (RL f C0 r)

instance : CharZero (LR f C0 r) :=
  charZero_of_injective_algebraMap (algebraMap (LC f C0) (LR f C0 r)).injective

omit [Fact (RL f C0 r).Monic] [Fact (FX f C0).Monic] [Fact (Irreducible (toPoly M))] in
lemma aeval_zR (p : (NFK.NF f)[X]) (hp : toPoly (CurveR.RK f M r) ∣ p) :
    aeval (AdjoinRoot.root (RL f C0 r)) p = 0 := by
  obtain ⟨q, rfl⟩ := hp
  rw [map_mul, ← aeval_map_algebraMap (LC f C0), ← RL, AdjoinRoot.aeval_eq,
    AdjoinRoot.mk_self, zero_mul]

omit [Fact (RL f C0 r).Monic] in
lemma zR_M : aeval (AdjoinRoot.root (RL f C0 r)) (toPoly M) = 0 := by
  have h := aeval_zR f C0 r _ (CurveR.RK_dvd f r).1
  rwa [CurveR.toPoly_Mk, aeval_map_algebraMap] at h

omit [Fact (RL f C0 r).Monic] in
lemma zR_r : aeval (AdjoinRoot.root (RL f C0 r)) (toPoly r.1) =
    algebraMap (NFK.NF f) (LR f C0 r) (CurveR.θK f) := by
  have h := aeval_zR f C0 r _ (CurveR.RK_dvd f r).2
  rwa [CurveR.toPoly_rk, map_sub, aeval_map_algebraMap, aeval_C, sub_eq_zero] at h

/-- **`γ ↦ z`.** -/
noncomputable def γR : NFC.NF M →+* LR f C0 r :=
  (AdjoinRoot.lift (algebraMap ℚ (LR f C0 r)) (AdjoinRoot.root _)
    (by rw [← aeval_def]; exact zR_M f C0 r)).comp (NFC.toARHom M)

omit [Fact (RL f C0 r).Monic] in
lemma γR_gen : γR f C0 r (NFC.gen M) = AdjoinRoot.root _ := by
  rw [γR, RingHom.comp_apply, CurveR.toARHom_gen, AdjoinRoot.lift_root]

omit [Fact (RL f C0 r).Monic] in
lemma γR_apply (c : NFC.NF M) : γR f C0 r c = aeval (AdjoinRoot.root _) (toPoly c.1) := by
  rw [CurveNF.ringHom_apply_gen M _ c, γR_gen]

omit [Fact (RL f C0 r).Monic] in
/-- `γR` extends `K → LR` along `θ ↦ r(γ)`. -/
lemma γR_comp (hr : aeval r (toPoly f) = 0) : (γR f C0 r).comp (CurveNF.embC f M hr) =
    (algebraMap (NFK.NF f) (LR f C0 r)).comp (nfConv f).symm.toRingHom := by
  refine CurveNF.comp_embC f M _ _ hr ?_
  rw [γR_apply, zR_r, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    ← CurveR.nfConv_θK f, RingEquiv.symm_apply_apply]

lemma γR_deriv (c : NFC.NF M) : (γR f C0 r c)′ = 0 := by
  have hk : ∀ q : ℚ, (algebraMap ℚ (LR f C0 r) q)′ = 0 := fun q ↦ by
    rw [eq_ratCast]; exact deriv_ratCast q
  exact deriv_eq_zero_of_isAlgebraic_const hk _
    ((CurveNF.nf_isAlgebraic M c).algHom (γR f C0 r).toRatAlgHom)

end LR

end CurveBar

end VerifiedRisch
