import VerifiedRisch.CurveCert
import VerifiedRisch.NfConv
import RischTragerBronstein.Computable.RatFuncC
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The minimal polynomial over `K` of a witness's constant field

A curve witness lives over `ℚ(γ) = ℚ[z]/(M)` with a root `r(γ)` of `f`, so that `θ ↦ r(γ)` embeds
`K = ℚ(θ)` (`embC`). Over `K`, `γ` has the minimal polynomial `R = gcd_K(M(z), r(z) − θ)`, made
monic (`RK`, computed by Euclid's algorithm over `K`):

* `RK_monic`, `RK_dvd`, `dvd_RK`: `R` is the monic gcd;
* `RK_irreducible`: **`R` is irreducible over `K`**. Its roots `δ` in `K̄` are the images of `γ`
  under the embeddings of `ℚ(γ)` that extend `K → K̄` (`liftM`); the minimal polynomial `p` over
  `K` of one root `γ̄` vanishes at every other, because `p(z)` read in `ℚ(γ)` through `θ ↦ r(γ)`
  is `0` there (it is `0` at `γ̄`). As `R` divides the separable `M`, `R` divides `p`.
-/

open Polynomial CPoly

namespace VerifiedRisch

namespace CurveR

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (M : CPoly ℚ)

/-- `θ` in `K`. -/
def θK : NFK.NF f := NFK.mk f [0, 1]

lemma nfConv_θK : nfConv f (θK f) = NFC.gen f := by
  apply NFC.toAR_injective f
  rw [nfConv_apply, toAR_nfkToNfc, θK, NFK.toAR_mk, NFC.gen, NFC.toAR_mk]

/-- `M(z)` over `K`. -/
def Mk : CPoly (NFK.NF f) := M.map (algebraMap ℚ (NFK.NF f))

/-- `r(z) − θ` over `K`. -/
def rk (r : NFC.NF M) : CPoly (NFK.NF f) := add (r.1.map (algebraMap ℚ (NFK.NF f))) [-θK f]

/-- The gcd. -/
def gK (r : NFC.NF M) : CPoly (NFK.NF f) := trim (egcd (Mk f M) (rk f M r)).1

/-- **`R`, the monic gcd of `M(z)` and `r(z) − θ` over `K`.** -/
def RK (r : NFC.NF M) : CPoly (NFK.NF f) := smul (lead (gK f M r))⁻¹ (gK f M r)

lemma toPoly_Mk : toPoly (Mk f M) = (toPoly M).map (algebraMap ℚ (NFK.NF f)) :=
  CPoly.DegCert.toPoly_mapL _ _

lemma toPoly_rk (r : NFC.NF M) :
    toPoly (rk f M r) = (toPoly r.1).map (algebraMap ℚ (NFK.NF f)) - C (θK f) := by
  rw [rk, toPoly_add, CPoly.DegCert.toPoly_mapL]
  simp [sub_eq_add_neg]

lemma Mk_ne_zero [Fact (Irreducible (toPoly M))] : toPoly (Mk f M) ≠ 0 := by
  rw [toPoly_Mk, Polynomial.map_ne_zero_iff (algebraMap ℚ _).injective]
  exact (Fact.out : Irreducible (toPoly M)).ne_zero

variable {M} (r : NFC.NF M)

section

variable [Fact (Irreducible (toPoly M))]

omit [Fact (Irreducible (toPoly M))] in
lemma toPoly_gK : toPoly (gK f M r) = toPoly (egcd (Mk f M) (rk f M r)).1 := toPoly_trim _

lemma gK_ne_zero : toPoly (gK f M r) ≠ 0 := fun h ↦ Mk_ne_zero f M (by
  rw [toPoly_gK] at h
  have := (egcd_dvd (Mk f M) (rk f M r)).1
  rwa [h, zero_dvd_iff] at this)

omit [Fact (Irreducible (toPoly M))] in
lemma toPoly_RK : toPoly (RK f M r) = C (toPoly (gK f M r)).leadingCoeff⁻¹ * toPoly (gK f M r) := by
  rw [RK, toPoly_smul, gK, RFC.lead_trim_eq, toPoly_trim]

lemma RK_monic : (toPoly (RK f M r)).Monic := by
  rw [toPoly_RK]
  exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀
    (leadingCoeff_ne_zero.mpr (gK_ne_zero f r)))

lemma RK_dvd : toPoly (RK f M r) ∣ toPoly (Mk f M) ∧ toPoly (RK f M r) ∣ toPoly (rk f M r) := by
  have hu : IsUnit (C (toPoly (gK f M r)).leadingCoeff⁻¹) :=
    isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.mpr (gK_ne_zero f r))))
  rw [toPoly_RK, hu.mul_left_dvd, hu.mul_left_dvd, toPoly_gK]
  exact egcd_dvd _ _

omit [Fact (Irreducible (toPoly M))] in
lemma dvd_RK {h : (NFK.NF f)[X]} (h1 : h ∣ toPoly (Mk f M)) (h2 : h ∣ toPoly (rk f M r)) :
    h ∣ toPoly (RK f M r) := by
  rw [toPoly_RK, toPoly_gK]
  exact Dvd.dvd.mul_left (dvd_egcd _ _ h1 h2) _

end

section Irr

variable [Fact (Irreducible (toPoly M))] {r} (hr : aeval r (toPoly f) = 0)

/-- `K̄`. -/
abbrev Kb : Type := AlgebraicClosure (NFK.NF f)

/-- `K → K̄`, read on RTB's model of `K`. -/
noncomputable abbrev ιK : NFC.NF f →+* Kb f :=
  (algebraMap (NFK.NF f) (Kb f)).comp (nfConv f).symm.toRingHom

omit [Fact (Irreducible (toPoly f))] in
lemma toARHom_gen : NFC.toARHom M (NFC.gen M) = AdjoinRoot.root (toPoly M) := by
  show NFC.toAR M (NFC.mk M [0, 1]) = _
  rw [NFC.toAR_mk]; simp [CPoly.toPoly]

omit [Fact (Irreducible (toPoly f))] in
lemma aeval_gen_self : aeval (NFC.gen M) (toPoly M) = 0 := by
  apply NFC.toAR_injective M
  change NFC.toARHom M _ = NFC.toARHom M 0
  rw [map_zero, show NFC.toARHom M (aeval (NFC.gen M) (toPoly M)) =
    (NFC.toARHom M).toRatAlgHom (aeval (NFC.gen M) (toPoly M)) from rfl,
    ← Polynomial.aeval_algHom_apply]
  show aeval (NFC.toARHom M (NFC.gen M)) _ = 0
  rw [toARHom_gen, aeval_def]
  convert AdjoinRoot.eval₂_root (toPoly M) using 2
  exact RingHom.ext_rat _ _

variable {f}

/-- The embedding of `ℚ(γ)` with `γ ↦ δ`. -/
noncomputable def liftM (δ : Kb f) (hδ : aeval δ (toPoly M) = 0) : NFC.NF M →+* Kb f :=
  (AdjoinRoot.lift (algebraMap ℚ (Kb f)) δ (by rwa [aeval_def] at hδ)).comp (NFC.toARHom M)

lemma liftM_gen (δ : Kb f) (hδ : aeval δ (toPoly M) = 0) : liftM δ hδ (NFC.gen M) = δ := by
  rw [liftM, RingHom.comp_apply, toARHom_gen, AdjoinRoot.lift_root]

lemma liftM_comp (δ : Kb f) (hδ : aeval δ (toPoly M) = 0)
    (hδr : aeval δ (toPoly r.1) = algebraMap (NFK.NF f) (Kb f) (θK f)) :
    (liftM δ hδ).comp (CurveNF.embC f M hr) = ιK f := by
  refine CurveNF.comp_embC f M _ _ hr ?_
  rw [CurveNF.ringHom_apply_gen M _ r, liftM_gen, hδr, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ← nfConv_θK f,
    RingEquiv.symm_apply_apply]

/-- The two facts about a root of `R` in `K̄`. -/
lemma root_facts (δ : Kb f) (hδ : aeval δ (toPoly (RK f M r)) = 0) :
    aeval δ (toPoly M) = 0 ∧ aeval δ (toPoly r.1) = algebraMap (NFK.NF f) (Kb f) (θK f) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := RK_dvd f r
  have h1 := congrArg (aeval δ) ha
  have h2 := congrArg (aeval δ) hb
  rw [map_mul, hδ, zero_mul, toPoly_Mk, aeval_map_algebraMap] at h1
  rw [map_mul, hδ, zero_mul, toPoly_rk, map_sub, aeval_map_algebraMap, aeval_C,
    sub_eq_zero] at h2
  exact ⟨h1, h2⟩

include hr in
/-- **Conjugates over `K`**: a polynomial over `K` vanishing at one root of `R` vanishes at all. -/
lemma aeval_root_of_root (δ₁ δ₂ : Kb f) (h₁ : aeval δ₁ (toPoly (RK f M r)) = 0)
    (h₂ : aeval δ₂ (toPoly (RK f M r)) = 0) (p : (NFK.NF f)[X]) (hp : aeval δ₁ p = 0) :
    aeval δ₂ p = 0 := by
  set φ := (CurveNF.embC f M hr).comp (nfConv f).toRingHom
  have key : ∀ δ (h : aeval δ (toPoly (RK f M r)) = 0),
      liftM δ (root_facts δ h).1 ((p.map φ).eval (NFC.gen M)) = aeval δ p := fun δ h ↦ by
    rw [← Polynomial.eval₂_hom, eval₂_map, ← RingHom.comp_assoc,
      liftM_comp hr δ _ (root_facts δ h).2, liftM_gen, aeval_def]
    congr 1
    refine RingHom.ext fun c ↦ ?_
    simp
  have h0 : (p.map φ).eval (NFC.gen M) = 0 :=
    (liftM δ₁ (root_facts δ₁ h₁).1).injective (by rw [key δ₁ h₁, hp, map_zero])
  rw [← key δ₂ h₂, h0, map_zero]

include hr in
/-- `R` has a root in `K̄`. -/
lemma exists_root : ∃ δ : Kb f, aeval δ (toPoly (RK f M r)) = 0 := by
  obtain ⟨ι, hι⟩ := CurveNF.exists_lift_comp f M (ιK f) hr
  refine ⟨ι (NFC.gen M), ?_⟩
  have hM : aeval (ι (NFC.gen M)) (toPoly M) = 0 := by
    show aeval (ι.toRatAlgHom (NFC.gen M)) (toPoly M) = 0
    rw [Polynomial.aeval_algHom_apply, aeval_gen_self, map_zero]
  have hr' : aeval (ι (NFC.gen M)) (toPoly r.1) = algebraMap (NFK.NF f) (Kb f) (θK f) := by
    rw [← CurveNF.ringHom_apply_gen M ι r, ← CurveNF.embC_gen f M hr, ← RingHom.comp_apply, hι,
      RingHom.comp_apply, ← nfConv_θK f]
    simp
  have hbez := egcd_spec (Mk f M) (rk f M r)
  have hg := congrArg (aeval (ι (NFC.gen M))) hbez
  rw [map_add, map_mul, map_mul, toPoly_Mk, aeval_map_algebraMap, hM, toPoly_rk, map_sub,
    aeval_map_algebraMap, aeval_C, hr', sub_self, mul_zero, mul_zero, add_zero] at hg
  rw [toPoly_RK, map_mul, toPoly_gK, ← hg, mul_zero]

include hr in
/-- **`R` is irreducible over `K`.** -/
theorem RK_irreducible : Irreducible (toPoly (RK f M r)) := by
  obtain ⟨δ₀, h₀⟩ := exists_root hr
  have hint : IsIntegral (NFK.NF f) δ₀ := Algebra.IsIntegral.isIntegral δ₀
  set p := minpoly (NFK.NF f) δ₀
  have hpR : p ∣ toPoly (RK f M r) := minpoly.dvd _ _ h₀
  have hRm := RK_monic f r
  have hsep : (toPoly (RK f M r)).Separable :=
    ((Fact.out : Irreducible (toPoly M)).separable.map (f := algebraMap ℚ (NFK.NF f))).of_dvd
      (by rw [← toPoly_Mk]; exact (RK_dvd f r).1)
  have hRp : toPoly (RK f M r) ∣ p := by
    rw [← Polynomial.map_dvd_map (algebraMap (NFK.NF f) (Kb f))
      (algebraMap (NFK.NF f) (Kb f)).injective hRm]
    rw [IsAlgClosed.dvd_iff_roots_le_roots (hRm.map _).ne_zero
      ((minpoly.monic hint).map _).ne_zero, Multiset.le_iff_subset (nodup_roots (hsep.map))]
    intro δ hδ
    rw [mem_roots (hRm.map _).ne_zero, IsRoot, eval_map, ← aeval_def] at hδ
    rw [mem_roots ((minpoly.monic hint).map _).ne_zero, IsRoot, eval_map, ← aeval_def]
    exact aeval_root_of_root hr δ₀ δ h₀ hδ p (minpoly.aeval _ _)
  have he := eq_of_monic_of_associated hRm (minpoly.monic hint) (associated_of_dvd_dvd hRp hpR)
  rw [he]
  exact minpoly.irreducible hint

end Irr

end CurveR

end VerifiedRisch
