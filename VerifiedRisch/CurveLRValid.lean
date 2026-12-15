import VerifiedRisch.CurveLRData

/-!
# RTB's witness, read in `LR`

`CurveWK.valid_at` is `CurveWK.valid` with the embedding of `ℚ(γ)` given (no algebraically closed
constants needed). In `LR`, with the identity embedding of `ℚ(γ)`, it gives the witness identity
for the integrand `a` itself (`witness_LR`): `a = v′ + Σⱼ cⱼ uⱼ′/uⱼ`, directly or after RTB's
Möbius change of variables.
-/

open Polynomial CPoly Differential Curves EllQuad.QCoords IntermediateField

set_option linter.unusedSectionVars false

namespace CurveNF

open Sup NFC

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

section ValidAt

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`CurveWK.valid` with the embedding `ι` of `ℚ(γ)` given.** -/
theorem CurveWK.valid_at (hC : ∀ c : Kc, c′ = 0) (S : CurveData Kc E) (hx : S.x′ = 1)
    (P0 : CurveProb (NF f)) (ιc : NF f →+* Kc) (hSF : S.F = (toB P0.Fc).map (mapRingHom ιc))
    (V : CurveWK)
    (hM : Fact (Irreducible (toPoly V.W.M.1))) (hr : aeval V.r (toPoly f) = 0)
    (hsrc : V.Src f P0) (ι : NFC.NF V.W.M.1 →+* Kc) (hι : ι.comp (embC f V.W.M.1 hr) = ιc) :
    (V.W.mob = none → S.fE P0 ιc = S.fE V.W.P ι ∧ V.W.w.Valid S V.W.P ι) ∧
      ∀ e k₀ DA k', V.W.mob = some (e, k₀, DA, k') →
        ∃ S' : CurveData Kc E, S'.x = 1 / (S.x - algebraMap Kc E (ι e)) ∧
          S'.y = S.y * S'.x ^ k₀ ∧
          (S.fE P0 ιc : E) = (S'.vvE V.W.P ι V.W.w.cs : E)′ +
            (if V.W.w.logs then ∑ j : Fin (dim (NFC.NF V.W.M.1)),
              algebraMap Kc E (CurveData.cj ι V.W.w.ws j) *
                ((S'.uE ι (CurveProb.witAt V.W.w.ws j) : E)′ /
                  (S'.uE ι (CurveProb.witAt V.W.w.ws j) : E))
              else 0) ∧
          (V.W.w.logs = true → ∀ j, (S'.uE ι (CurveProb.witAt V.W.w.ws j) : E) ≠ 0) := by
  obtain ⟨hr', hdir, hmobC, ws, hw⟩ := hsrc
  have hSF' : ∀ pts inf, S.F = (toB (P0.baseChange (embC f V.W.M.1 hr) P0.k pts inf).Fc).map
      (mapRingHom ι) := fun pts inf ↦ by
    rw [hSF, CurveProb.baseChange, toB_mapL, Polynomial.map_map, mapRingHom_comp, hι]
  refine ⟨fun hmob ↦ ?_, fun e k₀ DA k' hmob ↦ ?_⟩
  · obtain ⟨pts, inf, hP⟩ := hdir hmob
    refine ⟨by rw [hP, S.fE_baseChange, hι], ?_⟩
    have h := hSF' pts inf
    rw [← hP] at h
    exact CurveProb.decideLogW_valid S hC hx V.W.P ι h ws V.W.w hw
  · obtain ⟨S', h1, h2, h3, h4⟩ := mobW_valid hC S hx _ V.W.P ι (hSF' [] ⟨1, [], 0⟩) e k₀ DA
      (hmobC e k₀ DA k' hmob) ws V.W.w hw
    refine ⟨S', h1, h2, ?_, h4⟩
    rw [← h3, S.fE_baseChange, hι]

end ValidAt

end CurveNF

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))
variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]
variable {M : CPoly ℚ} [Fact (Irreducible (toPoly M))] {r : NFC.NF M}
variable [Fact (Irreducible (RL f C0 r))] [Fact (RL f C0 r).Monic]

attribute [local instance] γAlg nfMDiff

/-- **The integrand on the curve, in `LR`**: RTB's `A(x, y)/D(x)` of `probOf C0 a`. -/
lemma fE_LR (hr : aeval r (toPoly f) = 0) (hS : C0.shapeOK = true) (habs : AbsIrr f C0)
    (a : GPoly (GFrac (NFK.NF f))) :
    ((curveLR f C0 hr hS habs).fE (probOf f C0 a) (CurveNF.embC f M hr) : LR f C0 r) =
      algebraMap (LC f C0) (LR f C0 r)
        (AdjoinRoot.mk _ (CPoly.toPoly (a.map (GFrac.sem (nfRischField f).M)))) := by
  refine (psi_sem_probOf f (curveLR f C0 hr hS habs) (CurveNF.embC f M hr) C0 (FX f C0)
    (algebraMap (LC f C0) (LR f C0 r)) (fun c ↦ ?_) ?_ rfl a).symm
  · change _ = ((γR f C0 r).comp (CurveNF.embC f M hr)) (nfConv f c)
    rw [γR_comp f C0 r hr]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
    rw [← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  · rw [← AdjoinRoot.algebraMap_eq]; rfl

/-- **The witness identity in `LR`**, with the identity embedding of `ℚ(γ)`: the integrand `a`
is `v′ + Σⱼ cⱼ uⱼ′/uⱼ` on the curve over `LR`, directly or after RTB's Möbius change of
variables. -/
theorem witness_LR (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f)))
    (V : CurveNF.CurveWK) [hM : Fact (Irreducible (toPoly V.W.M.1))]
    [Fact (Irreducible (RL f C0 V.r))] [Fact (RL f C0 V.r).Monic]
    (hr : aeval V.r (toPoly f) = 0) (hsrc : V.Src f (probOf f C0 a)) :
    let S := curveLR f C0 hr hS habs
    let F : LR f C0 V.r := algebraMap (LC f C0) (LR f C0 V.r)
      (AdjoinRoot.mk _ (CPoly.toPoly (a.map (GFrac.sem (nfRischField f).M))))
    (V.W.mob = none → F = S.fE V.W.P (RingHom.id _) ∧ V.W.w.Valid S V.W.P (RingHom.id _)) ∧
      ∀ e k₀ DA k', V.W.mob = some (e, k₀, DA, k') →
        ∃ S' : CurveData (NFC.NF V.W.M.1) (LR f C0 V.r),
          S'.x = 1 / (S.x - algebraMap _ (LR f C0 V.r) e) ∧ S'.y = S.y * S'.x ^ k₀ ∧
          F = (S'.vvE V.W.P (RingHom.id _) V.W.w.cs : LR f C0 V.r)′ +
            (if V.W.w.logs then ∑ j : Fin (dim (NFC.NF V.W.M.1)),
              algebraMap _ (LR f C0 V.r) (CurveData.cj (RingHom.id _) V.W.w.ws j) *
                ((S'.uE (RingHom.id _) (CurveProb.witAt V.W.w.ws j) : LR f C0 V.r)′ /
                  (S'.uE (RingHom.id _) (CurveProb.witAt V.W.w.ws j) : LR f C0 V.r))
              else 0) ∧
          (V.W.w.logs = true →
            ∀ j, (S'.uE (RingHom.id _) (CurveProb.witAt V.W.w.ws j) : LR f C0 V.r) ≠ 0) := by
  intro S F
  have hF : (S.fE (probOf f C0 a) (CurveNF.embC f V.W.M.1 hr) : LR f C0 V.r) = F :=
    fE_LR f C0 hr hS habs a
  have h := CurveNF.CurveWK.valid_at f nfM_deriv S (xR_deriv f C0 V.r) (probOf f C0 a)
    (CurveNF.embC f V.W.M.1 hr) rfl V hM hr hsrc (RingHom.id _) (RingHom.id_comp _)
  simp only [RingHom.id_apply] at h
  refine ⟨fun h0 ↦ ⟨?_, (h.1 h0).2⟩, ?_⟩
  · rw [← hF, (h.1 h0).1]
  · rw [hF] at h
    exact h.2

end CurveBar

end VerifiedRisch

