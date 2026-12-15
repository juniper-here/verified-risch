import VerifiedRisch.RdeCodes
import VerifiedRisch.RdeCombine

/-!
# The curve over `K̄` for the Risch equation: facts

* `ψbar_c`, `ψbar_x`, `ψbar_y`: `ψbar` sends constants, `x` and `y` to those of `curveBar`;
* `ψbar_sem`: `ψbar` sends the integrand of a code to RTB's `A(x, y)/D(x)` of its problem;
* `discR_bar`: the discriminant of `curveBar` is the image of the computed one of `C0`;
* `tp_denCode`: the ansatz denominator, as a polynomial.
-/

open Polynomial CPoly Differential IntermediateField Curves

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}

lemma ιb_nfConv (c : NFK.NF f) : ιb f (nfConv f c) = algebraMap (NFK.NF f) (Kbar f) c := by
  rw [ιb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]

lemma algebraMap_nfcToNfk (c : NFC.NF f) :
    algebraMap (NFK.NF f) (Kbar f) (nfcToNfk f c) = ιb f c := by
  rw [nfcToNfk_eq, ← ιb_nfConv, RingEquiv.apply_symm_apply]

lemma algebraMap_comp_nfc :
    (algebraMap (NFK.NF f) (Kbar f)).comp (nfConv f).symm.toRingHom = ιb f :=
  RingHom.ext fun c ↦ algebraMap_nfcToNfk c

/-- A polynomial over `NFC` mapped to `NFK` and then to `K̄`. -/
lemma toPoly_map_nfc_bar (q : CPoly (NFC.NF f)) :
    (CPoly.toPoly (q.map (nfcToNfk f))).map (algebraMap (NFK.NF f) (Kbar f)) =
      (CPoly.toPoly q).map (ιb f) := by
  rw [toPoly_map_nfc, Polynomial.map_map, algebraMap_comp_nfc]

variable (hS : C0.shapeOK = true) (habs : AbsIrr f C0)
  [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic]

attribute [local instance] ρAlg

/-- **The discriminant of the curve over `K̄`** is the image of `C0`'s computed one. -/
lemma discR_bar : (curveBar hS habs).discR = (CPoly.toPoly (discRC C0.Fc C0.n C0.k)).map (ιb f) := by
  obtain ⟨-, ⟨hmon, hn, hk⟩, -⟩ := CurveNF.shapeFacts C0 hS
  rw [toPoly_discRC C0.Fc C0.n C0.k hmon hn hk]
  have hF : (curveBar hS habs).F = (Sup.toB C0.Fc).map (mapRingHom (ιb f)) := rfl
  have hnF : (curveBar hS habs).F.natDegree = C0.n := by
    rw [hF, hmon.natDegree_map, hn]
  rw [CurveData.discR, hnF, hF, derivative_map, resultant_map_map]
  rfl

lemma natDegree_F_bar : (curveBar hS habs).F.natDegree = C0.n := by
  obtain ⟨-, ⟨hmon, hn, -⟩, -⟩ := CurveNF.shapeFacts C0 hS
  change ((Sup.toB C0.Fc).map (mapRingHom (ιb f))).natDegree = C0.n
  rw [hmon.natDegree_map, hn]

lemma coeff_F_bar (i : ℕ) : ((curveBar hS habs).F.coeff i).natDegree ≤ C0.k := by
  obtain ⟨-, ⟨-, -, hk⟩, -⟩ := CurveNF.shapeFacts C0 hS
  change (((Sup.toB C0.Fc).map (mapRingHom (ιb f))).coeff i).natDegree ≤ C0.k
  rw [coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective (ιb f).injective]
  exact hk i

variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

lemma ψbar_c (c : NFK.NF f) : (ψbar f C0).toRingHom
      (AdjoinRoot.of _ (algebraMap (NFK.NF f) (RatFunc (NFK.NF f)) c)) =
      algebraMap (Kbar f) (Ebar f C0) (ιb f (nfConv f c)) := by
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψbar_of, ratFuncMap_C, ebar_algebraMap,
    ← AdjoinRoot.algebraMap_eq, ιb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]

lemma ψbar_x : (ψbar f C0).toRingHom (AdjoinRoot.of _ RatFunc.X) = (curveBar hS habs).x := by
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψbar_of, ratFuncMap_X]; rfl

lemma ψbar_y : (ψbar f C0).toRingHom (AdjoinRoot.root _) = (curveBar hS habs).y := by
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψbar_root]; rfl

/-- **The integrand of a code, over `K̄`.** -/
lemma ψbar_sem (a : GPoly (GFrac (NFK.NF f))) :
    ψbar f C0 ((ML f C0).sem a) = ((curveBar hS habs).fE (probOf f C0 a) (ιb f) : Ebar f C0) := by
  rw [ML_sem, toPoly_MX]
  exact psi_sem_probOf f (curveBar hS habs) (ιb f) C0 (FX f C0) (ψbar f C0).toRingHom (ψbar_c (C0 := C0))
    (ψbar_x hS habs) (ψbar_y hS habs) a

lemma ψbar_const (c : NFK.NF f) :
    ψbar f C0 (algebraMap (NFK.NF f) (LC f C0) c) =
      algebraMap (Kbar f) (Ebar f C0) (algebraMap (NFK.NF f) (Kbar f) c) := by
  rw [IsScalarTower.algebraMap_apply (NFK.NF f) (RatFunc (NFK.NF f)) (LC f C0),
    AdjoinRoot.algebraMap_eq, ← ιb_nfConv]
  exact ψbar_c c

end CurveBar

end VerifiedRisch
