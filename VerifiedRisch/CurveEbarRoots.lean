import VerifiedRisch.CurveHolds
import VerifiedRisch.RdeBarFacts

/-!
# The roots of `R` in the curve over `K̄`

`ψbar : L → Ebar` as a differential algebra (`ψAlg`, `ψDiffAlg`). The polynomial `R` (the minimal
polynomial over `K` of a witness's generator `γ`) splits in `Ebar` (`card_roots_RL_ebar`), and each of
its roots there is the image of a root in `K̄` of `γ`'s minimal polynomial `M` over `ℚ`
(`root_RL_ebar`).
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))
  [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] [Fact (Irreducible (FbarX f C0))]
  [Fact (FbarX f C0).Monic]

attribute [local instance] ρAlg

/-- `L → Ebar` (`ψbar`) as an algebra. -/
@[instance_reducible]
noncomputable def ψAlg : Algebra (LC f C0) (Ebar f C0) := (ψbar f C0).toRingHom.toAlgebra

attribute [local instance] ψAlg

lemma ψAlg_apply (a : LC f C0) : algebraMap (LC f C0) (Ebar f C0) a = ψbar f C0 a := rfl

/-- `ψbar` commutes with the derivations. -/
noncomputable instance ψDiffAlg : DifferentialAlgebra (LC f C0) (Ebar f C0) :=
  ⟨fun a ↦ (ψbar_deriv f C0 a).symm⟩

variable {M : CPoly ℚ} [Fact (Irreducible (toPoly M))] (r : NFC.NF M)

lemma ψ_comp_const : (algebraMap (LC f C0) (Ebar f C0)).comp (algebraMap (NFK.NF f) (LC f C0)) =
    (algebraMap (Kbar f) (Ebar f C0)).comp (algebraMap (NFK.NF f) (Kbar f)) :=
  RingHom.ext fun c ↦ ψbar_const c

lemma RL_map_ebar : (RL f C0 r).map (algebraMap (LC f C0) (Ebar f C0)) =
    ((toPoly (CurveR.RK f M r)).map (algebraMap (NFK.NF f) (Kbar f))).map
      (algebraMap (Kbar f) (Ebar f C0)) := by
  rw [RL, Polynomial.map_map, ψ_comp_const, Polynomial.map_map]

/-- **`R` splits in `Ebar`.** -/
lemma card_roots_RL_ebar : Multiset.card ((RL f C0 r).map (algebraMap (LC f C0) (Ebar f C0))).roots =
    (RL f C0 r).natDegree := by
  rw [RL_map_ebar, splits_iff_card_roots.1 ((IsAlgClosed.splits _).map _), RL,
    ((CurveR.RK_monic f r).map _).natDegree_map, (CurveR.RK_monic f r).natDegree_map,
    (CurveR.RK_monic f r).natDegree_map]

variable [Fact (Irreducible (RL f C0 r))] [Fact (RL f C0 r).Monic]

/-- **The roots of `R` in `Ebar` are roots of `M` in `K̄`.** -/
lemma root_RL_ebar (δ : Ebar f C0) (hδ : δ ∈ ((RL f C0 r).map (algebraMap (LC f C0) (Ebar f C0))).roots) :
    ∃ δ' : Kbar f, algebraMap (Kbar f) (Ebar f C0) δ' = δ ∧ aeval δ' (toPoly M) = 0 := by
  have hM : aeval δ (toPoly M) = 0 := by
    have h := zR_M f C0 r
    have e := Polynomial.aeval_algHom_apply
      (ConjSum.σ (RL f C0 r) δ hδ).toRingHom.toRatAlgHom (AdjoinRoot.root _) (toPoly M)
    have e2 : (ConjSum.σ (RL f C0 r) δ hδ).toRingHom.toRatAlgHom (AdjoinRoot.root _) = δ := by
      show ConjSum.σ (RL f C0 r) δ hδ (AdjoinRoot.root _) = δ
      rw [ConjSum.σ, AdjoinRoot.liftAlgHom_root]
    rw [e2, h, map_zero] at e
    exact e
  have hM0 : toPoly M ≠ 0 := (Fact.out : Irreducible (toPoly M)).ne_zero
  have halg : IsAlgebraic ℚ δ := ⟨toPoly M, hM0, hM⟩
  have hint : IsIntegral (Kbar f) δ := (halg.tower_top (Kbar f)).isIntegral
  obtain ⟨δ', hδ'⟩ := minpoly.mem_range_of_degree_eq_one (Kbar f) δ
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hint))
  refine ⟨δ', hδ', (algebraMap (Kbar f) (Ebar f C0)).injective ?_⟩
  rw [map_zero, ← aeval_algebraMap_apply, hδ', hM]

end CurveBar

end VerifiedRisch
