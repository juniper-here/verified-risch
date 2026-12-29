import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Subfields of finitely generated fields

An intermediate field of a finitely generated field extension `F / k` is finitely generated (`essFiniteType_of_tower`). So an increasing chain of
intermediate fields stops (`wellFoundedGT_intermediateField`). A tower that is built again over a larger field of constants, whenever a constant is
missing, uses this: all constants lie in the field that the functions generate.

The point is that an algebraic extension `M / K` inside `F` is finite (`finite_of_isAlgebraic_of_essFiniteType`): a transcendence basis `B` of `F / K` stays
algebraically independent over `M`, so `[M : K] ≤ [F : K(B)]`.
-/

open IntermediateField Algebra
open scoped IntermediateField.algebraAdjoinAdjoin

namespace VerifiedRisch

/-- Elements that are linearly independent over `K` stay so over `K(b)`, for `b` algebraically independent over a field that contains them. -/
lemma linearIndependent_adjoin {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra M F] [Algebra K F] [IsScalarTower K M F]
    {s : Set F} (hs : AlgebraicIndependent M ((↑) : s → F)) {ι : Type*} {v : ι → M} (hv : LinearIndependent K v) :
    LinearIndependent (IntermediateField.adjoin K s) fun i ↦ algebraMap M F (v i) := by
  have _ : IsFractionRing (Algebra.adjoin K s) (IntermediateField.adjoin K s) := inferInstance
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin K s) (IntermediateField.adjoin K s), linearIndependent_iff']
  intro t g hg i hi
  have hp : ∀ i, ∃ p : MvPolynomial s K, MvPolynomial.aeval ((↑) : s → F) p = (g i : F) := fun i ↦ by
    exact (Algebra.adjoin_eq_range K s).le (g i).2
  choose p hp using hp
  have h0 : MvPolynomial.aeval ((↑) : s → F) (∑ i ∈ t, MvPolynomial.C (v i) * MvPolynomial.map (algebraMap K M) (p i)) = 0 := by
    rw [map_sum, ← hg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_map_algebraMap, hp, mul_comm]
    rfl
  have h1 := (injective_iff_map_eq_zero _).1 hs _ h0
  have h2 : p i = 0 := by
    ext m
    have h3 := congrArg (fun q ↦ q.coeff m) h1
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h3
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    refine linearIndependent_iff'.1 hv t (fun i ↦ (p i).coeff m) ?_ i hi
    rw [← h3]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, mul_comm]
  exact Subtype.ext (by rw [← hp, h2, map_zero]; rfl)

/-- **An algebraic extension inside a finitely generated one is finite.** -/
theorem finite_of_isAlgebraic_of_essFiniteType (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M] [Algebra M F] [Algebra K F]
    [IsScalarTower K M F] [Algebra.IsAlgebraic K M] [EssFiniteType K F] : Module.Finite K M := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K F
  have hs' : AlgebraicIndependent M ((↑) : s → F) := AlgebraicIndependent.extendScalars M hs.1
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K s) F := by
    have := hs.isAlgebraic_field
    rwa [Subtype.range_coe] at this
  have hess : EssFiniteType (IntermediateField.adjoin K s) F := EssFiniteType.of_comp K _ F
  have hfin : Module.Finite (IntermediateField.adjoin K s) F := by
    obtain ⟨t, ht⟩ := (IntermediateField.fg_top (IntermediateField.adjoin K s) F)
    have := IntermediateField.finiteDimensional_adjoin (K := IntermediateField.adjoin K s) (S := (t : Set F)) fun x _ ↦ Algebra.IsIntegral.isIntegral x
    rw [ht] at this
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := IntermediateField.adjoin K s) (E := F)).toLinearEquiv
  refine Module.rank_lt_aleph0_iff.1 ((rank_le (n := Module.finrank (IntermediateField.adjoin K s) F) fun t ht ↦ ?_).trans_lt Cardinal.natCast_lt_aleph0)
  simpa using (linearIndependent_adjoin hs' ht).fintype_card_le_finrank

/-- **An intermediate field of a finitely generated extension is finitely generated.** -/
theorem essFiniteType_of_tower (k M F : Type*) [Field k] [Field M] [Field F] [Algebra k M] [Algebra M F] [Algebra k F]
    [IsScalarTower k M F] [EssFiniteType k F] : EssFiniteType k M := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k M
  have hfin : s.Finite := by
    have h1 : AlgebraicIndependent k fun x : s ↦ algebraMap M F x := hs.1.map' (f := IsScalarTower.toAlgHom k M F) (algebraMap M F).injective
    exact Cardinal.lt_aleph0_iff_set_finite.1 (Cardinal.lift_lt_aleph0.1 (h1.lift_cardinalMk_le_trdeg.trans_lt (Cardinal.lift_lt_aleph0.2 (trdeg_lt_aleph0 k F))))
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k s) M := by
    have := hs.isAlgebraic_field
    rwa [Subtype.range_coe] at this
  have h1 : EssFiniteType k (IntermediateField.adjoin k s) := essFiniteType_iff.2 (fg_adjoin_of_finite hfin)
  have h2 : EssFiniteType (IntermediateField.adjoin k s) F := EssFiniteType.of_comp k _ F
  have h3 := finite_of_isAlgebraic_of_essFiniteType (IntermediateField.adjoin k s) M F
  exact EssFiniteType.comp k (IntermediateField.adjoin k s) M

/-- **Increasing chains of intermediate fields of a finitely generated extension stop.** -/
theorem wellFoundedGT_intermediateField (k F : Type*) [Field k] [Field F] [Algebra k F] [EssFiniteType k F] :
    WellFoundedGT (IntermediateField k F) :=
  IsSupFiniteCompact.wellFoundedGT <| isSupFiniteCompact_iff_all_elements_compact.2 fun M ↦ by
    obtain ⟨t, ht⟩ := essFiniteType_iff.1 (essFiniteType_of_tower k M F)
    exact ht ▸ adjoin_finset_isCompactElement t

end VerifiedRisch
