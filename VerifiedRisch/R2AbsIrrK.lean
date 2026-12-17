import VerifiedRisch.R2AbsIrr
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-!
# Absolute irreducibility over an algebraic extension of the constants (N2)

`irreducible_map_of_constants`: `K` algebraically closed in `F[X]/(p)` (every integral element is
a constant), `K'` algebraic over `K` (characteristic `0`), `E` generated over `F` by `K'`: the
monic irreducible `p` stays irreducible over `E`. A finite set of `K'` lies in `K⟮β⟯`
(`exists_primitive_of_finset`), and `minpoly K β` stays irreducible over `F[X]/(p)`
(`irreducible_map_of_algClosedIn`), so `irreducible_map_of_adjoin` applies.

`irreducible_map_ratFunc`: the case `F = K(t)`, `E = K'(t)` (`ratMap`). With `constDim_one` (W3)
this gives the hypothesis on `K(t)[X]/(p)`.
-/

open Polynomial IntermediateField Module

namespace VerifiedRisch

/-- A finite set of elements of an algebraic extension of a field of characteristic `0` lies in a
simple subextension. -/
lemma exists_primitive_of_finset {K K' : Type*} [Field K] [Field K'] [CharZero K] [Algebra K K']
    [Algebra.IsAlgebraic K K'] (T : Finset K') : ∃ β : K', ∀ x ∈ T, x ∈ K⟮β⟯ := by
  classical
  have : Algebra.IsSeparable K K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a T ha ih =>
    obtain ⟨β, hβ⟩ := ih
    obtain ⟨γ, hγ⟩ := Field.primitive_element_inf_aux K β a
    refine ⟨γ, fun x hx ↦ ?_⟩
    rw [← hγ]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact IntermediateField.subset_adjoin K _ (by simp)
    · exact (IntermediateField.adjoin.mono K _ _ (by simp)) (hβ x hx)


variable {K F E K' : Type*} [Field K] [Field F] [Field E] [Field K'] [CharZero K]
  [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
  [Algebra K K'] [Algebra K' E] [IsScalarTower K K' E]

set_option maxHeartbeats 1600000 in
/-- **Irreducibility over the extended constants.** `K` algebraically closed in `F[X]/(p)`, `K'`
algebraic over `K`, `E` generated over `F` by `K'`: a monic irreducible `p` over `F` stays
irreducible over `E`. -/
theorem irreducible_map_of_constants [Algebra.IsAlgebraic K K'] {p : F[X]} (hm : p.Monic)
    (hp : Irreducible p)
    (hgen : ∀ x : E, x ∈ IntermediateField.adjoin F (Set.range (algebraMap K' E)))
    (hc : ∀ x : AdjoinRoot p, IsIntegral K x → x ∈ Set.range (algebraMap K (AdjoinRoot p))) :
    Irreducible (p.map (algebraMap F E)) := by
  classical
  have : Fact (Irreducible p) := ⟨hp⟩
  refine irreducible_map_of_adjoin hm hp fun s ↦ ?_
  have hS : ∀ x ∈ s, ∃ T : Finset E, (T : Set E) ⊆ Set.range (algebraMap K' E) ∧
      x ∈ IntermediateField.adjoin F (T : Set E) := fun x _ ↦
    IntermediateField.exists_finset_of_mem_adjoin (hgen x)
  choose! Tf hTf1 hTf2 using hS
  set T : Finset E := s.biUnion Tf with hT
  have hTr : ∀ y ∈ T, ∃ t : K', algebraMap K' E t = y := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp hy
    exact hTf1 x hx hyx
  choose! g hg using hTr
  obtain ⟨β, hβ⟩ := exists_primitive_of_finset (K := K) (T.attach.image fun y ↦ g y.1)
  set α : E := algebraMap K' E β with hα
  have hβi : IsIntegral K β := Algebra.IsIntegral.isIntegral β
  have hαK : IsIntegral K α := hβi.map (IsScalarTower.toAlgHom K K' E)
  have hmem : ∀ t ∈ K⟮β⟯, algebraMap K' E t ∈ IntermediateField.adjoin F {α} := by
    intro t ht
    have hle : K⟮β⟯ ≤ ((IntermediateField.adjoin F {α}).restrictScalars K).comap
        (IsScalarTower.toAlgHom K K' E) := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.mem_adjoin_simple_self F α
    exact hle ht
  have hmK : (minpoly K β).Monic := minpoly.monic hβi
  have hirK : Irreducible (minpoly K β) := minpoly.irreducible hβi
  have hmL : Irreducible ((minpoly K β).map (algebraMap K (AdjoinRoot p))) :=
    irreducible_map_of_algClosedIn hc hmK hirK
  have hmL' : Irreducible
      (((minpoly K β).map (algebraMap K F)).map (algebraMap F (AdjoinRoot p))) := by
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hirF : Irreducible ((minpoly K β).map (algebraMap K F)) :=
    Monic.irreducible_of_irreducible_map (algebraMap F (AdjoinRoot p)) _ (hmK.map _) hmL'
  have hroot : aeval α ((minpoly K β).map (algebraMap K F)) = 0 := by
    rw [aeval_map_algebraMap, hα, aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hminF : minpoly F α = (minpoly K β).map (algebraMap K F) :=
    (minpoly.eq_of_irreducible_of_monic hirF hroot (hmK.map _)).symm
  refine ⟨α, hαK.tower_top, ?_, fun x hx ↦ ?_⟩
  · rw [hminF, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]; exact hmL
  · have h1 := hTf2 x hx
    refine (IntermediateField.adjoin_le_iff.mpr ?_) h1
    intro y hy
    have hyT : y ∈ T := Finset.mem_biUnion.mpr ⟨x, hx, hy⟩
    rw [← hg y hyT]
    refine hmem _ (hβ _ (Finset.mem_image.mpr ⟨⟨y, hyT⟩, Finset.mem_attach _ _, rfl⟩))


section RatFuncSec

variable (K K' : Type*) [Field K] [Field K'] [Algebra K K']

lemma map_mem_nzd (q : K[X]) (hq : q ∈ (nonZeroDivisors K[X])) :
    q ∈ ((nonZeroDivisors K'[X])).comap (Polynomial.mapRingHom (algebraMap K K')) := by
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hq
  simpa using (Polynomial.map_ne_zero_iff (algebraMap K K').injective).mpr hq

/-- The constants extension `K(t) → K'(t)`. -/
noncomputable def ratMap : RatFunc K →+* RatFunc K' :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap K K')) (fun q hq ↦ map_mem_nzd K K' q hq)

lemma ratMap_poly (q : K[X]) :
    ratMap K K' (algebraMap K[X] (RatFunc K) q) =
      algebraMap K'[X] (RatFunc K') (q.map (algebraMap K K')) := by
  have := RatFunc.map_apply_div (Polynomial.mapRingHom (algebraMap K K'))
    (fun q hq ↦ map_mem_nzd K K' q hq) q 1
  simpa [ratMap, RatFunc.coe_mapRingHom_eq_coe_map] using this

lemma ratMap_algebraMap (a : K) :
    ratMap K K' (algebraMap K (RatFunc K) a) = algebraMap K (RatFunc K') a := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), ratMap_poly,
    IsScalarTower.algebraMap_apply K K'[X] (RatFunc K')]
  congr 1
  simp


variable [CharZero K] [Algebra.IsAlgebraic K K']

set_option maxHeartbeats 1600000 in
/-- **The curve stays irreducible over `K'(t)`**: `p ∈ K(t)[X]` monic irreducible with `K`
algebraically closed in `K(t)[X]/(p)`, `K'` algebraic over `K`. -/
theorem irreducible_map_ratFunc {p : (RatFunc K)[X]} (hm : p.Monic) (hp : Irreducible p)
    (hc : ∀ x : AdjoinRoot p, IsIntegral K x → x ∈ Set.range (algebraMap K (AdjoinRoot p))) :
    Irreducible (p.map (ratMap K K')) := by
  let _ : Algebra (RatFunc K) (RatFunc K') := (ratMap K K').toAlgebra
  have : IsScalarTower K (RatFunc K) (RatFunc K') :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (ratMap_algebraMap K K' a).symm
  have hX : algebraMap K'[X] (RatFunc K') X ∈ IntermediateField.adjoin (RatFunc K)
      (Set.range (algebraMap K' (RatFunc K'))) := by
    have : algebraMap K'[X] (RatFunc K') X = algebraMap (RatFunc K) (RatFunc K')
        (algebraMap K[X] (RatFunc K) X) := by
      show _ = ratMap K K' _
      rw [ratMap_poly]; simp
    rw [this]; exact IntermediateField.algebraMap_mem _ _
  have hpoly : ∀ q : K'[X], algebraMap K'[X] (RatFunc K') q ∈ IntermediateField.adjoin
      (RatFunc K) (Set.range (algebraMap K' (RatFunc K'))) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      refine mul_mem ?_ (pow_mem hX n)
      rw [show algebraMap K'[X] (RatFunc K') (C a) = algebraMap K' (RatFunc K') a from
        (IsScalarTower.algebraMap_apply K' K'[X] (RatFunc K') a).symm]
      exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  have hgen : ∀ x : RatFunc K', x ∈ IntermediateField.adjoin (RatFunc K)
      (Set.range (algebraMap K' (RatFunc K'))) := fun x ↦ by
    rw [← RatFunc.num_div_denom x]
    exact div_mem (hpoly _) (hpoly _)
  exact irreducible_map_of_constants (K := K) (K' := K') hm hp hgen hc

end RatFuncSec

end VerifiedRisch
