import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Irreducibility over a field in which the base is integrally closed

If every element of `L` integral over the field `K` comes from `K`, a monic polynomial over `K`
that is irreducible over `K` stays irreducible over `L`: the coefficients of a monic factor over
`L` are integral over `K` (Mathlib's `isIntegral_coeff_of_dvd`), so the factorization is already
over `K` (`irreducible_map_of_intClosed`).
-/

open Polynomial

namespace VerifiedRisch

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A monic factor over `L` of a monic polynomial over `K` comes from `K`, when `K` is integrally
closed in `L`. -/
lemma exists_map_of_dvd (hcl : ∀ a : L, IsIntegral K a → ∃ c : K, algebraMap K L c = a)
    (R : K[X]) (hR : R.Monic) (A : L[X]) (hA : A.Monic) (hdvd : A ∣ R.map (algebraMap K L)) :
    ∃ A' : K[X], A'.map (algebraMap K L) = A := by
  choose c hc using fun i ↦ hcl _ (isIntegral_coeff_of_dvd R A hR hA hdvd i)
  refine ⟨∑ i ∈ Finset.range (A.natDegree + 1), Polynomial.monomial i (c i), ?_⟩
  ext i
  rw [coeff_map, finsetSum_coeff, map_sum]
  simp only [coeff_monomial, apply_ite (algebraMap K L), map_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with hi
  · exact hc i
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- **Irreducibility survives** an extension in which `K` is integrally closed. -/
theorem irreducible_map_of_intClosed (hcl : ∀ a : L, IsIntegral K a → ∃ c : K, algebraMap K L c = a)
    (R : K[X]) (hR : R.Monic) (hirr : Irreducible R) : Irreducible (R.map (algebraMap K L)) := by
  have hRm : (R.map (algebraMap K L)).Monic := hR.map _
  have hinj := Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  refine hRm.irreducible_iff_natDegree.2 ⟨fun h1 ↦ ?_, fun A B hA hB hAB ↦ ?_⟩
  · exact hirr.not_isUnit (by rw [hinj (h1.trans (Polynomial.map_one _).symm)]; exact isUnit_one)
  obtain ⟨A', rfl⟩ := exists_map_of_dvd hcl R hR A hA ⟨B, hAB.symm⟩
  obtain ⟨B', rfl⟩ := exists_map_of_dvd hcl R hR B hB ⟨_, (hAB.symm.trans (mul_comm _ _))⟩
  rw [← Polynomial.map_mul] at hAB
  have hA' : A'.Monic := by
    rw [Monic, ← (algebraMap K L).injective.eq_iff, ← leadingCoeff_map_of_injective
      (algebraMap K L).injective, map_one]; exact hA
  have hB' : B'.Monic := by
    rw [Monic, ← (algebraMap K L).injective.eq_iff, ← leadingCoeff_map_of_injective
      (algebraMap K L).injective, map_one]; exact hB
  rw [natDegree_map, natDegree_map]
  exact (hR.irreducible_iff_natDegree.1 hirr).2 A' B' hA' hB' (hinj hAB)

end VerifiedRisch
