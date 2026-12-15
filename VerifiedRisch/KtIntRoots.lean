import VerifiedRisch.NormMono
import VerifiedRisch.KtRat

/-!
# Integer roots over `K(t)`

A polynomial over `K(t)` with constant coefficients has its coefficients in `K` when `K(t)` has
no new constants, and the `K` value of a constant `A / D` is `lc(A) / lc(D)` (`constOf`). So
`ktIntRoots` asks `K`'s `intRoots` (`ktIntRoots_spec`).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- The `K` value of a constant of `K(t)`: `lc(A) / lc(D)`. -/
def constOf (O : COps α) (a : GFrac α) : α :=
  O.mul (GPoly.lead O (GPoly.trim O a.1)) (O.inv (GPoly.lead O (GPoly.trim O a.2)))

/-- Integer roots over `K(t)`, from `K`'s. -/
def ktIntRoots (P : RischOps α) (p : List (GFrac α)) : List ℤ := P.intRoots (p.map (constOf P.O))

variable {O : COps α} {K : Type*} [Field K] [Differential K] (M : CField α K O)

local notation "ι" => algebraMap K (RatFunc K)

lemma sem_lead_trim (q : GPoly α) :
    M.sem (GPoly.lead O (GPoly.trim O q)) = (GPoly.toPoly M q).leadingCoeff := by
  by_cases hq : GPoly.toPoly M q = 0
  · rw [hq, leadingCoeff_zero, (GPoly.trim_eq_nil_iff M q).mpr hq]
    simp [GPoly.lead, M.sem_zero]
  · exact (GPoly.leadingCoeff_toPoly M hq).symm

lemma sem_constOf (a : GFrac α) (c : K) (h : GFrac.sem M a = ι c) : M.sem (constOf O a) = c := by
  rw [constOf, M.sem_mul, M.sem_inv, sem_lead_trim, sem_lead_trim]
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  by_cases hD : GPoly.toPoly M a.2 = 0
  · rw [GFrac.sem, hD, map_zero, div_zero] at h
    have hc : c = 0 := (algebraMap K (RatFunc K)).injective (by rw [← h, map_zero])
    rw [hD, leadingCoeff_zero, inv_zero, mul_zero, hc]
  · have hD' : algebraMap K[X] (RatFunc K) (GPoly.toPoly M a.2) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hD
    have hA : GPoly.toPoly M a.1 = C c * GPoly.toPoly M a.2 := by
      apply hinj
      rw [GFrac.sem, div_eq_iff hD'] at h
      rw [h, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    rw [hA, leadingCoeff_mul, leadingCoeff_C, mul_assoc,
      mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hD), mul_one]

variable {K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

/-- **Integer roots over `K(t)`**, when `K(t)` has no new constants. -/
theorem ktIntRoots_spec (w : GPoly α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M w)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (p : List (GFrac α)) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M w)
    (∀ a ∈ p, ((CField.nmonomial R.M w).sem a)′ = 0) →
      GPoly.toPoly (CField.nmonomial R.M w) p ≠ 0 →
      ∀ n : ℤ, n ∈ ktIntRoots P p ↔
        (GPoly.toPoly (CField.nmonomial R.M w) p).eval (n : RatFunc K) = 0 := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M w)
  have _ := differentialAlgebra_ratFuncOfDeriv (GPoly.toPoly R.M w)
  intro hc hp n
  have hcoef : ∀ a ∈ p, GFrac.sem R.M a = algebraMap K (RatFunc K) (R.M.sem (constOf P.O a)) :=
    fun a ha ↦ by
      obtain ⟨c, hc'⟩ := hconst _ (hc a ha)
      rw [sem_constOf R.M a c hc'.symm]; exact hc'.symm
  have hmap : GPoly.toPoly (CField.nmonomial R.M w) p =
      (GPoly.toPoly R.M (p.map (constOf P.O))).map (algebraMap K (RatFunc K)) := by
    ext i
    rw [coeff_map, GPoly.coeff_toPoly, GPoly.coeff_toPoly]
    by_cases hi : i < p.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
      simp only [List.getElem_map]
      exact hcoef _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by simpa using hi),
        map_zero]
  have hK0 : GPoly.toPoly R.M (p.map (constOf P.O)) ≠ 0 := fun h ↦ hp (by rw [hmap, h, Polynomial.map_zero])
  have hKc : ∀ a ∈ p.map (constOf P.O), (R.M.sem a)′ = 0 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    apply (algebraMap K (RatFunc K)).injective
    rw [← DifferentialAlgebra.deriv_algebraMap, ← hcoef b hb, map_zero]
    exact hc b hb
  rw [ktIntRoots, R.intRoots_spec _ hKc hK0 n, hmap, show (n : RatFunc K) =
    algebraMap K (RatFunc K) (n : K) from (map_intCast _ n).symm, eval_map, eval₂_hom,
    map_eq_zero_iff _ (algebraMap K (RatFunc K)).injective]

end VerifiedRisch
