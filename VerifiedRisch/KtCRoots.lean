import VerifiedRisch.NormMono
import VerifiedRisch.KtIntRoots

/-!
# Constant roots over `K(t)`

When `K(t)` has no new constants, a polynomial over `K(t)` with constant coefficients is the image
of a polynomial over `K` (`kt_constPoly`), and its constant roots are the images of that
polynomial's constant roots. So `ktCRoots` asks `K`'s `cRoots` (`ktCRoots_spec`).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- Constant roots over `K(t)`, from `K`'s. -/
def ktCRoots (P : RischOps α) (p : List (GFrac α)) : List (GFrac α) :=
  (P.cRoots (p.map (constOf P.O))).map (liftC P.O)

variable {K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α} (R : RischField K P)

/-- A polynomial over `K(t)` with constant coefficients comes from `K`, when `K(t)` has no new
constants. -/
theorem kt_constPoly (w : GPoly α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M w)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (p : List (GFrac α)) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M w)
    (∀ a ∈ p, ((CField.nmonomial R.M w).sem a)′ = 0) →
      GPoly.toPoly (CField.nmonomial R.M w) p =
        (GPoly.toPoly R.M (p.map (constOf P.O))).map (algebraMap K (RatFunc K)) ∧
      ∀ a ∈ p.map (constOf P.O), (R.M.sem a)′ = 0 := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M w)
  have _ := differentialAlgebra_ratFuncOfDeriv (GPoly.toPoly R.M w)
  intro hc
  have hcoef : ∀ a ∈ p, GFrac.sem R.M a = algebraMap K (RatFunc K) (R.M.sem (constOf P.O a)) :=
    fun a ha ↦ by
      obtain ⟨c, hc'⟩ := hconst _ (hc a ha)
      rw [sem_constOf R.M a c hc'.symm]; exact hc'.symm
  refine ⟨?_, ?_⟩
  · ext i
    rw [coeff_map, GPoly.coeff_toPoly, GPoly.coeff_toPoly]
    by_cases hi : i < p.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
      simp only [List.getElem_map]
      exact hcoef _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by simpa using hi),
        map_zero]
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    apply (algebraMap K (RatFunc K)).injective
    rw [← DifferentialAlgebra.deriv_algebraMap, ← hcoef b hb, map_zero]
    exact hc b hb

/-- **Constant roots over `K(t)`**, when `K(t)` has no new constants. -/
theorem ktCRoots_spec (w : GPoly α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M w)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (p : List (GFrac α)) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M w)
    (∀ a ∈ p, ((CField.nmonomial R.M w).sem a)′ = 0) →
      GPoly.toPoly (CField.nmonomial R.M w) p ≠ 0 →
      (∀ u ∈ ktCRoots P p, ((CField.nmonomial R.M w).sem u)′ = 0 ∧
        (GPoly.toPoly (CField.nmonomial R.M w) p).eval ((CField.nmonomial R.M w).sem u) = 0) ∧
      ∀ c : RatFunc K, c′ = 0 → (GPoly.toPoly (CField.nmonomial R.M w) p).eval c = 0 →
        ∃ u ∈ ktCRoots P p, (CField.nmonomial R.M w).sem u = c := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M w)
  have _ := differentialAlgebra_ratFuncOfDeriv (GPoly.toPoly R.M w)
  intro hc hp
  obtain ⟨hmap, hKc⟩ := kt_constPoly R w hconst p hc
  have hK0 : GPoly.toPoly R.M (p.map (constOf P.O)) ≠ 0 :=
    fun h ↦ hp (by rw [hmap, h, Polynomial.map_zero])
  obtain ⟨h1, h2⟩ := R.cRoots_spec _ hKc hK0
  have hsem : ∀ v, (CField.nmonomial R.M w).sem (liftC P.O v) =
      algebraMap K (RatFunc K) (R.M.sem v) := fun v ↦ sem_liftC R.M v
  refine ⟨fun u hu ↦ ?_, fun c hc0 hev ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨hd, he⟩ := h1 v hv
    rw [hsem, DifferentialAlgebra.deriv_algebraMap, hd, map_zero, hmap, eval_map, eval₂_hom, he,
      map_zero]
    exact ⟨rfl, rfl⟩
  · obtain ⟨k, rfl⟩ := hconst c hc0
    have hk : k′ = 0 := (algebraMap K (RatFunc K)).injective (by
      rw [← DifferentialAlgebra.deriv_algebraMap, hc0, map_zero])
    rw [hmap, eval_map, eval₂_hom, map_eq_zero_iff _ (algebraMap K (RatFunc K)).injective] at hev
    obtain ⟨v, hv, hvk⟩ := h2 k hk hev
    exact ⟨liftC P.O v, List.mem_map_of_mem hv, by rw [hsem, hvk]⟩

end VerifiedRisch
