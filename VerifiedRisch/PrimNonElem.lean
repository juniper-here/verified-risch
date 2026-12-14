import VerifiedRisch.PrimChain
import VerifiedRisch.PrimDecide
import VerifiedRisch.Lift
import RischTragerBronstein.Mixed.PrimGen

/-!
# No chain, no elementary integral

At a primitive level `t′ = η` with no constants outside `K`, an elementary integral of a
polynomial `A(t)` forces a chain `pᵢ′ + (i + 1) η pᵢ₊₁ = Aᵢ` with coefficients in a field `F₁`
(RTB's `poly_of_lift_prim`, with `F₁` from `exists_lift`). `η` has no antiderivative in `F₁`
(`t` stays transcendental over `F₁`) and the limited-integration problems over `F₁` descend to
`K`, so `primChain_none` rules the chain out whenever `primChain` reports `some none`.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {P : RischOps α} {K : Type u} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

/-- **`primChain` reporting no chain means no elementary integral.** -/
theorem prim_poly_nonElem (η : α) (W : K[X]) (hW : W = C (R.M.sem η)) (q : GPoly α)
    (hconst : letI := ratFuncOfDeriv W
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (h : primChain P η q q.length P.O.zero = some none) :
    letI := ratFuncOfDeriv W
    ¬HasElementaryIntegral (algebraMap K[X] (RatFunc K) (GPoly.toPoly R.M q)) := by
  subst hW
  let _ := ratFuncOfDeriv (C (R.M.sem η))
  have _ := differentialAlgebra_ratFuncOfDeriv (C (R.M.sem η))
  rintro ⟨E, _, _, _, _, hE, g, hg⟩
  obtain ⟨F₁, hcl, hF₀, htr, -, hdesc⟩ :=
    exists_lift hconst RatFunc.X RatFunc.transcendental_X E
  have hX : (RatFunc.X : RatFunc K)′ = algebraMap K (RatFunc K) (R.M.sem η) := by
    rw [ratFuncOfDeriv_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have haev : ∀ P : K[X], aeval (RatFunc.X : RatFunc K) P = algebraMap K[X] (RatFunc K) P :=
    fun P ↦ by rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  obtain ⟨p, hp, hchain, htop, -⟩ := Curves.poly_of_lift_prim (F₀ := K) RatFunc.X
    RatFunc.adjoin_X (R.M.sem η) hX (GPoly.toPoly R.M q) q.length
    (natDegree_le_of_degree_le (GPoly.degree_toPoly_lt R.M q).le) E hE g
    (by rw [hg, haev]) F₁ hcl hF₀ htr
  let ι' := algebraMap (RatFunc K) E
  let _ : Algebra K E := (ι'.comp (algebraMap K (RatFunc K))).toAlgebra
  have _ : DifferentialAlgebra K E := ⟨fun k ↦ by
    change (ι' (algebraMap K (RatFunc K) k))′ = ι' (algebraMap K (RatFunc K) k′)
    rw [deriv_algebraMap, deriv_algebraMap]⟩
  refine primChain_none R F₁ (η := η) hF₀ ?_ ?_ h p hp ?_ ?_
  · -- `η` has no antiderivative in `F₁`
    intro z hz hz'
    have hc : (ι' RatFunc.X - z)′ = 0 := by
      rw [map_sub, deriv_algebraMap, hX, hz']; exact sub_self _
    have hmem : ι' RatFunc.X ∈ F₁ := by
      have := add_mem (F₁.algebraMap_mem (⟨_, hc⟩ : constants E)) hz
      exact (sub_add_cancel (ι' RatFunc.X) z) ▸ this
    exact htr (isAlgebraic_algebraMap (⟨_, hmem⟩ : F₁))
  · intro y hy κ hκ g' h' heq
    obtain ⟨y₀, e, he, hy₀⟩ := hdesc y hy κ hκ 0 g' h' (by
      rw [map_zero, map_zero, zero_mul, add_zero]; exact heq)
    exact ⟨y₀, e, he, by simpa using hy₀⟩
  · rw [R.M.sem_zero, map_zero, sub_zero]; exact htop
  · intro i h1 _
    rw [← coeff_toPoly_sem]; exact hchain i h1

end VerifiedRisch
