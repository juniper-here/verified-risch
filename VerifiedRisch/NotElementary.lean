import VerifiedRisch.Lift

/-!
# A failed residue test proves that no elementary integral exists

At a level `K(t)` with `t` a primitive (`t′ = η`) or an exponential (`t′ = e t`) over `K`, and no
new constants in `K(t)`: if the residue test fails, the integrand has no elementary integral, in
any elementary extension. RTB's `residue_of_lift_prim` and `residue_of_lift` do the work, given a
lift; `exists_lift` supplies one for every such level.

The integrands are stated as `RTB` writes them: a derivative `G′`, a polynomial part and a
squarefree normal denominator (`sd`), and for exponentials a power of `t` in the denominator.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type*} [Field K] [Differential K] [CharZero K]

/-- **Not elementary, primitive case.** -/
theorem not_hasElementaryIntegral_prim (η : K)
    (hconst : letI := ratFuncOfDeriv (C η)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (A b sd r : K[X]) (hsd : Squarefree sd)
    (hr : sd ∣ r * (mapCoeffs sd + C η * derivative sd) - b)
    (hT : ¬sd ∣ residueTest r sd) (G : RatFunc K) :
    letI := ratFuncOfDeriv (C η)
    ¬HasElementaryIntegral (G′ + algebraMap K[X] (RatFunc K) A +
      algebraMap K[X] (RatFunc K) b / algebraMap K[X] (RatFunc K) sd) := by
  let _ := ratFuncOfDeriv (C η)
  have _ := differentialAlgebra_ratFuncOfDeriv (C η)
  rintro ⟨E, _, _, _, _, hE, g, hg⟩
  obtain ⟨F₁, hcl, hF₀, htr, -, -⟩ := exists_lift hconst RatFunc.X RatFunc.transcendental_X E
  have hX : (RatFunc.X : RatFunc K)′ = algebraMap K (RatFunc K) η := by
    rw [ratFuncOfDeriv_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have haev : ∀ P : K[X], aeval (RatFunc.X : RatFunc K) P = algebraMap K[X] (RatFunc K) P :=
    fun P ↦ by rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  refine hT (Curves.residue_of_lift_prim (F₀ := K) RatFunc.X RatFunc.adjoin_X η hX A b sd r hsd hr
    E hE (g - algebraMap (RatFunc K) E G) ?_ ?_ F₁ hcl hF₀ htr)
  · rw [map_sub, hg, deriv_algebraMap, ← map_sub, haev, haev, haev]
    congr 1
    ring
  · rw [haev]
    exact RatFunc.algebraMap_ne_zero hsd.ne_zero

/-- **Not elementary, exponential case.** -/
theorem not_hasElementaryIntegral_exp (e : K)
    (hconst : letI := ratFuncOfDeriv (C e * X)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (Bn b sd r : K[X]) (k : ℕ) (hsd : Squarefree sd) (hX : ¬X ∣ sd)
    (hBn : sd ∣ Bn - b * X ^ k)
    (hr : sd ∣ r * (mapCoeffs sd + C e * X * derivative sd) - b)
    (hT : ¬sd ∣ residueTest r sd) (G : RatFunc K) :
    letI := ratFuncOfDeriv (C e * X)
    ¬HasElementaryIntegral (G′ + algebraMap K[X] (RatFunc K) Bn /
      (algebraMap K[X] (RatFunc K) sd * RatFunc.X ^ k)) := by
  let _ := ratFuncOfDeriv (C e * X)
  have _ := differentialAlgebra_ratFuncOfDeriv (C e * X)
  rintro ⟨E, _, _, _, _, hE, g, hg⟩
  obtain ⟨F₁, hcl, hF₀, htr, -, -⟩ := exists_lift hconst RatFunc.X RatFunc.transcendental_X E
  have hXd : (RatFunc.X : RatFunc K)′ = algebraMap K (RatFunc K) e * RatFunc.X := by
    rw [ratFuncOfDeriv_X, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C,
      RatFunc.algebraMap_X]
  have haev : ∀ P : K[X], aeval (RatFunc.X : RatFunc K) P = algebraMap K[X] (RatFunc K) P :=
    fun P ↦ by rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  refine hT (Curves.residue_of_lift (F₀ := K) RatFunc.X RatFunc.adjoin_X e RatFunc.X_ne_zero hXd
    Bn b sd r k hsd hX hBn hr E hE (g - algebraMap (RatFunc K) E G) ?_ F₁ hcl hF₀ htr)
  rw [map_sub, hg, deriv_algebraMap, ← map_sub, haev, haev]
  congr 1
  ring

end VerifiedRisch
