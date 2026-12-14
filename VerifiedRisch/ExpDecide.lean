import VerifiedRisch.Lift
import RischTragerBronstein.Mixed.ExpGen
import RischTragerBronstein.Elementary.CommonExt
import RischTragerBronstein.Elementary.Trans

/-!
# One exponential level, decided

`K(t)`, `t = exp u` (`t′ = u′ t`), with no constants outside `K`. **`exp_decides`**: an integrand
`G′ + Λ(t)/tⁿ + b/s`, with the shape left by step 1.5 (`s` squarefree, `t ∤ s`, `deg b < deg s`,
`r` the residue polynomial), has an elementary integral exactly when

* the residue test passes,
* every Risch equation `y′ + (j − n) u′ y = Λⱼ` (`j ≠ n`) has a solution in `K`, and
* the constant term `Λₙ` has an elementary integral over `K`.

This is RTB's `expGen_decides` with its lift property supplied by `exists_lift` (transcendence
and descent), and with the last condition moved from `K(t)` down to `K` (`K(t)` is an elementary
extension of `K`). So the exponential level reduces to the Risch equation and integration in
`K`, which a `RischField` provides.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type u} [Field K] [Differential K] [CharZero K]

/-- **RTB's lift property holds** at an exponential level without new constants. -/
theorem expLift_ratFunc (e : K)
    (hconst : letI := ratFuncOfDeriv (C e * X)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K))) :
    letI := ratFuncOfDeriv (C e * X)
    Curves.ExpLift K (RatFunc.X : RatFunc K) e (fun _ ↦ True) := by
  let _ := ratFuncOfDeriv (C e * X)
  have _ := differentialAlgebra_ratFuncOfDeriv (C e * X)
  intro E _ _ _ _ _
  obtain ⟨F₁, hcl, hF₀, htr, hdesc, -⟩ := exists_lift hconst RatFunc.X RatFunc.transcendental_X E
  refine ⟨F₁, hcl, hF₀, htr, fun m _ f _ ⟨y, hy, h⟩ ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := hdesc y hy (m * e) f (by simpa [map_mul, map_intCast] using h)
  exact ⟨y₀, by simpa using hy₀⟩

/-- Over `K(t)` with `t = exp u`, an element of `K` has an elementary integral exactly when it
has one over `K`. -/
theorem hasElementaryIntegral_ratFunc_exp_iff (u : K) (c : K) :
    letI := ratFuncOfDeriv (C u′ * X)
    HasElementaryIntegral (algebraMap K (RatFunc K) c) ↔ HasElementaryIntegral c := by
  let _ := ratFuncOfDeriv (C u′ * X)
  have _ := differentialAlgebra_ratFuncOfDeriv (C u′ * X)
  refine ⟨fun h ↦ HasElementaryIntegral.of_extension ?_ h, fun h ↦ h.over_ext _⟩
  have h := IsElementaryTower.adjoin (⊥ : IntermediateField K (RatFunc K)) RatFunc.X
    IsElementaryTower.base (Or.inr (Or.inr ⟨RatFunc.X_ne_zero, algebraMap K (RatFunc K) u,
      IntermediateField.algebraMap_mem _ u, ?_⟩))
  · unfold IsElementaryExtension
    rwa [RatFunc.adjoin_X, bot_sup_eq] at h
  rw [logDeriv, ratFuncOfDeriv_X, deriv_algebraMap, map_mul, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C, RatFunc.algebraMap_X, mul_div_assoc,
    div_self RatFunc.X_ne_zero, mul_one]

/-- **One exponential level is decided** by the residue test, Risch equations in `K` and
integration in `K`. -/
theorem exp_decides (u : K)
    (hconst : letI := ratFuncOfDeriv (C u′ * X)
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (G : RatFunc K) (Λ b sd r : K[X]) (n : ℕ) (hsd : Squarefree sd) (hX : ¬X ∣ sd)
    (hdeg : b.degree < sd.degree)
    (hr : sd ∣ r * (mapCoeffs sd + C u′ * X * derivative sd) - b) :
    letI := ratFuncOfDeriv (C u′ * X)
    HasElementaryIntegral (G′ + algebraMap K[X] (RatFunc K) Λ / RatFunc.X ^ n +
        algebraMap K[X] (RatFunc K) b / algebraMap K[X] (RatFunc K) sd) ↔
      sd ∣ residueTest r sd ∧
        (∀ j, j ≠ n → ∃ y : K, y′ + ((j : K) - n) * u′ * y = Λ.coeff j) ∧
        HasElementaryIntegral (Λ.coeff n) := by
  let _ := ratFuncOfDeriv (C u′ * X)
  have _ := differentialAlgebra_ratFuncOfDeriv (C u′ * X)
  have hXd : (RatFunc.X : RatFunc K)′ = algebraMap K (RatFunc K) u′ * RatFunc.X := by
    rw [ratFuncOfDeriv_X, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C,
      RatFunc.algebraMap_X]
  have haev : ∀ P : K[X], aeval (RatFunc.X : RatFunc K) P = algebraMap K[X] (RatFunc K) P :=
    fun P ↦ by rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  have h := Curves.expGen_decides (F₀ := K) RatFunc.X RatFunc.adjoin_X u′ RatFunc.X_ne_zero hXd
    (fun _ ↦ True) (expLift_ratFunc u′ hconst) G Λ n (fun _ _ ↦ trivial) b sd r hsd hX hdeg
    (by rw [haev]; exact RatFunc.algebraMap_ne_zero hsd.ne_zero) hr
    (fun h ↦ h.hasElementaryIntegralIn)
  rw [haev, haev, haev, hasElementaryIntegral_ratFunc_exp_iff] at h
  exact h

end VerifiedRisch
