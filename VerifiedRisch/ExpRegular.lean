import VerifiedRisch.ExpSpecial
import RischTragerBronstein.Differential.Monomial

/-!
# `y tᴺ` is regular at `t`, at an exponential level

`K(t)` with `t′ = b t`, and `y′ + (A₀ / Q) y = G₀ / H` with `A₀` coprime to `Q` and
`H = tᵐ D₁` (`t ∤ D₁`). Then `y tᴺ` is regular at `t` (`exp_regular`) for any `N ≥ m` such that,
when `t ∤ Q`, `e′ + (g₀ − r b) e = 0` has no nonzero solution in `K` for `r > N`, where
`g₀ = A₀(0) / Q(0)`. When `t ∣ Q` the coefficient has a pole at `t` and `N = m` is enough.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type*} [Field K] [Differential K] [CharZero K]

local notation "φ" => algebraMap K[X] (RatFunc K)

theorem exp_regular (b : K) (A0 Q G0 H : K[X]) (hQ : Q ≠ 0) (hcop : IsCoprime A0 Q)
    (m : ℕ) (D1 : K[X]) (hHm : H = X ^ m * D1) (hD1 : ¬X ∣ D1) (N : ℕ) (hmN : m ≤ N)
    (hN : ¬X ∣ Q → ∀ r : ℕ, N < r → ∀ e : K, e ≠ 0 →
      e′ + (A0.coeff 0 / Q.coeff 0 - r * b) * e ≠ 0) (y : RatFunc K) :
    letI := ratFuncOfDeriv (C 0 + C b * X)
    y′ + φ A0 / φ Q * y = φ G0 / φ H →
      y * φ X ^ N ∈ regularAt (RatFunc K) (X : K[X]) prime_X := by
  let _ : Differential K[X] := polynomialOfDeriv (C 0 + C b * X)
  let _ := ratFuncOfDeriv (C 0 + C b * X)
  have _ : DifferentialAlgebra K[X] (RatFunc K) := differentialAlgebra_ofFractionRing _ _
  intro h
  have hv : (C 0 + C b * X : K[X]) = C b * X := by simp
  have hD : ∀ P : K[X], P′ = implicitDeriv (C b * X) P := fun P ↦ by
    change implicitDeriv _ P = _; rw [hv]
  have inj : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  have hX0 : φ X ≠ 0 := (map_ne_zero_iff _ inj).mpr X_ne_zero
  have hD10 : φ D1 ≠ 0 := (map_ne_zero_iff _ inj).mpr (by rintro rfl; exact hD1 (dvd_zero _))
  have hrhs : φ G0 / φ H = φ (G0 * X ^ (N - m)) / (φ X ^ N * φ D1) := by
    obtain ⟨j, rfl⟩ : ∃ j, N = m + j := ⟨N - m, by omega⟩
    rw [hHm, Nat.add_sub_cancel_left]
    simp only [map_mul, map_pow]
    field_simp
    ring
  rw [hrhs] at h
  by_cases hXQ : X ∣ Q
  · -- a pole of the coefficient at `t`
    obtain ⟨Q1, hQ1, hQ1X⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ 0
    simp only [C_0, sub_zero] at hQ1 hQ1X
    set k := Q.rootMultiplicity 0
    have hk : 1 ≤ k := (rootMultiplicity_pos hQ).mpr (by
      rw [IsRoot, ← coeff_zero_eq_eval_zero]; exact X_dvd_iff.mp hXQ)
    have hA0X : ¬X ∣ A0 := fun hA ↦ not_isUnit_X (hcop.isUnit_of_dvd' hA hXQ)
    have hQ10 : φ Q1 ≠ 0 := (map_ne_zero_iff _ inj).mpr (by rintro rfl; exact hQ1X (dvd_zero _))
    have hfu : IsUnitAt (RatFunc K) (X : K[X]) (φ A0 / φ Q * φ X ^ k) := by
      refine ⟨A0, Q1, hA0X, hQ1X, ?_⟩
      rw [hQ1, map_mul, map_pow]
      field_simp
    exact rde_regularAt_X_pole b hD _ k hk hfu N _ D1 hD1 y h
  · -- the coefficient is regular at `t`: `A₀ / Q = g₀ + t R / Q`
    have hQ0 : Q.coeff 0 ≠ 0 := fun h0 ↦ hXQ (X_dvd_iff.mpr h0)
    set g0 := A0.coeff 0 / Q.coeff 0
    obtain ⟨R, hR⟩ : X ∣ A0 - C g0 * Q := by
      rw [X_dvd_iff, coeff_sub, coeff_C_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hQ0).symm
    have hQφ : φ Q ≠ 0 := (map_ne_zero_iff _ inj).mpr hQ
    have hf₁ : φ R / φ Q ∈ regularAt (RatFunc K) (X : K[X]) prime_X :=
      ⟨R, Q, hXQ, by field_simp⟩
    have hf : φ A0 / φ Q = φ (C g0) + φ X * (φ R / φ Q) := by
      have hA : A0 = C g0 * Q + X * R := by rw [← hR]; ring
      rw [hA]; simp only [map_add, map_mul]; field_simp
    exact rde_regularAt_X_reg b hD _ _ g0 hf₁ hf N (hN hXQ) _ D1 hD1 y h

end VerifiedRisch
