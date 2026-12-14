import RischTragerBronstein.Differential.Monomial

/-!
# From `K(t)` to `K[t]`: clearing the denominators of the Risch equation

`t′ = v`. For `y = W / E`, `y′ + (A₀/Q) y = G / H` in `K(t)` if and only if
`(Q H E) W′ + (A₀ H E − Q H E′) W = Q E² G` in `K[t]` (`kt_eq_iff`).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type*} [Field K] [Differential K]

local notation "φ" => algebraMap K[X] (RatFunc K)

/-- **Clearing denominators.** -/
theorem kt_eq_iff (v A0 Q H E W G : K[X]) (hQ : Q ≠ 0) (hH : H ≠ 0) (hE : E ≠ 0) :
    letI := ratFuncOfDeriv v
    (φ W / φ E)′ + φ A0 / φ Q * (φ W / φ E) = φ G / φ H ↔
      Q * H * E * implicitDeriv v W + (A0 * H * E - Q * H * implicitDeriv v E) * W =
        Q * E ^ 2 * G := by
  let _ : Differential K[X] := polynomialOfDeriv v
  let _ := ratFuncOfDeriv v
  have inj : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  have hQ' : φ Q ≠ 0 := (map_ne_zero_iff _ inj).mpr hQ
  have hH' : φ H ≠ 0 := (map_ne_zero_iff _ inj).mpr hH
  have hE' : φ E ≠ 0 := (map_ne_zero_iff _ inj).mpr hE
  have hd := ofFractionRing_deriv_div K[X] (RatFunc K) W E hE
  have key : (φ W / φ E)′ + φ A0 / φ Q * (φ W / φ E) - φ G / φ H =
      φ (Q * H * E * implicitDeriv v W + (A0 * H * E - Q * H * implicitDeriv v E) * W -
        Q * E ^ 2 * G) / φ (Q * H * E ^ 2) := by
    rw [hd]
    change φ (implicitDeriv v W * E - W * implicitDeriv v E) / φ E ^ 2 + _ - _ = _
    simp only [map_sub, map_mul, map_add, map_pow]
    field_simp
    ring
  rw [← sub_eq_zero, key, div_eq_zero_iff, map_eq_zero_iff _ inj, map_eq_zero_iff _ inj,
    sub_eq_zero]
  have : Q * H * E ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hQ hH) (pow_ne_zero _ hE)
  simp [this]

end VerifiedRisch
