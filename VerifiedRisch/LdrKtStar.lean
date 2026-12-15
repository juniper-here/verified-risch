import VerifiedRisch.LdrInK

/-!
# A relation solves the linear conditions (DESIGN D7)

`star_rows`: if `B / D + L / tᴷ = q · u′ / u` (the combination `f - Σ (cᵢ/n) wᵢ` of a relation),
with `D = Q R`, `Q ∣ D′` (the multiple part), then `Q ∣ B` (simple poles) and `L` has no
coefficient other than that of `tᴷ` (`K = 0` at a primitive level). These are the conditions
`ldrRows` encodes.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {K : Type*} [Field K] [Differential K] [Differential K[X]]
variable [Differential (RatFunc K)] [DifferentialAlgebra K[X] (RatFunc K)] [CharZero K]

local notation "φ" => algebraMap K[X] (RatFunc K)
local notation "O" => regularAt (RatFunc K)

/-- **The conditions hold for a relation.** -/
theorem star_rows (exp : Bool) (b : K)
    (hDp : exp = false → ∀ P : K[X], P′ = implicitDeriv (C b) P)
    (hDe : exp = true → ∀ P : K[X], P′ = implicitDeriv (C b * X) P)
    {D Q R B L : K[X]} (Kx : ℕ) (hD0 : D ≠ 0) (hQR : D = Q * R) (hQ : Q ∣ derivative D)
    (hdeg : B.degree < D.degree) (hX : exp = true → ¬X ∣ D) (hK : exp = false → Kx = 0)
    (q : K) (u : RatFunc K) (hu : u ≠ 0)
    (h : φ B / φ D + φ L / φ (X ^ Kx) = φ (C q) * logDeriv u) :
    Q ∣ B ∧ ∀ k ≠ Kx, L.coeff k = 0 := by
  constructor
  · refine dvd_of_simple hD0 hQR hQ fun p _ hp hpD ↦ ?_
    have hpX : ¬p ∣ X ^ Kx := by
      intro hdvd
      cases exp
      · rw [hK rfl, pow_zero] at hdvd; exact hp.not_isUnit (isUnit_of_dvd_one hdvd)
      · exact hX rfl ((hp.dvd_symm irreducible_X (hp.prime.dvd_of_dvd_pow hdvd)).trans hpD)
    obtain ⟨n, hn⟩ := res_logDeriv hp.prime hu
    have hres := res_smul hp.prime q hn
    have hL : φ L / φ (X ^ Kx) ∈ O p hp.prime := phi_div_mem hp.prime hpX
    have hp0 : φ p ≠ 0 := phi_ne_zero hp.ne_zero
    have e : φ p * (φ B / φ D) = φ p * (φ (C q) * logDeriv u - φ (C (q * n)) * (φ p′ / φ p)) +
        φ (C (q * n)) * φ p′ - φ p * (φ L / φ (X ^ Kx)) := by
      rw [← h]; field_simp; ring
    rw [e]
    exact sub_mem (add_mem (mul_mem (algebraMap_mem_regularAt _ _) hres)
      (mul_mem (algebraMap_mem_regularAt _ _) (algebraMap_mem_regularAt _ _)))
      (mul_mem (algebraMap_mem_regularAt _ _) hL)
  · intro k hk
    cases exp
    · rw [hK rfl, pow_zero, map_one, div_one] at h
      obtain ⟨c, rfl⟩ := c2_prim (hDp rfl) hD0 hdeg q u hu h
      rw [hK rfl] at hk
      rw [coeff_C]
      split_ifs with h'
      · exact absurd h' hk
      · rfl
    · obtain ⟨c, rfl⟩ := c2_exp (hDe rfl) Kx hD0 (hX rfl) hdeg q u hu h
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h' ↦ absurd h' hk]

end VerifiedRisch
