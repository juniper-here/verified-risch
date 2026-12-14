import RischTragerBronstein.RDE.ExponentialDenominator

/-!
# The pole order at `t = 0` of a solution, at an exponential level

`K = F(t)`, `t′ = η t`; `t` is the one special prime, where the normal denominator bound says
nothing. For `y′ + f y = A / (tᵐ D₁)` (`t ∤ D₁`):

* `rde_regularAt_X_reg`: if `f = g₀ + t f₁` with `f₁` regular at `t` (the coefficient has no pole
  at `t`), then `y tᵐ` is regular at `t`, provided `e′ + (g₀ − r η) e = 0` has no nonzero solution
  in `F` for `r > m` — the generalisation of RTB's `rde_regularAt_X_poly` from a polynomial
  coefficient to any coefficient regular at `t`;
* `rde_regularAt_X_pole`: if `f` has a pole at `t` (`f tᵏ` a unit there, `k ≥ 1`), then `y tᵐ`
  is regular at `t` with no condition: `f y` dominates `y′`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch

open Differential

variable {C' K : Type*} [Field C'] [CharZero C'] [Differential C'] [Differential C'[X]]
variable [Field K] [Algebra C'[X] K] [IsFractionRing C'[X] K] [Differential K]
variable [DifferentialAlgebra C'[X] K]

local notation "φ" => algebraMap C'[X] K

lemma isUnitAt_mul {g h : K} (hg : IsUnitAt K (X : C'[X]) g) (hh : IsUnitAt K (X : C'[X]) h) :
    IsUnitAt K (X : C'[X]) (g * h) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hg
  obtain ⟨c, d, hc, hd, hcd⟩ := hh
  have hp : Prime (X : C'[X]) := prime_X
  refine ⟨a * c, b * d, fun h ↦ (hp.dvd_or_dvd h).elim ha hc,
    fun h ↦ (hp.dvd_or_dvd h).elim hb hd, ?_⟩
  rw [map_mul, map_mul, ← hab, ← hcd]; ring

/-- `y = t⁻ʳ u` with `u` a unit at `t`, if `y tᵐ` is not regular at `t` (then `r > m`). -/
lemma exists_pole_of_not_regular {y : K} (m : ℕ)
    (hy : y * φ X ^ m ∉ regularAt K (X : C'[X]) prime_X) :
    ∃ r : ℕ, m < r ∧ ∃ u : K, IsUnitAt K (X : C'[X]) u ∧ y = u / φ X ^ r := by
  have hXp : Prime (X : C'[X]) := prime_X
  have hX0 : φ X ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective C'[X] K)).mpr X_ne_zero
  have hy0 : y ≠ 0 := by rintro rfl; exact hy (by rw [zero_mul]; exact zero_mem _)
  obtain ⟨n, u, hu, rfl⟩ := exists_zpow_mul_isUnitAt hXp hy0
  rcases le_or_gt (-(m : ℤ)) n with hn | hn
  · exfalso
    obtain ⟨i, hi⟩ : ∃ i : ℕ, n + m = i := ⟨(n + m).toNat, by omega⟩
    apply hy
    rw [mul_comm, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hX0, add_comm, hi, zpow_natCast]
    exact mul_mem (pow_mem (algebraMap_mem_regularAt hXp X) i) (hu.mem_regularAt hXp)
  · refine ⟨n.natAbs, by omega, u, hu, ?_⟩
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -(r : ℤ) := ⟨n.natAbs, by omega⟩
    rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    field_simp

/-- `(tʳ)′ = r η tʳ`. -/
lemma deriv_X_pow_K (η : C') (hD : ∀ P : C'[X], P′ = implicitDeriv (C η * X) P) (r : ℕ) :
    (φ X ^ r)′ = φ (C (r * η)) * φ X ^ r := by
  rw [← map_pow, deriv_algebraMap, hD, Differential.deriv_X_pow, map_mul, map_pow]

/-- **No pole at `t` beyond the right-hand side, coefficient regular at `t`.** -/
theorem rde_regularAt_X_reg (η : C') (hD : ∀ P : C'[X], P′ = implicitDeriv (C η * X) P)
    (f f₁ : K) (g₀ : C') (hf₁ : f₁ ∈ regularAt K (X : C'[X]) prime_X)
    (hf : f = φ (C g₀) + φ X * f₁) (m : ℕ)
    (hg : ∀ r : ℕ, m < r → ∀ e : C', e ≠ 0 → e′ + (g₀ - r * η) * e ≠ 0)
    (A D₁ : C'[X]) (hD₁ : ¬X ∣ D₁) (y : K) (h : y′ + f * y = φ A / (φ X ^ m * φ D₁)) :
    y * φ X ^ m ∈ regularAt K (X : C'[X]) prime_X := by
  by_contra hy
  obtain ⟨r, hr, u, hu, rfl⟩ := exists_pole_of_not_regular m hy
  have hXp : Prime (X : C'[X]) := prime_X
  have hX0 : φ X ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective C'[X] K)).mpr X_ne_zero
  have hXr0 : φ X ^ r ≠ 0 := pow_ne_zero _ hX0
  have hD₁0 : φ D₁ ≠ 0 := map_ne_zero_of_not_dvd hXp hD₁
  have hunit := isUnitAt_X_deriv_add η hD (g₀ - r * η) (hg r hr) hu
  obtain ⟨j, rfl⟩ : ∃ j, r = m + j + 1 := ⟨r - m - 1, by omega⟩
  have hkey : u′ + φ (C (g₀ - ((m + j + 1 : ℕ) : C') * η)) * u =
      φ X * (φ A * φ X ^ j / φ D₁ - f₁ * u) := by
    have h2 := congrArg (· * φ X ^ (m + j + 1)) h
    rw [Derivation.leibniz_div, deriv_X_pow_K η hD, hf] at h2
    simp only [smul_eq_mul, map_sub, map_mul] at h2 ⊢
    rw [show φ X ^ (m + j + 1) = φ X ^ m * φ X ^ j * φ X by ring] at h2
    have hm0 : φ X ^ m ≠ 0 := pow_ne_zero _ hX0
    have hj0 : φ X ^ j ≠ 0 := pow_ne_zero _ hX0
    field_simp at h2 ⊢
    linear_combination h2
  exact hunit.ne_mul hXp (sub_mem ⟨A * X ^ j, D₁, hD₁, by rw [map_mul, map_pow]; field_simp⟩
    (mul_mem hf₁ (hu.mem_regularAt hXp))) hkey

/-- **No pole at `t` beyond the right-hand side, coefficient with a pole at `t`.** -/
theorem rde_regularAt_X_pole (η : C') (hD : ∀ P : C'[X], P′ = implicitDeriv (C η * X) P)
    (f : K) (k : ℕ) (hk : 1 ≤ k) (hfu : IsUnitAt K (X : C'[X]) (f * φ X ^ k)) (m : ℕ)
    (A D₁ : C'[X]) (hD₁ : ¬X ∣ D₁) (y : K) (h : y′ + f * y = φ A / (φ X ^ m * φ D₁)) :
    y * φ X ^ m ∈ regularAt K (X : C'[X]) prime_X := by
  by_contra hy
  obtain ⟨r, hr, u, hu, rfl⟩ := exists_pole_of_not_regular m hy
  have hXp : Prime (X : C'[X]) := prime_X
  have hX0 : φ X ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective C'[X] K)).mpr X_ne_zero
  have hD₁0 : φ D₁ ≠ 0 := map_ne_zero_of_not_dvd hXp hD₁
  have hunit := isUnitAt_mul hfu hu
  obtain ⟨j, rfl⟩ : ∃ j, r = m + j + 1 := ⟨r - m - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hreg : u′ - φ (C (((m + j + 1 : ℕ) : C') * η)) * u ∈ regularAt K (X : C'[X]) prime_X :=
    sub_mem (deriv_mem_regularAt hXp (hu.mem_regularAt hXp))
      (mul_mem (algebraMap_mem_regularAt hXp _) (hu.mem_regularAt hXp))
  have hkey : f * φ X ^ (l + 1) * u =
      φ X * (φ A * φ X ^ (j + l + 1) / φ D₁ - φ X ^ l * (u′ - φ (C (((m + j + 1 : ℕ) : C') * η)) * u)) := by
    have h2 := congrArg (· * φ X ^ (m + j + 1 + (l + 1))) h
    rw [Derivation.leibniz_div, deriv_X_pow_K η hD] at h2
    simp only [smul_eq_mul] at h2
    rw [show φ X ^ (m + j + 1 + (l + 1)) = φ X ^ m * φ X ^ j * φ X ^ l * φ X * φ X by ring,
      show φ X ^ (m + j + 1) = φ X ^ m * φ X ^ j * φ X by ring] at h2
    rw [show φ X ^ (j + l + 1) = φ X ^ j * φ X ^ l * φ X by ring, pow_succ]
    have hm0 : φ X ^ m ≠ 0 := pow_ne_zero _ hX0
    have hj0 : φ X ^ j ≠ 0 := pow_ne_zero _ hX0
    have hl0 : φ X ^ l ≠ 0 := pow_ne_zero _ hX0
    field_simp at h2 ⊢
    linear_combination h2
  exact hunit.ne_mul hXp (sub_mem ⟨A * X ^ (j + l + 1), D₁, hD₁, by
      rw [map_mul, map_pow]; field_simp⟩
    (mul_mem (pow_mem (algebraMap_mem_regularAt hXp X) l) hreg)) hkey

end VerifiedRisch
