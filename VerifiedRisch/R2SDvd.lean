import Mathlib

/-! A polynomial `σ` with `σ 0 ≠ 0` divides `τ.comp (X ^ E)` for some `τ` with `τ 0 ≠ 0`. -/

open Polynomial

namespace VerifiedRisch.R2

variable {K : Type*} [Field K]

lemma exists_dvd_comp_X_pow_monic (σ : K[X]) (hm : σ.Monic) (h0 : σ.coeff 0 ≠ 0)
    (E : ℕ) : ∃ τ : K[X], τ.coeff 0 ≠ 0 ∧ σ ∣ τ.comp (X ^ E) := by
  have _ : Module.Finite K (AdjoinRoot σ) := (AdjoinRoot.powerBasis' hm).finite
  have hX : IsUnit (AdjoinRoot.mk σ X) := by
    obtain ⟨g, hg⟩ : X ∣ σ - C (σ.coeff 0) := by
      rw [X_dvd_iff]; simp
    have h1 : AdjoinRoot.mk σ X * AdjoinRoot.mk σ g = - algebraMap K _ (σ.coeff 0) := by
      rw [← map_mul, ← hg, map_sub, AdjoinRoot.mk_self, zero_sub, AdjoinRoot.mk_C]; rfl
    refine IsUnit.of_mul_eq_one (AdjoinRoot.mk σ g * algebraMap K _ (-(σ.coeff 0))⁻¹) ?_
    rw [← mul_assoc, h1, ← map_neg, ← map_mul, mul_inv_cancel₀ (neg_ne_zero.2 h0), map_one]
  set z := AdjoinRoot.mk σ X ^ E with hz
  have hzu : IsUnit z := hX.pow E
  obtain ⟨τ₀, hmo, hτ₀⟩ := (IsIntegral.of_finite K z)
  have hτ0 : τ₀ ≠ 0 := hmo.ne_zero
  have hdvd : X ^ τ₀.natTrailingDegree ∣ τ₀ := by
    rw [X_pow_dvd_iff]; intro d hd; exact coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨τ, hτ⟩ := hdvd
  have hc : τ.coeff 0 ≠ 0 := by
    have := coeff_X_pow_mul τ τ₀.natTrailingDegree 0
    rw [← hτ, zero_add] at this
    rw [← this]; exact mt trailingCoeff_eq_zero.1 hτ0
  refine ⟨τ, hc, ?_⟩
  have h2 : aeval z τ = 0 := by
    have : aeval z τ₀ = 0 := by rwa [aeval_def]
    rw [hτ, map_mul, map_pow, aeval_X] at this
    exact ((hzu.pow _).mul_right_eq_zero).1 this
  rw [← AdjoinRoot.mk_eq_zero]
  rw [← h2, comp, aeval_def, hom_eval₂]
  congr 1

/-- `σ` with `σ 0 ≠ 0` divides some `τ.comp (X ^ E)` with `τ 0 ≠ 0`. -/
lemma exists_dvd_comp_X_pow (σ : K[X]) (h0 : σ.coeff 0 ≠ 0) (E : ℕ) :
    ∃ τ : K[X], τ.coeff 0 ≠ 0 ∧ σ ∣ τ.comp (X ^ E) := by
  have hσ : σ ≠ 0 := fun h => h0 (by simp [h])
  have hl : σ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hσ
  have hm : (C σ.leadingCoeff⁻¹ * σ).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hl]
  obtain ⟨τ, hτ, hd⟩ := exists_dvd_comp_X_pow_monic _ hm
    (by rw [coeff_C_mul]; exact mul_ne_zero (inv_ne_zero hl) h0) E
  exact ⟨τ, hτ, (dvd_mul_left σ _).trans hd⟩

end VerifiedRisch.R2
