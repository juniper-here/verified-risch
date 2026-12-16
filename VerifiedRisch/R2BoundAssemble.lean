import VerifiedRisch.R2BoundT
import VerifiedRisch.R2Normal

/-!
# Bronstein's denominator bound at all finite places

`val_QZ_le_one`: with `Q = D F^Bi tᵘ` (exponential) or `D F^Bi` (primitive), `Q Z` is integral at
every finite place, for every solution `Z` of `Z′ + (fa/fq) Z = G` with `H G` integral, as soon as
`D`, `F`, `Bi` and `μ` meet the per-place conditions of `val_mul_le_one_of_normal` and
`val_mul_le_one_at_t`. `isIntegral_QZ`: hence `Q Z` lies in the integral closure of `K[t]`.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L]
  [Algebra K[X] L] [Differential L] [FaithfulSMul K[X] L]

attribute [local instance] algKL towerKL

local notation "alg" => algebraMap K[X] L

variable [IsDedekindDomain (integralClosure K[X] L)] [Module.Finite K[X] (integralClosure K[X] L)]
  [IsFractionRing (integralClosure K[X] L) L]

omit [Differential K] [CharZero K] in
lemma dvd_iff_of_dvd_X {p0 : K[X]} (hp : Irreducible p0) (hX : p0 ∣ X) (q : K[X]) :
    p0 ∣ q ↔ X ∣ q := by
  exact (hp.associated_of_dvd irreducible_X hX).dvd_iff_dvd_left

/-- **The denominator bound at every finite place.** -/
theorem val_QZ_le_one (η : K) (exp : Bool)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (implicitDeriv (if exp then C η * X else C η) p))
    (hW : NoNewConst (if exp then C η * X else C η))
    {fa fq H D F : K[X]} (Bi μ : ℕ) (hcop : IsCoprime fa fq) (hfq : fq ≠ 0) (hH : H ≠ 0)
    (hD0 : D ≠ 0) (hF0 : F ≠ 0)
    (hD1 : ∀ p0 : K[X], Irreducible p0 → (exp = true → ¬ p0 ∣ X) →
      ∀ k : ℕ, p0 ^ (k + 1) ∣ H → p0 ^ k ∣ D)
    (hF1 : ∀ p0 : K[X], Irreducible p0 → (exp = true → ¬ p0 ∣ X) → p0 ∣ fq → ∀ a b : ℤ, 0 < a →
      p0 ∣ C (a : K) * fa + C (b : K) * implicitDeriv (if exp then C η * X else C η) fq →
      -b ≤ a * Bi ∧ p0 ∣ F)
    (res : Option (ℤ × List ℚ × K))
    (hres : exp = true → ¬ X ∣ fq → LogDerivRelSpec (-(fa.coeff 0 / fq.coeff 0)) [η] res)
    (hμ1 : exp = true → ∀ k : ℕ, X ^ k ∣ H → k ≤ μ)
    (hμ2 : exp = true → ∀ x, res = some x → x.2.1.headD 0 / (x.1 : ℚ) < 0 →
      -(x.2.1.headD 0 / (x.1 : ℚ)) < μ)
    {Z G : L} (hZG : Z′ + alg fa / alg fq * Z = G)
    (hHG : ∀ v : HeightOneSpectrum (integralClosure K[X] L), v.valuation L (alg H * G) ≤ 1)
    (v : HeightOneSpectrum (integralClosure K[X] L)) :
    v.valuation L (alg (D * F ^ Bi * (if exp then X ^ μ else 1)) * Z) ≤ 1 := by
  obtain ⟨p0, hp, hcomap⟩ := exists_prime_below v
  by_cases hsp : exp = true ∧ p0 ∣ X
  · -- the place `t` of an exponential level
    obtain ⟨rfl, hX⟩ := hsp
    have hcX : ∀ q : K[X], algebraMap K[X] (integralClosure K[X] L) q ∈ v.asIdeal ↔ X ∣ q :=
      fun q ↦ (hcomap q).trans (dvd_iff_of_dvd_X hp hX q)
    have hη : ∀ (j : ℤ) (y : K), j ≠ 0 → y ≠ 0 → logDeriv y ≠ j * η := by
      simpa using (noNewConst_exp_iff η).1 (by simpa using hW)
    have h := val_mul_le_one_at_t η (by simpa using hD) hη v hcX
      (fun h h' ↦ irreducible_X.not_isUnit (hcop.isUnit_of_dvd' h' h)) hfq hH res (hres rfl) hZG
      (hHG v) μ (hμ1 rfl) (hμ2 rfl)
    rw [show (if true = true then X ^ μ else 1 : K[X]) = X ^ μ from rfl,
      map_mul (algebraMap K[X] L), mul_assoc (alg (D * F ^ Bi)), Valuation.map_mul]
    exact mul_le_one'
      (v.valuation_le_one (K := L) (algebraMap K[X] (integralClosure K[X] L) (D * F ^ Bi))) h
  · -- a normal place
    have hnX : exp = true → ¬ p0 ∣ X := fun he hX ↦ hsp ⟨he, hX⟩
    have hnorm : ¬ p0 ∣ implicitDeriv (if exp then C η * X else C η) p0 := by
      cases exp
      · simpa using normal_of_noNewConst_prim η (by simpa using hW) hp
      · have hX' : ¬ X ∣ p0 := fun h ↦ hnX rfl (irreducible_X.associated_of_dvd hp h).symm.dvd
        simpa using normal_of_noNewConst_exp η (by simpa using hW) hp hX'
    have hQ0 : D * F ^ Bi * (if exp then X ^ μ else 1) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hD0 (pow_ne_zero _ hF0)) ?_
      split_ifs <;> simp
    refine val_mul_le_one_of_normal v _ hD hp hcomap hnorm hcop hfq hH hQ0 hZG (hHG v)
      (fun k hk ↦ (hD1 p0 hp hnX k hk).trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
      fun hpq _ a b ha hdv ↦ ?_
    obtain ⟨hb, hpF⟩ := hF1 p0 hp hnX hpq a b ha hdv
    exact ⟨Bi, hb, (pow_dvd_pow_of_dvd hpF Bi).trans
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)⟩

/-- **Bronstein's denominator bound**: `Q Z` is integral over `K[t]`. -/
theorem QZ_mem_integralClosure (η : K) (exp : Bool)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (implicitDeriv (if exp then C η * X else C η) p))
    (hW : NoNewConst (if exp then C η * X else C η))
    {fa fq H D F : K[X]} (Bi μ : ℕ) (hcop : IsCoprime fa fq) (hfq : fq ≠ 0) (hH : H ≠ 0)
    (hD0 : D ≠ 0) (hF0 : F ≠ 0)
    (hD1 : ∀ p0 : K[X], Irreducible p0 → (exp = true → ¬ p0 ∣ X) →
      ∀ k : ℕ, p0 ^ (k + 1) ∣ H → p0 ^ k ∣ D)
    (hF1 : ∀ p0 : K[X], Irreducible p0 → (exp = true → ¬ p0 ∣ X) → p0 ∣ fq → ∀ a b : ℤ, 0 < a →
      p0 ∣ C (a : K) * fa + C (b : K) * implicitDeriv (if exp then C η * X else C η) fq →
      -b ≤ a * Bi ∧ p0 ∣ F)
    (res : Option (ℤ × List ℚ × K))
    (hres : exp = true → ¬ X ∣ fq → LogDerivRelSpec (-(fa.coeff 0 / fq.coeff 0)) [η] res)
    (hμ1 : exp = true → ∀ k : ℕ, X ^ k ∣ H → k ≤ μ)
    (hμ2 : exp = true → ∀ x, res = some x → x.2.1.headD 0 / (x.1 : ℚ) < 0 →
      -(x.2.1.headD 0 / (x.1 : ℚ)) < μ)
    {Z G : L} (hZG : Z′ + alg fa / alg fq * Z = G)
    (hHG : ∀ v : HeightOneSpectrum (integralClosure K[X] L), v.valuation L (alg H * G) ≤ 1) :
    alg (D * F ^ Bi * (if exp then X ^ μ else 1)) * Z ∈
      (algebraMap (integralClosure K[X] L) L).range :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one L _ fun v ↦
    val_QZ_le_one η exp hD hW Bi μ hcop hfq hH hD0 hF0 hD1 hF1 res hres hμ1 hμ2 hZG hHG v

end VerifiedRisch.R2
