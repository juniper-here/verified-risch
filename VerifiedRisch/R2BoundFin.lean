import VerifiedRisch.R2BoundPlace

/-!
# Bronstein's denominator bound at the normal places

`val_mul_le_one_of_normal`: at a place `v` over an irreducible normal `p₀`, `Q Z` is integral for
a solution `Z` of `Z′ + (fa/fq) Z = G` with `H G` integral, as soon as `Q` contains `p₀ᵏ` whenever
`H` contains `p₀ᵏ⁺¹`, and enough `p₀` to clear the indicial roots at a simple pole of `fa/fq`.
`exists_prime_below` and `exists_ram` give the `p₀` and the ramification index of a place.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L]
  [Algebra K[X] L] [Differential L] [FaithfulSMul K[X] L]

attribute [local instance] algKL towerKL

local notation "alg" => algebraMap K[X] L

variable [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  (v : HeightOneSpectrum (integralClosure K[X] L))
  [Module.Finite K[X] (integralClosure K[X] L)] (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
  (p0 : K[X]) (hp0 : p0 ≠ 0) (hv : algebraMap K[X] (integralClosure K[X] L) p0 ∈ v.asIdeal)
  (r : ℤ) (hr : v.valuation L (algebraMap K[X] L p0) = exp (-r))

omit [Module.Finite K[X] (integralClosure K[X] L)] in
/-- Every place of `L` lies over an irreducible polynomial. -/
lemma exists_prime_below : ∃ p0 : K[X], Irreducible p0 ∧
    ∀ q : K[X], algebraMap K[X] (integralClosure K[X] L) q ∈ v.asIdeal ↔ p0 ∣ q := by
  set I := v.asIdeal.under K[X] with hI
  have hIne : I ≠ ⊥ := fun h ↦ v.ne_bot (Ideal.eq_bot_of_under_eq_bot h)
  have hpr := Submodule.IsPrincipal.prime_generator_of_isPrime I hIne
  exact ⟨_, hpr.irreducible, fun q ↦ Submodule.IsPrincipal.mem_iff_generator_dvd I⟩

omit [Module.Finite K[X] (integralClosure K[X] L)] in
/-- The ramification index `r > 0` of a place over `p₀`. -/
lemma exists_ram (p0 : K[X]) (hp0 : p0 ≠ 0)
    (hv : algebraMap K[X] (integralClosure K[X] L) p0 ∈ v.asIdeal) :
    ∃ r : ℤ, 0 < r ∧ v.valuation L (algebraMap K[X] L p0) = exp (-r) := by
  have hlt : v.valuation L (algebraMap K[X] L p0) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) v _).2 hv
  have hne : v.valuation L (algebraMap K[X] L p0) ≠ 0 :=
    (Valuation.ne_zero_iff _).2
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hp0)
  refine ⟨-log (v.valuation L (algebraMap K[X] L p0)), ?_, by rw [neg_neg, exp_log hne]⟩
  rw [← exp_log hne, ← exp_zero, exp_lt_exp] at hlt
  omega

include hD hp0 hv hr in
/-- **The denominator bound at a normal place.** If `Q = p₀^kQ q̃` with `kQ ≥ kH − 1`, and
`kQ` also dominates every rational `−b/a` for which `p₀ ∣ a fa + b fq′` (when `p₀ ∥ fq`), then
`Q Z` is integral at `v`. -/
theorem val_mul_le_one_normal (hcomap : ∀ q : K[X],
      algebraMap K[X] (integralClosure K[X] L) q ∈ v.asIdeal ↔ p0 ∣ q)
    (hnorm : ¬ p0 ∣ implicitDeriv w p0) (hr0 : 0 < r) (fa qt ht : K[X]) (kq kH : ℕ)
    (hqt : ¬ p0 ∣ qt) (hfa : kq ≠ 0 → ¬ p0 ∣ fa) (hht : ¬ p0 ∣ ht)
    {Z G : L} (hZG : Z′ + alg fa / alg (p0 ^ kq * qt) * Z = G)
    (hG : v.valuation L (alg (p0 ^ kH * ht) * G) ≤ 1)
    (kQ : ℕ) (qQ : K[X]) (hqQ : ¬ p0 ∣ qQ) (hQ1 : kH ≤ kQ + 1)
    (hQ2 : kq = 1 → ∀ a b : ℤ, 0 < a →
      p0 ∣ C (a : K) * fa + C (b : K) * implicitDeriv w (p0 ^ kq * qt) → -b ≤ a * kQ) :
    v.valuation L (alg (p0 ^ kQ * qQ) * Z) ≤ 1 := by
  rcases eq_or_ne Z 0 with rfl | hZ0
  · simp
  have hne : v.valuation L Z ≠ 0 := (Valuation.ne_zero_iff _).2 hZ0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v.valuation L Z = exp (-m) :=
    ⟨-(log (v.valuation L Z)), by rw [neg_neg, exp_log hne]⟩
  rw [Valuation.map_mul, val_poly v p0 hv r hr hcomap kQ hqQ, hm, ← exp_add, ← exp_zero,
    exp_le_exp]
  rcases pole_bound_normal v w hD p0 hp0 hv r hr hcomap hnorm hr0 fa qt ht kq kH hqt hfa hht
    hZG hG hZ0 m hm with h | h | ⟨hk, hdv⟩
  · nlinarith
  · have : (kH : ℤ) ≤ kQ + 1 := by exact_mod_cast hQ1
    nlinarith
  · have := hQ2 hk r m hr0 hdv
    linarith

omit [Differential K] [CharZero K] in
lemma le_of_pow_dvd {p0 q : K[X]} (hp0 : p0 ≠ 0) {j k : ℕ} (hq : ¬ p0 ∣ q)
    (h : p0 ^ j ∣ p0 ^ k * q) : j ≤ k := by
  by_contra hjk
  have h1 : p0 ^ (k + 1) ∣ p0 ^ k * q := (pow_dvd_pow p0 (by omega)).trans h
  rw [pow_succ] at h1
  exact hq ((mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).1 h1)

include hD in
/-- **The denominator bound at a normal place**, for polynomials: `Q` must contain `p₀^(k−1)`
whenever `H` contains `p₀^k`, and enough of `p₀` to clear every indicial root at a simple pole
of `fa / fq`. -/
theorem val_mul_le_one_of_normal {p0 : K[X]} (hp : Irreducible p0)
    (hcomap : ∀ q : K[X], algebraMap K[X] (integralClosure K[X] L) q ∈ v.asIdeal ↔ p0 ∣ q)
    (hnorm : ¬ p0 ∣ implicitDeriv w p0) {fa fq H Q : K[X]} (hcop : IsCoprime fa fq)
    (hfq : fq ≠ 0) (hH : H ≠ 0) (hQ : Q ≠ 0) {Z G : L} (hZG : Z′ + alg fa / alg fq * Z = G)
    (hHG : v.valuation L (alg H * G) ≤ 1) (hQ1 : ∀ k : ℕ, p0 ^ (k + 1) ∣ H → p0 ^ k ∣ Q)
    (hQ2 : p0 ∣ fq → ¬ p0 ^ 2 ∣ fq → ∀ a b : ℤ, 0 < a →
      p0 ∣ C (a : K) * fa + C (b : K) * implicitDeriv w fq → ∃ k : ℕ, -b ≤ a * k ∧ p0 ^ k ∣ Q) :
    v.valuation L (alg Q * Z) ≤ 1 := by
  have hp0 := hp.ne_zero
  have hv : algebraMap K[X] (integralClosure K[X] L) p0 ∈ v.asIdeal := (hcomap p0).2 dvd_rfl
  obtain ⟨r, hr0, hr⟩ := exists_ram v p0 hp0 hv
  obtain ⟨kq, qt, hqt, rfl⟩ := WfDvdMonoid.max_power_factor hfq hp
  obtain ⟨kH, ht, hht, rfl⟩ := WfDvdMonoid.max_power_factor hH hp
  obtain ⟨kQ, qQ, hqQ, rfl⟩ := WfDvdMonoid.max_power_factor hQ hp
  have hfa : kq ≠ 0 → ¬ p0 ∣ fa := fun hk hd ↦ hp.not_isUnit (hcop.isUnit_of_dvd' hd
    (dvd_mul_of_dvd_left (dvd_pow_self p0 hk) _))
  refine val_mul_le_one_normal v w hD p0 hp0 hv r hr hcomap hnorm hr0 fa qt ht kq kH hqt hfa hht
    hZG hHG kQ qQ hqQ ?_ ?_
  · rcases Nat.eq_zero_or_pos kH with h0 | hpos
    · omega
    have := hQ1 (kH - 1) (by rw [Nat.sub_add_cancel hpos]; exact dvd_mul_right _ _)
    have := le_of_pow_dvd hp0 hqQ this
    omega
  · intro hk a b ha hdv
    subst hk
    have h2 : ¬ p0 ^ 2 ∣ p0 ^ 1 * qt := fun h ↦ by
      have := le_of_pow_dvd hp0 hqt h; omega
    obtain ⟨k, hkb, hkQ⟩ := hQ2 (dvd_mul_of_dvd_left (by simp) _) h2 a b ha hdv
    have := le_of_pow_dvd hp0 hqQ hkQ
    have : (k : ℤ) ≤ kQ := by exact_mod_cast this
    nlinarith

end VerifiedRisch.R2
