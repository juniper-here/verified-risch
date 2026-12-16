import VerifiedRisch.SeidFin

/-!
# Bronstein's pole bound at a normal finite place

For a place `v` of `L` above an irreducible `p₀ ∈ K[X]` with `p₀ ∤ p₀′` (a *normal* place),
a solution `Z` of `Z′ + f Z = G` can only have a pole of order bounded by the poles of `G`,
unless `f` has a simple pole there and `−m/r` is a root of the indicial equation.
The argument uses Seidenberg's theorem in the form `logDeriv_place` (`SeidFin`).
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L]
  [Algebra K[X] L] [Differential L] [FaithfulSMul K[X] L]

attribute [local instance] algKL towerKL

local notation "BF" => integralClosure K[X] L
local notation "ιBF" => algebraMap (integralClosure K[X] L) L
local notation "alg" => algebraMap K[X] L

variable [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]
  (v : HeightOneSpectrum (integralClosure K[X] L))

/-- Non-zero constants are units at every place. -/
lemma val_const {c : K} (hc : c ≠ 0) : v.valuation L (alg (C c)) = 1 := by
  have h1 : v.valuation L (alg (C c)) ≤ 1 := v.valuation_le_one (K := L) (algebraMap K[X] BF (C c))
  have h2 : v.valuation L (alg (C c⁻¹)) ≤ 1 :=
    v.valuation_le_one (K := L) (algebraMap K[X] BF (C c⁻¹))
  have h3 : v.valuation L (alg (C c)) * v.valuation L (alg (C c⁻¹)) = 1 := by
    rw [← Valuation.map_mul, ← map_mul, ← C_mul, mul_inv_cancel₀ hc, C_1, map_one,
      Valuation.map_one]
  refine le_antisymm h1 ?_
  by_contra h
  push Not at h
  have := mul_lt_one_of_lt_of_le h h2
  rw [h3] at this; exact lt_irrefl _ this

lemma val_intCast {m : ℤ} (hm : m ≠ 0) : v.valuation L (m : L) = 1 := by
  have : (m : L) = alg (C (m : K)) := by simp
  rw [this]; exact val_const v (by exact_mod_cast hm)

variable [Module.Finite K[X] (integralClosure K[X] L)] (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
  (p0 : K[X]) (hp0 : p0 ≠ 0) (hv : algebraMap K[X] (integralClosure K[X] L) p0 ∈ v.asIdeal)
  (r : ℤ) (hr : v.valuation L (algebraMap K[X] L p0) = exp (-r))
include hD hp0 hv hr

lemma order_identity {Z : L} (hZ0 : Z ≠ 0) (m : ℤ) (hm : v.valuation L Z = exp (-m)) :
    ∃ A : L, v.valuation L A < 1 ∧
      r * (alg p0 * logDeriv Z) = A + m * alg (implicitDeriv w p0) := by
  have hp0' : alg p0 ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hp0
  refine ⟨_, logDeriv_place w hD p0 hp0 v hv r m hr hZ0 hm, ?_⟩
  rw [← hD, logDeriv, logDeriv]
  field_simp
  ring

/-- **At a normal place, `p₀ Z′/Z` is a unit** when `Z` has a zero or a pole. -/
theorem normal_logDeriv {Z : L} (hZ0 : Z ≠ 0) (m : ℤ) (hm : v.valuation L Z = exp (-m))
    (hm0 : m ≠ 0) (hr0 : r ≠ 0) (hnorm : v.valuation L (alg (implicitDeriv w p0)) = 1) :
    v.valuation L (alg p0 * logDeriv Z) = 1 := by
  obtain ⟨A, hA, hid⟩ := order_identity v w hD p0 hp0 hv r hr hZ0 m hm
  have h1 : v.valuation L ((m : L) * alg (implicitDeriv w p0)) = 1 := by
    rw [Valuation.map_mul, val_intCast v hm0, hnorm, one_mul]
  have h2 : v.valuation L (A + m * alg (implicitDeriv w p0)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact hA), h1]
  rw [← hid, Valuation.map_mul, val_intCast v hr0, one_mul] at h2
  exact h2

/-- **The residue condition**: if `p₀ (Z′/Z + f)` lies in the maximal ideal, so does
`m p₀′ + r p₀ f`. -/
theorem resid_cond {Z : L} (hZ0 : Z ≠ 0) (m : ℤ) (hm : v.valuation L Z = exp (-m)) (f : L)
    (h : v.valuation L (alg p0 * (logDeriv Z + f)) < 1) :
    v.valuation L (m * alg (implicitDeriv w p0) + r * (alg p0 * f)) < 1 := by
  obtain ⟨A, hA, hid⟩ := order_identity v w hD p0 hp0 hv r hr hZ0 m hm
  have : (m : L) * alg (implicitDeriv w p0) + r * (alg p0 * f) =
      r * (alg p0 * (logDeriv Z + f)) - A := by linear_combination -hid
  rw [this]
  refine Valuation.map_sub_lt _ ?_ hA
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [Valuation.map_mul, val_intCast v hr0, one_mul]; exact h

omit hD hp0 hr in
lemma val_poly_unit (hcomap : ∀ q : K[X], algebraMap K[X] (integralClosure K[X] L) q ∈ v.asIdeal ↔
    p0 ∣ q) {q : K[X]} (hq : ¬ p0 ∣ q) : v.valuation L (alg q) = 1 :=
  (v.valuation_eq_one_iff_notMem (K := L)).2 fun h ↦ hq ((hcomap q).1 h)

omit hD hp0 in
lemma val_poly (hcomap : ∀ q : K[X], algebraMap K[X] (integralClosure K[X] L) q ∈ v.asIdeal ↔
    p0 ∣ q) (k : ℕ) {q : K[X]} (hq : ¬ p0 ∣ q) :
    v.valuation L (alg (p0 ^ k * q)) = exp (-(k * r)) := by
  rw [map_mul, map_pow, Valuation.map_mul, map_pow, hr, val_poly_unit v p0 hv hcomap hq, mul_one,
    ← exp_nsmul]
  congr 1; simp only [nsmul_eq_mul]; ring

/-- **Bronstein's pole bound at a normal place.** Let `Z′ + f Z = G` with `f = fa / (p₀^kq q̃)`
and `p₀^kH h̃ · G` integral at `v`, where `v(p₀) = e^{-r}` and `Z` has order `m`. Then `m ≥ 0`,
or `m ≥ r (1 − kH)`, or `p₀ ∥ fq` and `p₀ ∣ r fa + m fq′` (the indicial case). -/
theorem pole_bound_normal (hcomap : ∀ q : K[X],
      algebraMap K[X] (integralClosure K[X] L) q ∈ v.asIdeal ↔ p0 ∣ q)
    (hnorm : ¬ p0 ∣ implicitDeriv w p0) (hr0 : 0 < r) (fa qt ht : K[X]) (kq kH : ℕ)
    (hqt : ¬ p0 ∣ qt) (hfa : kq ≠ 0 → ¬ p0 ∣ fa) (hht : ¬ p0 ∣ ht)
    {Z G : L} (hZG : Z′ + alg fa / alg (p0 ^ kq * qt) * Z = G)
    (hG : v.valuation L (alg (p0 ^ kH * ht) * G) ≤ 1)
    (hZ0 : Z ≠ 0) (m : ℤ) (hm : v.valuation L Z = exp (-m)) :
    0 ≤ m ∨ r * (1 - kH) ≤ m ∨
      (kq = 1 ∧ p0 ∣ C (r : K) * fa + C (m : K) * implicitDeriv w (p0 ^ kq * qt)) := by
  rcases le_or_gt 0 m with h | hm0
  · exact Or.inl h
  right
  have hp0' : alg p0 ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hp0
  have hqt0 : alg qt ≠ 0 := fun h ↦ hqt (by
    rw [(map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).1 h]; exact dvd_zero _)
  set f := alg fa / alg (p0 ^ kq * qt) with hf
  have hL := normal_logDeriv v w hD p0 hp0 hv r hr hZ0 m hm hm0.ne hr0.ne'
    (val_poly_unit v p0 hv hcomap hnorm)
  -- `p₀ H G = H Z · p₀ (Z′/Z + f)`
  have hGZ : alg p0 * (alg (p0 ^ kH * ht) * G) =
      alg (p0 ^ kH * ht) * Z * (alg p0 * (logDeriv Z + f)) := by
    rw [← hZG, logDeriv]; field_simp
  have hvH := val_poly v p0 hv r hr hcomap kH hht
  have hle : v.valuation L (alg (p0 ^ kH * ht) * Z * (alg p0 * (logDeriv Z + f))) ≤ exp (-r) := by
    rw [← hGZ, Valuation.map_mul, hr]
    exact mul_le_of_le_one_right' hG
  rw [Valuation.map_mul, Valuation.map_mul, hvH, hm, ← exp_add] at hle
  have key : ∀ s : ℤ, 0 ≤ s → v.valuation L (alg p0 * (logDeriv Z + f)) = exp s →
      r * (1 - kH) ≤ m := fun s hs hS ↦ by
    rw [hS, ← exp_add, exp_le_exp] at hle
    nlinarith
  have hsplit : alg p0 * (logDeriv Z + f) = alg p0 * logDeriv Z + alg p0 * f := by ring
  have hvp : v.valuation L (alg p0) < 1 := by rw [hr, ← exp_zero, exp_lt_exp]; omega
  rcases Nat.eq_zero_or_pos kq with hk0 | hkpos
  · -- `f` is integral
    have hvf : v.valuation L (alg p0 * f) < 1 := by
      rw [Valuation.map_mul, hf, map_div₀, hk0, pow_zero, one_mul,
        val_poly_unit v p0 hv hcomap hqt, div_one]
      exact mul_lt_one_of_lt_of_le hvp (v.valuation_le_one (K := L) (algebraMap K[X] _ fa))
    refine Or.inl (key 0 le_rfl ?_)
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (by rw [hL]; exact hvf), hL, exp_zero]
  have hfa' := hfa hkpos.ne'
  have hvf : v.valuation L (alg p0 * f) = exp ((kq - 1 : ℤ) * r) := by
    rw [Valuation.map_mul, hf, map_div₀, val_poly v p0 hv r hr hcomap kq hqt,
      val_poly_unit v p0 hv hcomap hfa', hr, one_div, ← exp_neg, ← exp_add]
    congr 1; ring
  rcases Nat.lt_or_ge 1 kq with hk2 | hk1
  · -- a pole of order at least two
    refine Or.inl (key ((kq - 1 : ℤ) * r) (by nlinarith) ?_)
    rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by
      rw [hL, hvf, ← exp_zero, exp_lt_exp]; nlinarith), hvf]
  · -- a simple pole
    have hk : kq = 1 := by omega
    rw [hk, Nat.cast_one, sub_self, zero_mul, exp_zero] at hvf
    have hS : v.valuation L (alg p0 * (logDeriv Z + f)) ≤ 1 := by
      rw [hsplit]
      exact (Valuation.map_add _ _ _).trans (max_le hL.le hvf.le)
    rcases hS.lt_or_eq with hlt | heq
    · right
      refine ⟨hk, ?_⟩
      have h1 := resid_cond v w hD p0 hp0 hv r hr hZ0 m hm f hlt
      have hpf : alg p0 * f = alg fa / alg qt := by
        rw [hf, hk, pow_one, map_mul]; field_simp
      set P := C (m : K) * implicitDeriv w p0 * qt + C (r : K) * fa with hP
      have hPe : alg P = (m * alg (implicitDeriv w p0) + r * (alg p0 * f)) * alg qt := by
        rw [hpf, hP]; simp only [map_add, map_mul, map_intCast]
        field_simp
      have hPv : v.valuation L (alg P) < 1 := by
        rw [hPe, Valuation.map_mul, val_poly_unit v p0 hv hcomap hqt, mul_one]; exact h1
      have hPmem : algebraMap K[X] BF P ∈ v.asIdeal := by
        rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
        exact hPv
      have hdP := (hcomap P).1 hPmem
      rw [hk, pow_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have : C (r : K) * fa + C (m : K) * (p0 * implicitDeriv w qt + qt * implicitDeriv w p0) =
          P + p0 * (C (m : K) * implicitDeriv w qt) := by rw [hP]; ring
      rw [this]
      exact dvd_add hdP (dvd_mul_right _ _)
    · exact Or.inl (key 0 le_rfl (by rw [heq, exp_zero]))

end VerifiedRisch.R2
