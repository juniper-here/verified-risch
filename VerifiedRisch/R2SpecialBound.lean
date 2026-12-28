import VerifiedRisch.R2Rel2
import VerifiedRisch.R2PrimK
import VerifiedRisch.ExpSpecBound

/-!
# The order of a solution at a special place, for a coefficient on the curve

`F` is a finite extension of `K(X)` with `X ∣ X′`, and `v` a place over `X`. A solution of `y′ + a y = g` with `a` regular at `v` either has
`val y ≤ val g · val(X)⁻ᵏ`, or `y^e X^{-i}`, a unit at `v`, satisfies a logarithmic-derivative relation with the coefficient `e a + i X′/X`.
Its trace (`trace_rel_el`) is a relation over `K` that contains the coefficients at `X = 0` of `Tr(E a)`, for a cut-off `E` that is close to `1` at `v` and
to `0` at the other places over `X` (`special_rel`).

* `special_exp`: `X′ = c X`; the order is read off `logDerivRel` for the value `f₀` of `Tr(E a)` at `0`.
* `special_prim`: `X′ = c X²`; it is read off `K`'s `prde` (`primK`) for the coefficient `f₁` of `X`.
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  [IsDedekindDomain (integralClosure K[X] F)] [IsFractionRing (integralClosure K[X] F) F]
  [Differential K] [CharZero K] [Differential F] [Module.Finite K[X] (integralClosure K[X] F)]
  (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] F p)′ = algebraMap K[X] F (implicitDeriv w p))
  (c0 : K[X]) (hc0 : implicitDeriv w X = X * c0)
  {Kz : Type*} [Field Kz] [Algebra K[X] Kz] [IsFractionRing K[X] Kz] [Algebra Kz F] [IsScalarTower K[X] Kz F]

local notation "BI" => integralClosure K[X] F
local notation "ιB" => algebraMap (integralClosure K[X] F) F
local notation "aX" => algebraMap K[X] (integralClosure K[X] F) X
local notation "alg" => algebraMap K[X] F
local notation "ι" => algebraMap K[X] Kz

omit [Differential K] [CharZero K] [Differential F] [Module.Finite K[X] (integralClosure K[X] F)] in
/-- A fraction in `K(X)` whose denominator is a unit at `0`. -/
lemma val_of_mul_eq (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {m : ℕ} {s g : K[X]} {T : Kz} (hs : s.coeff 0 ≠ 0)
    (h : ι s * T = ι (X ^ m * g)) : v.valuation F (algebraMap Kz F T) ≤ v.valuation F (alg X) ^ m := by
  have hs1 : v.valuation F (alg s) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := F)).2 (mt (mem_iff_X_dvd v hv s).1 (mt X_dvd_iff.1 hs))
  have h1 := congrArg (fun x ↦ v.valuation F (algebraMap Kz F x)) h
  simp only [map_mul (algebraMap Kz F), ← IsScalarTower.algebraMap_apply, Valuation.map_mul, hs1, one_mul] at h1
  rw [h1, map_mul, map_pow, Valuation.map_mul, map_pow]
  exact mul_le_of_le_one_right' (v.valuation_le_one (K := F) (algebraMap K[X] BI g))

/-- From an order `i` with `|i| ≤ e B` to the bound of the value. -/
lemma val_le_of_order {vy vX : ℤᵐ⁰} {i : ℤ} {e d B : ℕ} {q : ℚ} (hd : 0 < d) (he : 0 < e) (hy : vy = exp (-i)) (hX : vX = exp (-(e : ℤ)))
    (hq : q = (i * d : ℤ) / (e : ℤ) ∨ q = -(i * d : ℤ) / (e : ℤ)) (hB : |q| ≤ B) : vy ≤ (vX ^ B)⁻¹ := by
  have h1 : |((i * d : ℤ) : ℚ)| ≤ B * e := by
    have he' : (0 : ℚ) < (e : ℤ) := by exact_mod_cast he
    have h2 : |q| = |((i * d : ℤ) : ℚ)| / (e : ℤ) := by
      rcases hq with rfl | rfl
      · rw [abs_div, abs_of_pos he']
      · rw [abs_div, abs_neg, abs_of_pos he']
    rw [h2, div_le_iff₀ he'] at hB
    exact_mod_cast hB
  have h2 : |i * d| ≤ (B * e : ℤ) := by exact_mod_cast h1
  have h3 : -i ≤ B * e := by
    rcases le_or_gt 0 i with hi | hi
    · have : (0 : ℤ) ≤ B * e := by positivity
      omega
    · have h4 := neg_le_of_abs_le h2
      have : i * d ≤ i := by nlinarith
      linarith
  rw [hy, hX, ← exp_nsmul, ← exp_neg, exp_le_exp]
  simpa using h3

include hD hc0

/-- **The relation for the order at a special place.** `f` is the expansion of `Tr(E a)` at `X = 0`. -/
theorem special_rel (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) (k : ℕ) (hck : X ^ k ∣ c0) {y a E : F} (hy : y ≠ 0)
    (ha : v.valuation F a ≤ 1) (hg : v.valuation F (y′ + a * y) < v.valuation F y * v.valuation F (alg X) ^ k)
    (hE1 : v.valuation F (E - 1) < v.valuation F (alg X) ^ k)
    (hE2 : ∀ w' ∈ placesX (K := K) (F := F), w' ≠ v →
      w'.valuation F E < w'.valuation F (alg X) ^ k ∧ w'.valuation F (E * a) < w'.valuation F (alg X) ^ k)
    {f : K[X]} (hf : v.valuation F (algebraMap Kz F (Algebra.trace Kz F (E * a)) - alg f) ≤ v.valuation F (alg X) ^ (k + 1)) :
    ∃ (e d : ℕ) (i : ℤ) (P : K[X]), 0 < e ∧ 0 < d ∧ P.coeff 0 ≠ 0 ∧ v.valuation F y = exp (-i) ∧ v.valuation F (alg X) = exp (-(e : ℤ)) ∧
      X ^ (k + 1) ∣ implicitDeriv w P + (C (e : K) * f + C ((i : K) * d) * c0) * P := by
  have hX0 : alg X ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] F)).2 X_ne_zero
  have hX1 : v.valuation F (alg X) < 1 := (v.valuation_lt_one_iff_mem (K := F) aX).2 hv
  have hpol : ∀ (w' : HeightOneSpectrum BI) (p : K[X]), w'.valuation F (alg p) ≤ 1 := fun w' p ↦
    w'.valuation_le_one (K := F) (algebraMap K[X] BI p)
  have hXk : ∀ w' : HeightOneSpectrum BI, w'.valuation F (alg X) ^ k ≤ 1 := fun w' ↦ pow_le_one₀ zero_le (hpol w' X)
  obtain ⟨e, he⟩ := exists_val_X (F := F) v
  change v.valuation F (alg X) = _ at he
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · rw [he] at hX1; simp at hX1
    · exact h
  have hvy : v.valuation F y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  obtain ⟨i, hi⟩ : ∃ i : ℤ, v.valuation F y = exp (-i) := ⟨-log (v.valuation F y), by rw [neg_neg, exp_log hvy]⟩
  have hc0' : alg c0 = logDeriv (alg X) := by
    rw [logDeriv, hD, hc0, map_mul, mul_div_cancel_left₀ _ hX0]
  -- the unit
  set u := y ^ e * alg X ^ (-i)
  have hu : v.valuation F u = 1 := by
    rw [Valuation.map_mul, map_pow, map_zpow₀, hi, he, ← exp_nsmul, ← exp_zsmul, ← exp_add]
    rw [show e • -i + -i • -(e : ℤ) = 0 by simp; ring, exp_zero]
  have hlu : logDeriv u = e * logDeriv y - i * alg c0 := by
    rw [logDeriv_mul _ _ (pow_ne_zero _ hy) (zpow_ne_zero _ hX0), logDeriv_pow, VerifiedRisch.logDeriv_zpow' _ hX0, hc0']
    push_cast; ring
  set A := alg (C (e : K)) * a + alg (C (i : K) * c0)
  have hA : ∀ w' : HeightOneSpectrum BI, w'.valuation F a ≤ 1 → w'.valuation F A ≤ 1 := fun w' h ↦
    (Valuation.map_add _ _ _).trans (max_le (by rw [Valuation.map_mul]; exact mul_le_one' (hpol _ _) h) (hpol _ _))
  have hrel : v.valuation F (logDeriv u + A) < v.valuation F (alg X) ^ k := by
    have h1 : logDeriv u + A = alg (C (e : K)) * ((y′ + a * y) / y) := by
      rw [hlu, logDeriv]; simp only [A, map_mul, map_natCast, map_intCast]; field_simp; ring
    rw [h1, Valuation.map_mul, map_div₀]
    refine (mul_le_of_le_one_left' (hpol _ _)).trans_lt ((div_lt_iff₀ (zero_lt_iff.2 hvy)).2 ?_)
    exact hg.trans_eq (mul_comm _ _)
  have hEA : ∀ w' ∈ placesX (K := K) (F := F), w' ≠ v → w'.valuation F (E * A) < w'.valuation F (alg X) ^ k := fun w' hw' hne ↦ by
    obtain ⟨h1, h2⟩ := hE2 w' hw' hne
    rw [show E * A = alg (C (e : K)) * (E * a) + alg (C (i : K) * c0) * E by simp only [A]; ring]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_) <;> rw [Valuation.map_mul]
    · exact (mul_le_of_le_one_left' (hpol _ _)).trans_lt h2
    · exact (mul_le_of_le_one_left' (hpol _ _)).trans_lt h1
  obtain ⟨s, P, g, hs, hP, h⟩ := trace_rel_el w hD c0 hc0 Kz v hv k hu (hA v ha) hrel hE1 hEA
  obtain ⟨d, s', g', hd, hs', h'⟩ := trace_near_idem w hD c0 hc0 Kz v hv (hE1.trans_le (hXk v))
    fun w' hw' hne ↦ (hE2 w' hw' hne).1.trans_le (hXk w')
  refine ⟨e, d, i, P, he0, hd, hP, hi, he, X_pow_dvd_of_val v hv ?_⟩
  -- both relations at `v`
  have h1 := val_of_mul_eq (F := F) v hv hs h
  have h2 : v.valuation F (algebraMap Kz F (Algebra.trace Kz F E - ι (C (d : K)))) ≤ v.valuation F (alg X) ^ 1 :=
    val_of_mul_eq v hv (g := g') hs' (by rw [mul_sub, h', ← map_mul, ← map_sub]; congr 1; ring)
  have hP1 : v.valuation F (alg P) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := F)).2 (mt (mem_iff_X_dvd v hv P).1 (mt X_dvd_iff.1 hP))
  have hP0 : alg P ≠ 0 := fun h ↦ by rw [h, map_zero] at hP1; exact zero_ne_one hP1
  have hTr : Algebra.trace Kz F (E * A) = ι (C (e : K)) * Algebra.trace Kz F (E * a) + ι (C (i : K) * c0) * Algebra.trace Kz F E := by
    rw [← smul_eq_mul (ι (C (e : K))), ← smul_eq_mul (ι _) (Algebra.trace Kz F E), ← LinearMap.map_smul, ← LinearMap.map_smul, ← map_add]
    congr 1
    simp only [A, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]; ring
  have h3 : v.valuation F (alg (C (i : K) * c0) * algebraMap Kz F (Algebra.trace Kz F E - ι (C (d : K)))) ≤
      v.valuation F (alg X) ^ (k + 1) := by
    obtain ⟨c1, rfl⟩ := hck
    rw [pow_succ, Valuation.map_mul, show C (i : K) * (X ^ k * c1) = X ^ k * (C (i : K) * c1) by ring, map_mul, map_pow, Valuation.map_mul,
      map_pow]
    refine mul_le_mul' (mul_le_of_le_one_right' (hpol _ _)) (h2.trans_eq (pow_one _))
  have h4 : v.valuation F (alg (C (e : K)) * (algebraMap Kz F (Algebra.trace Kz F (E * a)) - alg f)) ≤ v.valuation F (alg X) ^ (k + 1) := by
    rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' (hpol _ _)).trans hf
  have e1 : alg (implicitDeriv w P + (C (e : K) * f + C ((i : K) * d) * c0) * P) =
      alg P * (algebraMap Kz F (ι (implicitDeriv w P) / ι P + Algebra.trace Kz F (E * A)) -
        alg (C (i : K) * c0) * algebraMap Kz F (Algebra.trace Kz F E - ι (C (d : K))) -
        alg (C (e : K)) * (algebraMap Kz F (Algebra.trace Kz F (E * a)) - alg f)) := by
    rw [hTr]
    simp only [map_add, map_sub, map_mul, map_div₀, ← IsScalarTower.algebraMap_apply]
    field_simp
    ring
  rw [e1, Valuation.map_mul, hP1, one_mul]
  exact (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans (max_le h1 h3)) h4)

section Bounds

variable {c : K} (Kz) in
include hD in
/-- **The bound at a special place with `X′ = c X`.** `f₀` is the value at `0` of `Tr(E a)`, and `B` bounds the rational `q` for which
`-f₀` is `q c` plus a rational multiple of a logarithmic derivative. -/
theorem special_exp (hw : w = C c * X) (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {y a E : F} (ha : v.valuation F a ≤ 1)
    (hE1 : v.valuation F (E - 1) < 1)
    (hE2 : ∀ w' ∈ placesX (K := K) (F := F), w' ≠ v → w'.valuation F E < 1 ∧ w'.valuation F (E * a) < 1) {f0 : K}
    (hf : v.valuation F (algebraMap Kz F (Algebra.trace Kz F (E * a)) - alg (C f0)) ≤ v.valuation F (alg X)) {B : ℕ}
    (hB : ∀ (n j : ℤ) (u : K), n ≠ 0 → u ≠ 0 → n * -f0 = logDeriv u + j * c → |(j : ℚ) / n| ≤ B) :
    v.valuation F y ≤ max (v.valuation F (y′ + a * y)) (v.valuation F (alg X) ^ B)⁻¹ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rcases le_or_gt (v.valuation F y) (v.valuation F (y′ + a * y)) with h | h
  · exact h.trans (le_max_left _ _)
  have hc0 : implicitDeriv w X = X * C c := by rw [implicitDeriv_X, hw, mul_comm]
  obtain ⟨e, d, i, P, he, hd, hP, hi, hX, hdvd⟩ := special_rel w hD (C c) hc0 (Kz := Kz) v hv 0 (by simp) (f := C f0) hy ha (by simpa using h)
    (by simpa using hE1) (by simpa using hE2) (by simpa using hf)
  refine le_max_of_le_right (val_le_of_order hd he hi hX (Or.inl rfl) ?_)
  refine hB e (i * d) (P.coeff 0) (by exact_mod_cast he.ne') hP ?_
  rw [zero_add, pow_one, X_dvd_iff, hw] at hdvd
  simp only [coeff_add, mul_coeff_zero, coeff_C_zero, implicitDeriv, Derivation.coe_add, Derivation.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Derivation.coe_restrictScalars, coeff_X_zero, mul_zero, zero_mul, add_zero, coeff_mapCoeffs] at hdvd
  rw [logDeriv]
  field_simp
  push_cast
  linear_combination -hdvd

variable {c : K} (Kz) in
include hD in
/-- **The bound at a special place with `X′ = c X²`.** `f₀ + f₁ X` is the expansion at `0` of `Tr(E a)`, and `B` bounds the rational `q` for
which `f₁ - q c` is a derivative. -/
theorem special_prim (hw : w = C c * X ^ 2) (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {y a E : F} (ha : v.valuation F a ≤ 1)
    (hE1 : v.valuation F (E - 1) < v.valuation F (alg X))
    (hE2 : ∀ w' ∈ placesX (K := K) (F := F), w' ≠ v →
      w'.valuation F E < w'.valuation F (alg X) ∧ w'.valuation F (E * a) < w'.valuation F (alg X)) {f0 f1 : K}
    (hf : v.valuation F (algebraMap Kz F (Algebra.trace Kz F (E * a)) - alg (C f0 + C f1 * X)) ≤ v.valuation F (alg X) ^ 2) {B : ℕ}
    (hB : ∀ (q : ℚ) (z : K), f1 = q * c - z′ → |q| ≤ B) :
    v.valuation F y ≤ max (v.valuation F (y′ + a * y) * (v.valuation F (alg X))⁻¹) (v.valuation F (alg X) ^ B)⁻¹ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hX0 : 0 < v.valuation F (alg X) := by
    rw [zero_lt_iff, Ne, map_eq_zero, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] F)]; exact X_ne_zero
  rcases le_or_gt (v.valuation F y) (v.valuation F (y′ + a * y) * (v.valuation F (alg X))⁻¹) with h | h
  · exact h.trans (le_max_left _ _)
  rw [← div_eq_mul_inv, div_lt_iff₀ hX0] at h
  have hc0 : implicitDeriv w X = X * (C c * X) := by rw [implicitDeriv_X, hw]; ring
  obtain ⟨e, d, i, P, he, hd, hP, hi, hX, hdvd⟩ := special_rel w hD (C c * X) hc0 (Kz := Kz) v hv 1 (by simp) (f := C f0 + C f1 * X) hy ha
    (by simpa using h) (by simpa using hE1) (by simpa using hE2) hf
  refine le_max_of_le_right (val_le_of_order hd he hi hX (Or.inr rfl) ?_)
  refine hB _ (P.coeff 1 / (e * P.coeff 0)) ?_
  have hw2 : X ^ 2 ∣ w := ⟨C c, by rw [hw]; ring⟩
  obtain ⟨g, hg⟩ := hdvd
  have h0 := congrArg (coeff · 0) hg
  have h1 := congrArg (coeff · 1) hg
  have e1 : (X ^ (1 + 1) * g).coeff 1 = 0 := by
    rw [coeff_X_pow_mul', ite_eq_right_iff.2 (fun h ↦ by omega)]
  simp only [coeff_add, mul_coeff_zero, coeff_C_zero, coeff_implicitDeriv_of_dvd hw2 P (by norm_num : 0 < 2), coeff_X_zero, mul_zero, add_zero,
    coeff_X_pow, show ¬ (0 : ℕ) = 1 + 1 by norm_num, ↓reduceIte, zero_mul] at h0
  simp only [coeff_add, coeff_one_mul (_ + _), coeff_implicitDeriv_of_dvd hw2 P (by norm_num : 1 < 2), e1, mul_coeff_zero, coeff_C_zero,
    coeff_X_zero, mul_zero, add_zero, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, zero_add] at h1
  have he' : (e : K) ≠ 0 := by exact_mod_cast he.ne'
  rw [Derivation.leibniz_div, Derivation.leibniz]
  simp only [smul_eq_mul, Derivation.map_natCast, mul_zero, add_zero]
  field_simp
  push_cast
  field_simp
  linear_combination P.coeff 0 * h1 - P.coeff 1 * h0

end Bounds

end VerifiedRisch.R2
