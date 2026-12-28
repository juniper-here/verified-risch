import VerifiedRisch.R2PlacesX
import VerifiedRisch.R2RedMod
import VerifiedRisch.R2KzDeriv

/-!
# A logarithmic-derivative relation at a place over `X`, traced down to `K[X]`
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
include hD hc0

local notation "BI" => integralClosure K[X] F
local notation "ιB" => algebraMap (integralClosure K[X] F) F
local notation "aX" => algebraMap K[X] (integralClosure K[X] F) X
local notation "alg" => algebraMap K[X] F

/-- The approximants: `U` close to `u` at `v` and to `1` at the other places over `X`, `E`
close to `1` at `v` and to `0` at the others. -/
lemma exists_UE (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) (k : ℕ) {u : F}
    (hu : v.valuation F u = 1) :
    ∃ U E : BI,
      v.valuation F (ιB U - u) < v.valuation F (alg X) ^ k ∧
      v.valuation F (ιB E - 1) < v.valuation F (alg X) ^ k ∧
      (∀ w' ∈ placesX (K := K) (F := F), w' ≠ v →
        w'.valuation F (ιB U - 1) < w'.valuation F (alg X) ^ k ∧
        w'.valuation F (ιB E) < w'.valuation F (alg X) ^ k) ∧
      ∀ w' ∈ placesX (K := K) (F := F),
        w'.valuation F (ιB (E * E - E)) ≤ w'.valuation F (ιB aX) := by
  choose e he using exists_val_X (K := K) (F := F)
  set M : HeightOneSpectrum BI → ℕ := fun w' ↦ (k + 1) * e w' + 1
  have hXa : ∀ w' : HeightOneSpectrum BI, w'.valuation F (alg X) = exp (-(e w' : ℤ)) :=
    fun w' ↦ he w'
  have hMk : ∀ w', exp (-(M w' : ℤ)) < w'.valuation F (alg X) ^ k := fun w' ↦ by
    rw [hXa, ← exp_nsmul, exp_lt_exp]; simp only [M, smul_neg, nsmul_eq_mul]; push_cast
    nlinarith [Nat.zero_le (e w')]
  have hM1 : ∀ w', exp (-(M w' : ℤ)) ≤ w'.valuation F (ιB aX) := fun w' ↦ by
    rw [he, exp_le_exp]; simp only [M]; push_cast; nlinarith [Nat.zero_le (e w')]
  have hk1 : ∀ w' : HeightOneSpectrum BI, w'.valuation F (alg X) ^ k ≤ 1 := fun w' ↦
    pow_le_one₀ zero_le (w'.valuation_le_one (K := F) aX)
  have hγ : v.valuation F (alg X) ^ k ≠ 0 := by
    rw [hXa, ← exp_nsmul]; exact exp_ne_zero
  obtain ⟨a0, ha0⟩ := v.exists_valuation_sub_lt_of_integer (K := F) hu.le (Units.mk0 _ hγ)
  obtain ⟨U, hUv, hUw⟩ := exists_crt (K := K) (F := F) v M a0 1
  obtain ⟨E, hEv, hEw⟩ := exists_crt (K := K) (F := F) v M 1 0
  refine ⟨U, E, ?_, ?_, fun w' hw' hne ↦ ⟨?_, ?_⟩, fun w' hw' ↦ ?_⟩
  · have h1 := (val_le_of_mem_pow v hUv).trans_lt (hMk v)
    rw [map_sub] at h1
    have : ιB U - u = (ιB U - ιB a0) + (ιB a0 - u) := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 ha0)
  · have h1 := (val_le_of_mem_pow v hEv).trans_lt (hMk v)
    rwa [map_sub, map_one] at h1
  · have h1 := (val_le_of_mem_pow w' (hUw w' hw' hne)).trans_lt (hMk w')
    rwa [map_sub, map_one] at h1
  · have h1 := (val_le_of_mem_pow w' (hEw w' hw' hne)).trans_lt (hMk w')
    rwa [sub_zero] at h1
  · rw [show E * E - E = E * (E - 1) by ring, map_mul, Valuation.map_mul]
    by_cases hwv : w' = v
    · subst hwv
      refine (mul_le_of_le_one_left' (w'.valuation_le_one _)).trans ?_
      exact (val_le_of_mem_pow w' hEv).trans (hM1 w')
    · refine (mul_le_of_le_one_right' (w'.valuation_le_one _)).trans ?_
      have h1 := val_le_of_mem_pow w' (hEw w' hw' hwv)
      rw [sub_zero] at h1
      exact h1.trans (hM1 w')

omit hD hc0 in
/-- The trace of an idempotent mod `X` that is `1` at a place over `X` is a positive integer at `0`. -/
lemma coeff_trace_of_near (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {E : BI} (hEv : v.valuation F (ιB E - 1) < 1)
    (hEE : ∀ w' ∈ placesX (K := K) (F := F), w'.valuation F (ιB (E * E - E)) ≤ w'.valuation F (ιB aX)) :
    ∃ d : ℕ, 0 < d ∧ (Algebra.trace K[X] BI E).coeff 0 = d := by
  let bas := Module.finBasis K[X] BI
  obtain ⟨W, hW⟩ := exists_X_mul_of_val (E * E - E) hEE
  refine coeff_trace_idem bas E W (by rw [← hW]; ring) fun h0 ↦ ?_
  obtain ⟨y', hy'⟩ := exists_X_mul_of_redMat bas E h0
  have hEm : v.valuation F (ιB E) < 1 := by
    rw [v.valuation_lt_one_iff_mem, hy']; exact Ideal.mul_mem_right _ _ hv
  have h1 : v.valuation F (1 : F) < 1 := by
    rw [show (1 : F) = ιB E - (ιB E - 1) by ring]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hEm hEv)
  rw [map_one] at h1; exact lt_irrefl _ h1

section Kz

variable {Kz : Type*} [Field Kz] [Algebra K[X] Kz] [IsFractionRing K[X] Kz] [Algebra Kz F] [IsScalarTower K[X] Kz F]

local notation "ι" => algebraMap K[X] Kz

omit hD hc0 in
/-- The trace of an element of order `> k ord(X)` at every place over `X` is divisible by `X^(k+1)` at `0`. -/
lemma trace_small (k : ℕ) {Y : F} (hY : ∀ w' ∈ placesX (K := K) (F := F), w'.valuation F Y < w'.valuation F (alg X) ^ k) :
    ∃ s g : K[X], s.coeff 0 ≠ 0 ∧ ι s * Algebra.trace Kz F Y = ι (X ^ (k + 1) * g) := by
  have hX0 : alg X ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] F)).2 X_ne_zero
  -- clear the denominators of `Y / X^k` away from `X`
  have hinj : Function.Injective (algebraMap K[X] BI) := fun p p' hp ↦
    FaithfulSMul.algebraMap_injective K[X] F (by
      rw [IsScalarTower.algebraMap_apply K[X] BI F, hp, ← IsScalarTower.algebraMap_apply])
  have hP : Ideal.span {(X : K[X])} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact X_ne_zero
  have : (Ideal.span {(X : K[X])}).IsPrime := (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  have hxw : ∀ w' ∈ placesX (K := K) (F := F), w'.valuation F (Y / alg X ^ k) < 1 := by
    intro w' hw'
    rw [map_div₀, map_pow]
    refine (div_lt_one₀ ?_).2 (hY w' hw')
    rw [zero_lt_iff, ← map_pow, Ne, map_eq_zero]; exact pow_ne_zero _ hX0
  obtain ⟨s, hs, b, hb⟩ := Seid.exists_mul_mem_of_val (B := BI) (L := F) hinj
    (Ideal.span {X}) hP (Y / alg X ^ k) fun w' hw' ↦ (hxw w' (mem_placesX.2 (by
      rw [← Ideal.mem_comap, hw']; exact Ideal.subset_span rfl))).le
  have hs0 : s.coeff 0 ≠ 0 := fun h0 ↦ hs (Ideal.mem_span_singleton.2 (X_dvd_iff.2 h0))
  have hbw : ∀ w' ∈ placesX (K := K) (F := F), b ∈ w'.asIdeal := by
    intro w' hw'
    refine (w'.valuation_lt_one_iff_mem (K := F) b).1 ?_
    change w'.valuation F (ιB b) < 1
    rw [← hb, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (w'.valuation_le_one _)).trans_lt (hxw w' hw')
  obtain ⟨N, y, hN⟩ := exists_pow_eq_X_mul b hbw
  let bas := Module.finBasis K[X] BI
  obtain ⟨g, hg⟩ : X ∣ Algebra.trace K[X] BI b :=
    X_dvd_iff.2 (coeff_trace_of_pow bas b y N hN)
  have hY : alg s * Y = alg (X ^ k) * ιB b := by
    rw [← hb, map_pow]
    change _ = _ * (alg s * (Y / alg X ^ k))
    field_simp
  have h := congrArg (Algebra.trace Kz F) hY
  rw [IsScalarTower.algebraMap_apply K[X] Kz F, IsScalarTower.algebraMap_apply K[X] Kz F, ← Algebra.smul_def, ← Algebra.smul_def,
    LinearMap.map_smul, LinearMap.map_smul, show Algebra.trace Kz F (ιB b) = _ from trace_BI b, hg, smul_eq_mul,
    smul_eq_mul] at h
  exact ⟨s, g, hs0, by rw [h, ← map_mul]; congr 1; ring⟩

variable (Kz) in
/-- **The trace of an element close to `1` at one place over `X` and to `0` at the others** is a positive integer at `0`. -/
lemma trace_near_idem (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {E : F} (hE1 : v.valuation F (E - 1) < 1)
    (hE2 : ∀ w' ∈ placesX (K := K) (F := F), w' ≠ v → w'.valuation F E < 1) :
    ∃ (d : ℕ) (s g : K[X]), 0 < d ∧ s.coeff 0 ≠ 0 ∧ ι s * Algebra.trace Kz F E = ι (s * C (d : K) + X * g) := by
  obtain ⟨_, E₀, _, hEv, hWo, hEE⟩ := exists_UE w hD c0 hc0 v hv 0 (map_one _)
  obtain ⟨d, hd0, hd⟩ := coeff_trace_of_near v hv (hEv.trans_eq (pow_zero _)) hEE
  obtain ⟨s, g, hs, hg⟩ := trace_small (Kz := Kz) (K := K) (F := F) 0 (Y := E - ιB E₀) fun w' hw' ↦ by
    rw [pow_zero]
    by_cases hwv : w' = v
    · subst hwv
      rw [show E - ιB E₀ = (E - 1) - (ιB E₀ - 1) by ring]
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt hE1 (hEv.trans_eq (pow_zero _)))
    · exact (Valuation.map_sub _ _ _).trans_lt (max_lt (hE2 w' hw' hwv) ((hWo w' hw' hwv).2.trans_eq (pow_zero _)))
  obtain ⟨g', hg'⟩ : X ∣ Algebra.trace K[X] BI E₀ - C (d : K) := X_dvd_iff.2 (by rw [coeff_sub, hd]; simp)
  refine ⟨d, s, g + s * g', hd0, hs, ?_⟩
  rw [map_sub, show Algebra.trace Kz F (ιB E₀) = _ from trace_BI E₀, mul_sub, sub_eq_iff_eq_add] at hg
  rw [hg, ← map_mul, ← map_add]
  congr 1
  linear_combination s * hg'

variable (Kz) in
/-- **The trace argument at a place over `X`**, for a coefficient `A ∈ F`. If `u′/u + A` has order `> k ord(X)` at `v` for a unit `u`, and `E` is close to `1`
at `v` while `E A` is close to `0` at the other places over `X`, then `P′/P + Tr(E A)` is divisible by `X^(k+1)` at `0` for a polynomial `P` with
`P(0) ≠ 0`. -/
theorem trace_rel_el (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) (k : ℕ) {u A E : F} (hu : v.valuation F u = 1)
    (hA : v.valuation F A ≤ 1) (h : v.valuation F (logDeriv u + A) < v.valuation F (alg X) ^ k)
    (hE1 : v.valuation F (E - 1) < v.valuation F (alg X) ^ k)
    (hE2 : ∀ w' ∈ placesX (K := K) (F := F), w' ≠ v → w'.valuation F (E * A) < w'.valuation F (alg X) ^ k) :
    ∃ s P g : K[X], s.coeff 0 ≠ 0 ∧ P.coeff 0 ≠ 0 ∧
      ι s * (ι (implicitDeriv w P) / ι P + Algebra.trace Kz F (E * A)) = ι (X ^ (k + 1) * g) := by
  obtain ⟨U, _, hUv, _, hWo, _⟩ := exists_UE w hD c0 hc0 v hv k hu
  have hk1 : ∀ w' : HeightOneSpectrum BI, w'.valuation F (alg X) ^ k ≤ 1 := fun w' ↦
    pow_le_one₀ zero_le (w'.valuation_le_one (K := F) aX)
  have hUunit : ∀ w' ∈ placesX (K := K) (F := F), w'.valuation F (ιB U) = 1 := by
    intro w' hw'
    by_cases hwv : w' = v
    · subst hwv
      rw [show ιB U = u + (ιB U - u) by ring, Valuation.map_add_eq_of_lt_left, hu]
      rw [hu]; exact hUv.trans_le (hk1 w')
    · rw [show ιB U = 1 + (ιB U - 1) by ring, Valuation.map_add_eq_of_lt_left, map_one]
      rw [map_one]; exact (hWo w' hw' hwv).1.trans_le (hk1 w')
  obtain ⟨s, g, hs, hg⟩ := trace_small (Kz := Kz) (K := K) (F := F) k (Y := logDeriv (ιB U) + E * A) fun w' hw' ↦ by
    have hw'X : aX ∈ w'.asIdeal := mem_placesX.1 hw'
    by_cases hwv : w' = v
    · subst hwv
      have h2 := val_logDeriv_sub_lt w hD c0 hc0 w' hw'X (hk1 w') hu hUv
      have h3 : w'.valuation F ((E - 1) * A) < w'.valuation F (alg X) ^ k := by
        rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' hA).trans_lt hE1
      rw [show logDeriv (ιB U) + E * A = (logDeriv u + A) + (logDeriv (ιB U) - logDeriv u) + (E - 1) * A by ring]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt ((Valuation.map_add _ _ _).trans_lt (max_lt h h2)) h3)
    · have h2 := val_logDeriv_sub_lt w hD c0 hc0 w' hw'X (hk1 w') (map_one _) (hWo w' hw' hwv).1
      rw [logDeriv_one, sub_zero] at h2
      exact (Valuation.map_add _ _ _).trans_lt (max_lt h2 (hE2 w' hw' hwv))
  obtain ⟨V, W2, hUV⟩ := exists_inv_mod_X U fun w' hw' hmem ↦ by
    have := (w'.valuation_lt_one_iff_mem (K := F) U).2 hmem
    rw [hUunit w' hw'] at this; exact lt_irrefl _ this
  have hU0 : U ≠ 0 := by
    rintro rfl; have := hUunit v (mem_placesX.2 hv); simp at this
  refine ⟨s, Algebra.norm K[X] U, g, hs, coeff_norm_ne_zero (Module.finBasis K[X] BI) U V W2 hUV, ?_⟩
  rw [← hg, map_add, show Algebra.trace Kz F (logDeriv (ιB U)) = _ from trace_logDeriv_BI w hD U hU0, deriv_kz_algebraMap]

end Kz

/-- **The trace argument at a place over `X`**, for a coefficient in `K[X]`. If `u′/u + q` has order `> k ord(X)` at `v` for a
unit `u`, then `s P^D + s q T P = X^(k+1) g P` with `s(0), P(0) ≠ 0` and `T(0)` a positive
integer. -/
theorem trace_rel_at (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) (k : ℕ) (q : K[X])
    {u : F} (hu : v.valuation F u = 1)
    (h : v.valuation F (logDeriv u + alg q) < v.valuation F (alg X) ^ k) :
    ∃ (s P T g : K[X]) (d : ℕ), s.coeff 0 ≠ 0 ∧ P.coeff 0 ≠ 0 ∧ 0 < d ∧ T.coeff 0 = d ∧
      s * implicitDeriv w P + s * q * T * P = X ^ (k + 1) * g * P := by
  let _ : Algebra (FractionRing K[X]) F := FractionRing.liftAlgebra K[X] F
  have hsc : IsScalarTower K[X] (FractionRing K[X]) F := FractionRing.isScalarTower_liftAlgebra K[X] F
  have hq1 : ∀ w' : HeightOneSpectrum BI, w'.valuation F (alg q) ≤ 1 := fun w' ↦
    w'.valuation_le_one (K := F) (algebraMap K[X] BI q)
  obtain ⟨_, E, _, hEv, hWo, hEE⟩ := exists_UE w hD c0 hc0 v hv k (map_one _)
  obtain ⟨d, hd0, hd⟩ := coeff_trace_of_near v hv
    (hEv.trans_le (pow_le_one₀ zero_le (v.valuation_le_one (K := F) aX))) hEE
  obtain ⟨s, P, g, hs, hP, hg⟩ := trace_rel_el w hD c0 hc0 (FractionRing K[X]) v hv k hu (hq1 v) h hEv fun w' hw' hne ↦ by
    rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (hq1 w')).trans_lt (hWo w' hw' hne).2
  refine ⟨s, P, Algebra.trace K[X] BI E, g, d, hs, hP, hd0, hd, IsFractionRing.injective K[X] (FractionRing K[X]) ?_⟩
  have hP0 : algebraMap K[X] (FractionRing K[X]) P ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] _)).2 (by rintro rfl; simp at hP)
  rw [mul_comm (ιB E), IsScalarTower.algebraMap_apply K[X] (FractionRing K[X]) F,
    ← Algebra.smul_def (algebraMap K[X] (FractionRing K[X]) q), LinearMap.map_smul,
    show Algebra.trace (FractionRing K[X]) F (ιB E) = _ from trace_BI E, smul_eq_mul] at hg
  rw [map_mul _ _ P, ← hg]
  simp only [map_add, map_mul]
  field_simp

end VerifiedRisch.R2
