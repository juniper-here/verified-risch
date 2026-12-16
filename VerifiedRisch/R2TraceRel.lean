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

/-- **The trace argument at a place over `X`.** If `u′/u + q` has order `> k ord(X)` at `v` for a
unit `u`, then `s P^D + s q T P = X^(k+1) g P` with `s(0), P(0) ≠ 0` and `T(0)` a positive
integer: `P` is the norm of a unit `U` close to `u` at `v`, `T` the trace of an idempotent
mod `X` for `v`. -/
theorem trace_rel_at (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) (k : ℕ) (q : K[X])
    {u : F} (hu : v.valuation F u = 1)
    (h : v.valuation F (logDeriv u + alg q) < v.valuation F (alg X) ^ k) :
    ∃ (s P T g : K[X]) (d : ℕ), s.coeff 0 ≠ 0 ∧ P.coeff 0 ≠ 0 ∧ 0 < d ∧ T.coeff 0 = d ∧
      s * implicitDeriv w P + s * q * T * P = X ^ (k + 1) * g * P := by
  obtain ⟨U, E, hUv, hEv, hWo, hEE⟩ := exists_UE w hD c0 hc0 v hv k hu
  have hk1 : ∀ w' : HeightOneSpectrum BI, w'.valuation F (alg X) ^ k ≤ 1 := fun w' ↦
    pow_le_one₀ zero_le (w'.valuation_le_one (K := F) aX)
  have hq1 : ∀ w' : HeightOneSpectrum BI, w'.valuation F (alg q) ≤ 1 := fun w' ↦
    w'.valuation_le_one (K := F) (algebraMap K[X] BI q)
  have hX0 : alg X ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] F)).2
    X_ne_zero
  -- `U` is a unit at the places over `X`
  have hUunit : ∀ w' ∈ placesX (K := K) (F := F), w'.valuation F (ιB U) = 1 := by
    intro w' hw'
    by_cases hwv : w' = v
    · subst hwv
      rw [show ιB U = u + (ιB U - u) by ring, Valuation.map_add_eq_of_lt_left, hu]
      rw [hu]; exact hUv.trans_le (hk1 w')
    · rw [show ιB U = 1 + (ιB U - 1) by ring, Valuation.map_add_eq_of_lt_left, map_one]
      rw [map_one]; exact (hWo w' hw' hwv).1.trans_le (hk1 w')
  -- `Y = U′/U + q E` has order `> k ord(X)` at every place over `X`
  set Y := logDeriv (ιB U) + alg q * ιB E with hYdef
  have hY : ∀ w' ∈ placesX (K := K) (F := F), w'.valuation F Y < w'.valuation F (alg X) ^ k := by
    intro w' hw'
    have hw'X : aX ∈ w'.asIdeal := mem_placesX.1 hw'
    by_cases hwv : w' = v
    · subst hwv
      have h2 := val_logDeriv_sub_lt w hD c0 hc0 w' hw'X (hk1 w') hu hUv
      have h3 : w'.valuation F (alg q * (ιB E - 1)) < w'.valuation F (alg X) ^ k := by
        rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' (hq1 w')).trans_lt hEv
      rw [show Y = (logDeriv u + alg q) + (logDeriv (ιB U) - logDeriv u) + alg q * (ιB E - 1)
        by rw [hYdef]; ring]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt ((Valuation.map_add _ _ _).trans_lt
        (max_lt h h2)) h3)
    · have h2 := val_logDeriv_sub_lt w hD c0 hc0 w' hw'X (hk1 w') (map_one _) (hWo w' hw' hwv).1
      rw [logDeriv_one, sub_zero] at h2
      have h3 : w'.valuation F (alg q * ιB E) < w'.valuation F (alg X) ^ k := by
        rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' (hq1 w')).trans_lt (hWo w' hw' hwv).2
      exact (Valuation.map_add _ _ _).trans_lt (max_lt h2 h3)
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
  -- traces and norms over `K[X]`, mod `X`
  let bas := Module.finBasis K[X] BI
  obtain ⟨g, hg⟩ : X ∣ Algebra.trace K[X] BI b :=
    X_dvd_iff.2 (coeff_trace_of_pow bas b y N hN)
  obtain ⟨W, hW⟩ := exists_X_mul_of_val (E * E - E) hEE
  have hE0 : redMat bas E ≠ 0 := by
    intro h0
    obtain ⟨y', hy'⟩ := exists_X_mul_of_redMat bas E h0
    have hEm : v.valuation F (ιB E) < 1 := by
      rw [v.valuation_lt_one_iff_mem, hy']; exact Ideal.mul_mem_right _ _ hv
    have h1 : v.valuation F (1 : F) < 1 := by
      rw [show (1 : F) = ιB E - (ιB E - 1) by ring]
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt hEm (hEv.trans_le (hk1 v)))
    rw [map_one] at h1; exact lt_irrefl _ h1
  obtain ⟨d, hd0, hd⟩ := coeff_trace_idem bas E W (by rw [← hW]; ring) hE0
  obtain ⟨V, W2, hUV⟩ := exists_inv_mod_X U fun w' hw' hmem ↦ by
    have := (w'.valuation_lt_one_iff_mem (K := F) U).2 hmem
    rw [hUunit w' hw'] at this; exact lt_irrefl _ this
  have hP0 := coeff_norm_ne_zero bas U V W2 hUV
  have hU0 : U ≠ 0 := by
    rintro rfl; have := hUunit v (mem_placesX.2 hv); simp at this
  -- the traces over `K(z)`
  let _ := FractionRing.liftAlgebra K[X] F
  set ι := algebraMap K[X] (FractionRing K[X])
  let _ := diffKz (Kz := FractionRing K[X]) w hD
  set P := Algebra.norm K[X] U
  set T := Algebra.trace K[X] BI E
  have hιP : ι P ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective K[X] _)]
    rintro h0; rw [h0, coeff_zero] at hP0; exact hP0 rfl
  have hιs : ι s ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective K[X] _)]
    rintro rfl; exact hs0 (coeff_zero 0)
  have halg : ∀ p : K[X], alg p = algebraMap (FractionRing K[X]) F (ι p) := fun p ↦
    IsScalarTower.algebraMap_apply K[X] (FractionRing K[X]) F p
  have htr1 := trace_logDeriv_BI (Kz := FractionRing K[X]) w hD U hU0
  rw [deriv_kz_algebraMap] at htr1
  have htr1' : Algebra.trace (FractionRing K[X]) F ((ιB U)′ / ιB U) =
      ι (implicitDeriv w P) / ι P := htr1
  have hTE : Algebra.trace (FractionRing K[X]) F (ιB E) = ι T := trace_BI E
  have hTb : Algebra.trace (FractionRing K[X]) F (ιB b) = ι (Algebra.trace K[X] BI b) :=
    trace_BI b
  have hY1 : Algebra.trace (FractionRing K[X]) F Y =
      ι (implicitDeriv w P) / ι P + ι q * ι T := by
    rw [hYdef, map_add, logDeriv, htr1', halg q, ← Algebra.smul_def, LinearMap.map_smul,
      hTE, smul_eq_mul]
  have hY2 : Algebra.trace (FractionRing K[X]) F Y = ι (X ^ k) / ι s * ι (X * g) := by
    have hYb : Y = algebraMap (FractionRing K[X]) F (ι (X ^ k) / ι s) * ιB b := by
      rw [← hb, map_div₀, ← halg, ← halg, map_pow]
      have hs' : alg s ≠ 0 := by rw [halg, Ne, map_eq_zero]; exact hιs
      change Y = _ * (alg s * (Y / alg X ^ k))
      field_simp
    rw [hYb, ← Algebra.smul_def, LinearMap.map_smul, hTb, hg, smul_eq_mul]
  refine ⟨s, P, T, g, d, hs0, hP0, hd0, hd, IsFractionRing.injective K[X] (FractionRing K[X]) ?_⟩
  have := hY1.symm.trans hY2
  rw [div_add' _ _ _ hιP, div_mul_eq_mul_div, div_eq_div_iff hιP hιs] at this
  simp only [map_add, map_mul, map_pow] at this ⊢
  linear_combination this

end VerifiedRisch.R2
