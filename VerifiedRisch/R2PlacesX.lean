import VerifiedRisch.R2BoundSpecial
import VerifiedRisch.SeidGen
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Places over `X` in a Dedekind extension of `K[X]`: approximation lemmas
-/

open Polynomial Differential IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  [IsDedekindDomain (integralClosure K[X] F)] [IsFractionRing (integralClosure K[X] F) F]

local notation "BI" => integralClosure K[X] F
local notation "ιB" => algebraMap (integralClosure K[X] F) F
local notation "aX" => algebraMap K[X] (integralClosure K[X] F) X

lemma aX_ne_zero : aX ≠ 0 := fun h ↦ X_ne_zero (FaithfulSMul.algebraMap_injective K[X] F
  (by have := congrArg ιB h; rw [map_zero] at this; rw [map_zero]; exact this))

/-- A place over `X` contains `q ∈ K[X]` exactly when `q(0) = 0`. -/
lemma mem_iff_X_dvd (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) (q : K[X]) :
    algebraMap K[X] BI q ∈ v.asIdeal ↔ X ∣ q := by
  constructor
  · intro hq
    rw [X_dvd_iff]
    by_contra h0
    have h1 : algebraMap K[X] BI (C (q.coeff 0)) ∈ v.asIdeal := by
      have : algebraMap K[X] BI (C (q.coeff 0)) =
          algebraMap K[X] BI q - aX * algebraMap K[X] BI (divX q) := by
        rw [← map_mul, ← map_sub]; congr 1; linear_combination X_mul_divX_add q
      rw [this]; exact v.asIdeal.sub_mem hq (v.asIdeal.mul_mem_right _ hv)
    refine v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 ?_)
    exact (isUnit_C.2 (isUnit_iff_ne_zero.2 h0)).map _
  · rintro ⟨r, rfl⟩
    rw [map_mul]; exact v.asIdeal.mul_mem_right _ hv

/-- **Divisibility by a power of `X` in `K[X]`, read at one place over `X`.** -/
lemma X_pow_dvd_of_val (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {m : ℕ} {q : K[X]}
    (h : v.valuation F (algebraMap K[X] F q) ≤ v.valuation F (algebraMap K[X] F X) ^ m) : X ^ m ∣ q := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact dvd_zero _
  obtain ⟨r, hr, hr'⟩ := (FiniteMultiplicity.of_not_isUnit not_isUnit_X hq).exists_eq_pow_mul_and_not_dvd
  have hX1 : v.valuation F (algebraMap K[X] F X) < 1 := (v.valuation_lt_one_iff_mem (K := F) aX).2 hv
  have hX0 : 0 < v.valuation F (algebraMap K[X] F X) := by
    rw [zero_lt_iff, Ne, map_eq_zero, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] F)]
    exact X_ne_zero
  have hr1 : v.valuation F (algebraMap K[X] F r) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := F)).2 (mt (mem_iff_X_dvd v hv r).1 hr')
  rw [hr, map_mul, Valuation.map_mul, hr1, mul_one, map_pow, map_pow] at h
  rw [hr]
  exact dvd_mul_of_dvd_left (pow_dvd_pow X ((pow_le_pow_iff_right_of_lt_one₀ hX0 hX1).1 h)) r

/-- The places over `X`, as a finite set. -/
noncomputable def placesX : Finset (HeightOneSpectrum BI) :=
  (Ideal.finite_factors (I := Ideal.span {aX})
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact aX_ne_zero)).toFinset

lemma mem_placesX {w : HeightOneSpectrum BI} : w ∈ placesX (K := K) (F := F) ↔ aX ∈ w.asIdeal := by
  rw [placesX, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_span_singleton]

/-- `x ∈ wᵐ` gives `w(x) ≤ exp (-m)`. -/
lemma val_le_of_mem_pow (w : HeightOneSpectrum BI) {x : BI} {m : ℕ}
    (hx : x ∈ w.asIdeal ^ m) : w.valuation F (ιB x) ≤ exp (-(m : ℤ)) := by
  rw [w.valuation_of_algebraMap]; exact (w.intValuation_le_pow_iff_mem x m).2 hx

/-- **The Chinese remainder theorem at the places over `X`.** -/
lemma exists_crt (v : HeightOneSpectrum BI) (M : HeightOneSpectrum BI → ℕ) (a b : BI) :
    ∃ y : BI, y - a ∈ v.asIdeal ^ M v ∧
      ∀ w ∈ placesX (K := K) (F := F), w ≠ v → y - b ∈ w.asIdeal ^ M w := by
  classical
  obtain ⟨y, hy⟩ :=
    IsDedekindDomain.exists_forall_sub_mem_ideal (s := insert v (placesX (K := K) (F := F)))
    (fun w : HeightOneSpectrum BI ↦ w.asIdeal) M
    (fun w _ ↦ Ideal.prime_of_isPrime w.ne_bot w.isPrime)
    (fun w _ w' _ h h' ↦ h (HeightOneSpectrum.ext h'))
    (fun w ↦ if (w : HeightOneSpectrum BI) = v then a else b)
  refine ⟨y, ?_, fun w hw hwv ↦ ?_⟩
  · have := hy v (Finset.mem_insert_self _ _); simpa using this
  · have := hy w (Finset.mem_insert_of_mem hw); simpa [hwv] using this

/-- **Divisibility by `X` from valuations.** -/
lemma exists_X_mul_of_val (y : BI)
    (hy : ∀ w ∈ placesX (K := K) (F := F), w.valuation F (ιB y) ≤ w.valuation F (ιB aX)) :
    ∃ y', y = aX * y' := by
  have hX0 : ιB aX ≠ 0 := by rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective BI F)]
                             exact aX_ne_zero
  obtain ⟨y', hy'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F (ιB y / ιB aX)
    fun w ↦ by
      by_cases hw : w ∈ placesX (K := K) (F := F)
      · rw [map_div₀]
        exact (div_le_one₀ (by
          rw [zero_lt_iff, Ne, map_eq_zero]; exact hX0)).2 (hy w hw)
      · rw [map_div₀, (w.valuation_eq_one_iff_notMem).2 (mt mem_placesX.2 hw), div_one]
        exact w.valuation_le_one _
  refine ⟨y', IsFractionRing.injective BI F ?_⟩
  rw [map_mul, hy', mul_div_cancel₀ _ hX0]

/-- **An element without poles over `X`** becomes integral after multiplication by some `s ∈ K[X]` with `s(0) ≠ 0`. -/
lemma exists_clear_X {Y : F} (hY : ∀ w ∈ placesX (K := K) (F := F), w.valuation F Y ≤ 1) :
    ∃ (s : K[X]) (b : BI), s.coeff 0 ≠ 0 ∧ algebraMap K[X] F s * Y = ιB b := by
  have hinj : Function.Injective (algebraMap K[X] BI) := fun p p' hp ↦
    FaithfulSMul.algebraMap_injective K[X] F (by
      rw [IsScalarTower.algebraMap_apply K[X] BI F, hp, ← IsScalarTower.algebraMap_apply])
  have hP : Ideal.span {(X : K[X])} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact X_ne_zero
  have : (Ideal.span {(X : K[X])}).IsPrime := (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  obtain ⟨s, hs, b, hb⟩ := Seid.exists_mul_mem_of_val (B := BI) (L := F) hinj
    (Ideal.span {X}) hP Y fun w hw ↦ hY w (mem_placesX.2 (by
      rw [← Ideal.mem_comap, hw]; exact Ideal.subset_span rfl))
  exact ⟨s, b, fun h0 ↦ hs (Ideal.mem_span_singleton.2 (X_dvd_iff.2 h0)), hb⟩

/-- **In every place over `X` gives nilpotent mod `X`.** -/
lemma exists_pow_eq_X_mul (x : BI) (hx : ∀ w ∈ placesX (K := K) (F := F), x ∈ w.asIdeal) :
    ∃ (N : ℕ) (y : BI), x ^ N = aX * y := by
  have hrad : x ∈ (Ideal.span {aX}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hXJ, hJ⟩
    have hJ0 : J ≠ ⊥ := fun h ↦ aX_ne_zero (by
      have := hXJ (Ideal.subset_span rfl); rwa [h, Ideal.mem_bot] at this)
    exact hx ⟨J, hJ, hJ0⟩ (mem_placesX.2 (hXJ (Ideal.subset_span rfl)))
  obtain ⟨N, hN⟩ := hrad
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hN
  exact ⟨N, y, by rw [← hy, mul_comm]⟩

/-- **A unit at every place over `X` is a unit mod `X`.** -/
lemma exists_inv_mod_X (U : BI) (hU : ∀ w ∈ placesX (K := K) (F := F), U ∉ w.asIdeal) :
    ∃ V W : BI, U * V = 1 + aX * W := by
  have htop : Ideal.span {U} ⊔ Ideal.span {aX} = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hm0 : m ≠ ⊥ := fun h ↦ aX_ne_zero (by
      have := hle (Ideal.mem_sup_right (Ideal.subset_span rfl)); rwa [h, Ideal.mem_bot] at this)
    exact hU ⟨m, hm.isPrime, hm0⟩
      (mem_placesX.2 (hle (Ideal.mem_sup_right (Ideal.subset_span rfl))))
      (hle (Ideal.mem_sup_left (Ideal.subset_span rfl)))
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := (1 : BI)))
  obtain ⟨V, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨W, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  exact ⟨V, -W, by rw [← hac]; ring⟩

end VerifiedRisch.R2

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  [IsDedekindDomain (integralClosure K[X] F)] [IsFractionRing (integralClosure K[X] F) F]

local notation "BI" => integralClosure K[X] F
local notation "ιB" => algebraMap (integralClosure K[X] F) F
local notation "aX" => algebraMap K[X] (integralClosure K[X] F) X

/-- The valuation of `X` at a place is `exp (-e)`. -/
lemma exists_val_X (w : HeightOneSpectrum BI) :
    ∃ e : ℕ, w.valuation F (ιB aX) = exp (-(e : ℤ)) := by
  have h0 : w.valuation F (ιB aX) ≠ 0 := by
    rw [Ne, map_eq_zero, map_eq_zero_iff _ (IsFractionRing.injective BI F)]; exact aX_ne_zero
  have h1 : w.valuation F (ιB aX) ≤ 1 := w.valuation_le_one _
  have hl : log (w.valuation F (ιB aX)) ≤ 0 :=
    (log_le_iff_le_exp h0).2 (by rwa [exp_zero])
  refine ⟨(-log (w.valuation F (ιB aX))).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (neg_nonneg.2 hl), neg_neg, exp_log h0]

variable [Differential K] [CharZero K] [Differential F]
  [Module.Finite K[X] (integralClosure K[X] F)] (w : K[X])
  (hD : ∀ p : K[X], (algebraMap K[X] F p)′ = algebraMap K[X] F (implicitDeriv w p))
  (c0 : K[X]) (hc0 : implicitDeriv w X = X * c0)
include hD hc0

/-- **At a place over `X` (`X ∣ X′`), the derivation does not lower valuations.** -/
lemma val_deriv_le (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) (x : F) :
    v.valuation F x′ ≤ v.valuation F x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨e, he⟩ := exists_val_X v
  have he0 : 0 < e := by
    by_contra h0
    have : v.valuation F (ιB aX) = 1 := by rw [he]; simp [Nat.eq_zero_of_not_pos h0]
    exact (v.valuation_eq_one_iff_notMem.1 this) hv
  have hne : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v.valuation F x = exp (-m) :=
    ⟨-(log (v.valuation F x)), by rw [neg_neg, exp_log hne]⟩
  obtain ⟨u, -, -, hlog, hle⟩ := logDeriv_special w hD X X_ne_zero c0 hc0 v hv e he hx0 m hm
  have hc : v.valuation F (algebraMap K[X] F c0) ≤ 1 :=
    v.valuation_le_one (K := F) (algebraMap K[X] BI c0)
  have h1 : v.valuation F ((e : ℤ) * logDeriv x) ≤ 1 := by
    have : ((e : ℤ) : F) * logDeriv x = logDeriv u + m * algebraMap K[X] F c0 := by
      rw [hlog]; ring
    rw [this]
    refine (Valuation.map_add _ _ _).trans (max_le hle ?_)
    rw [Valuation.map_mul]
    exact mul_le_one' (v.valuation_le_one (K := F) (algebraMap ℤ BI m) |>.trans_eq'
      (by simp)) hc
  rw [Valuation.map_mul, val_intCast v (by exact_mod_cast he0.ne'), one_mul] at h1
  have : x′ = x * logDeriv x := by rw [logDeriv]; field_simp
  rw [this, Valuation.map_mul]
  exact mul_le_of_le_one_right' h1

/-- **Close to a unit, the logarithmic derivatives are close.** -/
lemma val_logDeriv_sub_lt (v : HeightOneSpectrum BI) (hv : aX ∈ v.asIdeal) {c U : F}
    {γ : ℤᵐ⁰} (hγ : γ ≤ 1) (hc : v.valuation F c = 1) (hU : v.valuation F (U - c) < γ) :
    v.valuation F (logDeriv U - logDeriv c) < γ := by
  have hcz : c ≠ 0 := by rintro rfl; simp at hc
  set δ := (U - c) / c with hδ
  have hδv : v.valuation F δ < γ := by rw [hδ, map_div₀, hc, div_one]; exact hU
  have hUc : U = c * (1 + δ) := by rw [hδ]; field_simp; ring
  have h1δ : v.valuation F (1 + δ) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left] <;> simp only [map_one]
    exact hδv.trans_le hγ
  have h1δ0 : (1 : F) + δ ≠ 0 := by intro h; rw [h, map_zero] at h1δ; exact zero_ne_one h1δ
  rw [hUc, logDeriv_mul _ _ hcz h1δ0, add_sub_cancel_left, logDeriv, map_div₀, h1δ, div_one,
    Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
  exact (val_deriv_le w hD c0 hc0 v hv δ).trans_lt hδv

end VerifiedRisch.R2
