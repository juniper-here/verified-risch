import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.LaurentSeries

/-!
# Abhyankar, part A2: `T ↦ T^N` on Laurent series

`expandL N : K'((T)) →+* K'((T))`, `Σ cₖ Tᵏ ↦ Σ cₖ T^(N k)`. A series supported on multiples of `N`
is in its range (`exists_expandL_of_dvd`), and every element of the range has order divisible by
`N` (`dvd_order_of_mem_range`).
-/

open HahnSeries

namespace VerifiedRisch.R2

variable {K' : Type*} [Field K']

/-- `k ↦ N k` as an additive monoid map. -/
def mulN (N : ℕ) : ℤ →+ ℤ := (N : ℤ) • AddMonoidHom.id ℤ

lemma mulN_apply (N : ℕ) (k : ℤ) : mulN N k = N * k := by simp [mulN]

lemma mulN_injective {N : ℕ} (hN : 0 < N) : Function.Injective (mulN N) := by
  intro a b h
  simp only [mulN_apply] at h
  exact mul_left_cancel₀ (by exact_mod_cast hN.ne') h

lemma mulN_le {N : ℕ} (hN : 0 < N) (a b : ℤ) : mulN N a ≤ mulN N b ↔ a ≤ b := by
  simp only [mulN_apply]
  exact mul_le_mul_iff_of_pos_left (by exact_mod_cast hN)

/-- `T ↦ T^N`. -/
noncomputable def expandL (N : ℕ) (hN : 0 < N) : LaurentSeries K' →+* LaurentSeries K' :=
  embDomainRingHom (mulN N) (mulN_injective hN) (mulN_le hN)

lemma expandL_coeff_mul (N : ℕ) (hN : 0 < N) (φ : LaurentSeries K') (k : ℤ) :
    (expandL N hN φ).coeff (N * k) = φ.coeff k := by
  have := embDomain_coeff (f := ⟨⟨mulN N, mulN_injective hN⟩, mulN_le hN _ _⟩) (x := φ) (a := k)
  simpa [expandL, mulN_apply] using this

lemma expandL_coeff_of_not_dvd (N : ℕ) (hN : 0 < N) (φ : LaurentSeries K') (k : ℤ)
    (hk : ¬ (N : ℤ) ∣ k) : (expandL N hN φ).coeff k = 0 := by
  refine embDomain_of_notMem_range ?_
  rintro ⟨j, rfl⟩
  exact hk ⟨j, by simp [mulN_apply]⟩

lemma dvd_of_mem_support_expandL (N : ℕ) (hN : 0 < N) (φ : LaurentSeries K') :
    ∀ k ∈ (expandL N hN φ).support, (N : ℤ) ∣ k := by
  intro k hk
  by_contra h
  exact (HahnSeries.mem_support _ _).1 hk (expandL_coeff_of_not_dvd N hN φ k h)

lemma order_expandL (N : ℕ) (hN : 0 < N) (φ : LaurentSeries K') :
    (expandL N hN φ).order = N * φ.order := by
  by_cases h0 : φ = 0
  · simp [h0]
  have hne : expandL N hN φ ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (embDomain_injective (f := ⟨⟨mulN N, mulN_injective hN⟩,
      mulN_le hN _ _⟩))]
  refine le_antisymm ?_ ?_
  · refine HahnSeries.order_le_of_coeff_ne_zero ?_
    rw [expandL_coeff_mul]
    exact fun h ↦ h0 (HahnSeries.coeff_order_eq_zero.1 h)
  · have hc : (expandL N hN φ).coeff (expandL N hN φ).order ≠ 0 :=
      fun h ↦ hne (HahnSeries.coeff_order_eq_zero.1 h)
    obtain ⟨k, hk⟩ := dvd_of_mem_support_expandL N hN φ _ ((HahnSeries.mem_support _ _).2 hc)
    rw [hk, expandL_coeff_mul] at hc
    have := HahnSeries.order_le_of_coeff_ne_zero hc
    rw [hk]
    exact mul_le_mul_of_nonneg_left this (by positivity)

/-- A series supported on multiples of `N` is an expansion. -/
lemma exists_expandL_of_dvd (N : ℕ) (hN : 0 < N) (r : LaurentSeries K')
    (h : ∀ k ∈ r.support, (N : ℤ) ∣ k) : ∃ φ, r = expandL N hN φ := by
  have hpwo : Set.IsPWO {k : ℤ | r.coeff (N * k) ≠ 0} := by
    rw [Set.isPWO_iff_isWF]
    have h1 : (fun k : ℤ ↦ (N : ℤ) * k) '' {k : ℤ | r.coeff (N * k) ≠ 0} ⊆ r.support := by
      rintro _ ⟨k, hk, rfl⟩
      exact (HahnSeries.mem_support _ _).2 hk
    have h2 := (Set.isPWO_iff_isWF.1 r.isPWO_support).subset h1
    have h3 := (Set.wellFoundedOn_image (f := fun k : ℤ ↦ (N : ℤ) * k)).1 h2
    refine h3.mono (r := (· < ·)) ?_ subset_rfl
    intro a b hab
    exact mul_lt_mul_of_pos_left hab (by exact_mod_cast hN)
  refine ⟨⟨fun k ↦ r.coeff (N * k), hpwo.mono fun k hk ↦ hk⟩, ?_⟩
  ext k
  by_cases hk : (N : ℤ) ∣ k
  · obtain ⟨j, rfl⟩ := hk
    rw [expandL_coeff_mul]
  · rw [expandL_coeff_of_not_dvd N hN _ k hk]
    by_contra hne
    exact hk (h k ((HahnSeries.mem_support _ _).2 hne))

lemma dvd_order_of_mem_range (N : ℕ) (hN : 0 < N) {x : LaurentSeries K'}
    (hx : x ∈ RingHom.range (expandL (K' := K') N hN)) : (N : ℤ) ∣ x.order := by
  obtain ⟨φ, rfl⟩ := hx
  rw [order_expandL]
  exact ⟨_, rfl⟩

end VerifiedRisch.R2
