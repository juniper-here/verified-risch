import VerifiedRisch.R2CoverDiv

/-!
# Residue fields of a Dedekind domain, read at the valuation

For a height-one prime `v` of a Dedekind domain `B` with fraction field `L`, the residue field of
the valuation `v` on `L` is `B / v`: an `x ∈ L` without pole at `v` is congruent, modulo the
maximal ideal of the valuation, to an element of `B` (`exists_int_congr`: `x = (s x) / s` with
`s ∈ B \ v`, `s x ∈ B`, and `s` invertible modulo `v`). So a basis of `B / v` over `K` given by
elements `rⱼ ∈ B` is a basis of the residue field of the valuation (`val_span_of_B`,
`val_indep_of_B`).
-/

open IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L]

local notation "ι" => algebraMap B L

/-- **An element without pole at `v` is congruent to an element of `B`.** -/
theorem exists_int_congr (v : HeightOneSpectrum B) {x : L} (hx : v.valuation L x ≤ 1) :
    ∃ b : B, v.valuation L (x - ι b) < 1 := by
  classical
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hιb : ι b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).2 hb0
  -- `s` with `w(s) ≤ w(b)` away from `v` and `v(s) = 1`
  set n : HeightOneSpectrum B → ℕ := fun w ↦ (-log (w.valuation L (ι b))).toNat with hn
  set r : HeightOneSpectrum B → ℤ := fun w ↦ if w = v then 0 else (n w : ℤ) with hr
  have hr0 : ∀ w, b ∉ w.asIdeal → r w = 0 := fun w hw ↦ by
    have h1 : w.valuation L (ι b) = 1 := (w.valuation_eq_one_iff_notMem (K := L)).2 hw
    simp only [hr, hn, h1, log_one, neg_zero, Int.toNat_zero, Nat.cast_zero, ite_self]
  obtain ⟨y, hy, hyv⟩ := exists_val_eq (L := L) hb0 r hr0 v
  have hyv1 : v.valuation L y = 1 := by rw [hyv]; simp [hr]
  have hy1 : ∀ w : HeightOneSpectrum B, w.valuation L y ≤ 1 := fun w ↦
    (hy w).trans (by rw [← exp_zero, exp_le_exp]; simp only [hr]; split_ifs <;> simp)
  obtain ⟨s, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := B) L y hy1
  -- `s x ∈ B`
  have hsx : ∀ w : HeightOneSpectrum B, w.valuation L (ι s * (ι a / ι b)) ≤ 1 := fun w ↦ by
    by_cases hw : w = v
    · subst hw; rw [map_mul, hyv1, one_mul]; exact hx
    · rw [map_mul, map_div₀]
      have h1 : w.valuation L (ι s) ≤ w.valuation L (ι b) := by
        refine (hy w).trans (le_of_eq ?_)
        simp only [hr, if_neg hw, hn]
        exact (val_eq_exp_nat w hb0).symm
      have h2 : w.valuation L (ι b) ≠ 0 := (Valuation.ne_zero_iff _).2 hιb
      calc w.valuation L (ι s) * (w.valuation L (ι a) / w.valuation L (ι b)) ≤
            w.valuation L (ι b) * (w.valuation L (ι a) / w.valuation L (ι b)) :=
            mul_le_mul' h1 le_rfl
        _ = w.valuation L (ι a) := by rw [mul_div_cancel₀ _ h2]
        _ ≤ 1 := w.valuation_le_one (K := L) a
  obtain ⟨t0, ht0⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := B) L _ hsx
  -- `s` is invertible modulo `v`
  have hsv : s ∉ v.asIdeal := fun h ↦ by
    have := (v.valuation_lt_one_iff_mem (K := L) s).2 h
    rw [hyv1] at this; exact lt_irrefl _ this
  obtain ⟨t, c, hc, hct⟩ := v.isMaximal.exists_inv hsv
  have ht : s * t - 1 ∈ v.asIdeal := by
    rw [show s * t - 1 = -c by rw [← hct]; ring]; exact v.asIdeal.neg_mem hc
  -- `x ≡ (s x) t`
  refine ⟨t0 * t, ?_⟩
  have hsplit : ι a / ι b - ι (t0 * t) = ι a / ι b * (1 - ι (s * t)) := by
    rw [map_mul, ht0, map_mul]; ring
  rw [hsplit, map_mul]
  have h3 : v.valuation L (1 - ι (s * t)) < 1 := by
    rw [← map_one ι, ← map_sub, ← neg_sub, map_neg, Valuation.map_neg]
    exact (v.valuation_lt_one_iff_mem (K := L) _).2 ht
  calc v.valuation L (ι a / ι b) * v.valuation L (1 - ι (s * t)) ≤
        1 * v.valuation L (1 - ι (s * t)) := mul_le_mul' hx le_rfl
    _ < 1 := by rw [one_mul]; exact h3

variable {K : Type*} [Field K] (κ : K →+* B)

/-- **A spanning set of `B / v` spans the residue field of the valuation.** -/
theorem val_span_of_B (v : HeightOneSpectrum B) {d : ℕ} (r : Fin d → B)
    (hspan : ∀ x : B, ∃ c : Fin d → K, x - ∑ j, κ (c j) * r j ∈ v.asIdeal) {x : L}
    (hx : v.valuation L x ≤ 1) :
    ∃ c : Fin d → K, v.valuation L (x - ι (∑ j, κ (c j) * r j)) < 1 := by
  obtain ⟨b, hb⟩ := exists_int_congr v hx
  obtain ⟨c, hc⟩ := hspan b
  refine ⟨c, ?_⟩
  have h2 : v.valuation L (ι (b - ∑ j, κ (c j) * r j)) < 1 :=
    (v.valuation_lt_one_iff_mem (K := L) _).2 hc
  have : x - ι (∑ j, κ (c j) * r j) = (x - ι b) + ι (b - ∑ j, κ (c j) * r j) := by
    rw [map_sub]; ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt hb h2)

/-- **An independent set of `B / v` is independent in the residue field of the valuation.** -/
theorem val_indep_of_B (v : HeightOneSpectrum B) {d : ℕ} (r : Fin d → B)
    (hind : ∀ c : Fin d → K, ∑ j, κ (c j) * r j ∈ v.asIdeal → c = 0) (c : Fin d → K)
    (hc : v.valuation L (ι (∑ j, κ (c j) * r j)) < 1) : c = 0 :=
  hind c ((v.valuation_lt_one_iff_mem (K := L) _).1 hc)

end VerifiedRisch.R2
