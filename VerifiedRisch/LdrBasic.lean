import Mathlib.FieldTheory.Differential.Basic

/-!
# The class of `w`'s for the log-derivative test (DESIGN D7)

`IsE h`: `h = G′ + q · v′ / v` for some `G`, rational `q` and `v ≠ 0`. Over `K(t)` the
log-derivative test asks this of every `wᵢ`; the class contains every derivative and every
logarithmic derivative and is closed under sums and rational multiples (`isE_add`, `isE_qsmul`,
`isE_deriv`, `isE_logDeriv`), as the field interface requires.
-/

open Differential

namespace VerifiedRisch

variable {L : Type*} [Field L] [Differential L]

lemma deriv_ratCast [CharZero L] (q : ℚ) : ((q : L))′ = 0 := by
  have hd : ((q.den : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h : ((q.den : ℕ) : L) * (q : L) = (q.num : L) := by
    rw [Rat.cast_def]; field_simp
  have h2 := congrArg (fun y : L ↦ y′) h
  simp only [Derivation.leibniz, Derivation.map_natCast, Derivation.map_intCast, smul_eq_mul,
    mul_zero, add_zero] at h2
  exact (mul_eq_zero.mp h2).resolve_left hd

lemma logDeriv_inv' (a : L) : logDeriv a⁻¹ = -logDeriv a := by
  by_cases ha : a = 0
  · simp [ha, Differential.logDeriv_zero]
  · have h := Differential.logDeriv_mul _ _ (inv_ne_zero ha) ha
    rw [inv_mul_cancel₀ ha, Differential.logDeriv_one] at h
    linear_combination -h

lemma logDeriv_zpowZ (a : L) (n : ℤ) : logDeriv (a ^ n) = n * logDeriv a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, Differential.logDeriv_pow, Int.cast_natCast]
  · rw [zpow_neg, zpow_natCast, logDeriv_inv', Differential.logDeriv_pow, Int.cast_neg, Int.cast_natCast,
      neg_mul]

/-- Every logarithmic derivative is one of a nonzero element. -/
lemma exists_ne_zero_logDeriv (v : L) : ∃ v' : L, v' ≠ 0 ∧ logDeriv v' = logDeriv v := by
  by_cases hv : v = 0
  · exact ⟨1, one_ne_zero, by rw [hv, Differential.logDeriv_one, Differential.logDeriv_zero]⟩
  · exact ⟨v, hv, rfl⟩

/-- A rational combination of two logarithmic derivatives is a rational multiple of one. -/
lemma qlog_add [CharZero L] (q₁ q₂ : ℚ) (v₁ v₂ : L) (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) :
    ∃ (q : ℚ) (v : L), v ≠ 0 ∧
      (q₁ : L) * logDeriv v₁ + (q₂ : L) * logDeriv v₂ = (q : L) * logDeriv v := by
  set d : ℕ := q₁.den * q₂.den
  have hd : (d : ℚ) ≠ 0 := by positivity
  have hd' : ((d : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  set a₁ : ℤ := q₁.num * q₂.den
  set a₂ : ℤ := q₂.num * q₁.den
  have e₁ : (q₁ : L) = (a₁ : L) / (d : L) := by
    have : q₁ = (a₁ : ℚ) / (d : ℚ) := by
      simp only [a₁, d, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      rw [mul_div_mul_right _ _ (by exact_mod_cast q₂.den_nz), Rat.num_div_den]
    rw [this]; push_cast; ring
  have e₂ : (q₂ : L) = (a₂ : L) / (d : L) := by
    have : q₂ = (a₂ : ℚ) / (d : ℚ) := by
      simp only [a₂, d, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      rw [mul_comm (q₁.den : ℚ), mul_div_mul_right _ _ (by exact_mod_cast q₁.den_nz),
        Rat.num_div_den]
    rw [this]; push_cast; ring
  refine ⟨1 / (d : ℚ), v₁ ^ a₁ * v₂ ^ a₂, mul_ne_zero (zpow_ne_zero _ h₁) (zpow_ne_zero _ h₂), ?_⟩
  rw [Differential.logDeriv_mul _ _ (zpow_ne_zero _ h₁) (zpow_ne_zero _ h₂), logDeriv_zpowZ, logDeriv_zpowZ, e₁, e₂]
  push_cast
  field_simp

variable (L) in
/-- `h = G′ + q · v′ / v` with `q` rational and `v ≠ 0`. -/
def IsE [CharZero L] (h : L) : Prop :=
  ∃ (G v : L) (q : ℚ), v ≠ 0 ∧ h = G′ + (q : L) * logDeriv v

variable [CharZero L]

lemma isE_add {h₁ h₂ : L} (e₁ : IsE L h₁) (e₂ : IsE L h₂) : IsE L (h₁ + h₂) := by
  obtain ⟨G₁, v₁, q₁, hv₁, rfl⟩ := e₁
  obtain ⟨G₂, v₂, q₂, hv₂, rfl⟩ := e₂
  obtain ⟨q, v, hv, hq⟩ := qlog_add q₁ q₂ v₁ v₂ hv₁ hv₂
  refine ⟨G₁ + G₂, v, q, hv, ?_⟩
  rw [map_add]; linear_combination hq

lemma isE_qsmul (r : ℚ) {h : L} (e : IsE L h) : IsE L ((r : L) * h) := by
  obtain ⟨G, v, q, hv, rfl⟩ := e
  refine ⟨(r : L) * G, v, r * q, hv, ?_⟩
  rw [Derivation.leibniz, deriv_ratCast, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  push_cast; ring

lemma isE_deriv (g : L) : IsE L g′ :=
  ⟨g, 1, 0, one_ne_zero, by simp⟩

lemma isE_logDeriv (v : L) : IsE L (logDeriv v) := by
  obtain ⟨v', hv', he⟩ := exists_ne_zero_logDeriv v
  exact ⟨0, v', 1, hv', by rw [he]; simp⟩

lemma isE_zero : IsE L (0 : L) := by simpa using isE_deriv (0 : L)

lemma isE_sum {ι : Type*} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, IsE L (f i)) :
    IsE L (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isE_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isE_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end VerifiedRisch
