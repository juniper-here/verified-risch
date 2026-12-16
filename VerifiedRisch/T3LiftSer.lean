import RischTragerBronstein.Curves.NewtonT

/-!
# T3c (1): Newton's iteration at a root of known derivative order (series level)

For a root `ρ` of `Q ∈ F⟦T⟧[Y]` along which `Q′` has order `d`, and `z ≡ ρ mod T^{d+t}` (`t ≥ 1`):

* `newtonD_key`: `Q(z) = Tᵈ w`, `Q′(z) = Tᵈ u₀` with `u₀` a unit, and
  `(z − ρ) u₀ ≡ w mod T^{d+2t}`.

So the step `z ↦ z − w/u₀` (the Newton step with `Tᵈ` cancelled) takes the precision `d + t` to
`d + 2t`. This is the lift of the root approximations of a branch certificate past its precision
(T3c), with the order `d < prec` that the root check certifies.
-/

open Polynomial

namespace Curves

variable {F : Type*} [Field F]

local notation "XX" => (PowerSeries.X : PowerSeries F)

/-- `Tᵈ` divides a series whose coefficients below `d` vanish. -/
lemma exists_X_pow_mul {A : PowerSeries F} {d : ℕ} (h : ∀ i < d, PowerSeries.coeff i A = 0) :
    ∃ v, A = XX ^ d * v ∧ PowerSeries.constantCoeff v = PowerSeries.coeff d A := by
  obtain ⟨v, hv⟩ := (PowerSeries.X_pow_dvd_iff (n := d)).mpr h
  refine ⟨v, hv, ?_⟩
  rw [hv, PowerSeries.coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- **The key identity of one Newton step** at a root of derivative order `d`. -/
theorem newtonD_key (Q : (PowerSeries F)[X]) {ρ z : PowerSeries F} {d t : ℕ} (ht : 1 ≤ t)
    (hρ : Q.eval ρ = 0) (hd0 : ∀ i < d, PowerSeries.coeff i ((derivative Q).eval ρ) = 0)
    (hd1 : PowerSeries.coeff d ((derivative Q).eval ρ) ≠ 0) (hz : XX ^ (d + t) ∣ z - ρ) :
    ∃ w u₀ : PowerSeries F, Q.eval z = XX ^ d * w ∧ (derivative Q).eval z = XX ^ d * u₀ ∧
      PowerSeries.constantCoeff u₀ ≠ 0 ∧ XX ^ (d + 2 * t) ∣ (z - ρ) * u₀ - w := by
  obtain ⟨v, hv, hv0⟩ := exists_X_pow_mul hd0
  obtain ⟨ε, hε⟩ := hz
  set e := z - ρ with he
  have hze : z = ρ + e := by rw [he]; ring
  obtain ⟨k, hk⟩ := binomExpansion Q ρ e
  obtain ⟨k', hk'⟩ := binomExpansion (derivative Q) ρ e
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨v * XX ^ (d + (1 + t')) * ε + k * XX ^ (d + 2 * (1 + t')) * ε ^ 2,
    v + XX ^ (1 + t') * ε * ((derivative (derivative Q)).eval ρ + k' * e), ?_, ?_, ?_, ?_⟩
  · rw [hze, hk, hρ, hv, hε]; ring
  · rw [hze, hk', hv, hε]; ring
  · rw [map_add, map_mul, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega),
      zero_mul, zero_mul, add_zero, hv0]
    exact hd1
  · refine ⟨ε ^ 2 * ((derivative (derivative Q)).eval ρ + k' * e - k), ?_⟩
    rw [hε]; ring

/-- Cancelling `Tᵈ`: the coefficients of `w` are those of `Tᵈ w` shifted. -/
lemma coeff_of_X_pow_mul {A w : PowerSeries F} {d : ℕ} (h : A = XX ^ d * w) (m : ℕ) :
    PowerSeries.coeff m w = PowerSeries.coeff (m + d) A := by
  rw [h, PowerSeries.coeff_X_pow_mul']
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]

end Curves
