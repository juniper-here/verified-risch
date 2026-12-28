import Mathlib

open Polynomial

namespace VerifiedRisch

variable {F : Type*} [Field F] [CharZero F]

omit [CharZero F] in
private lemma deriv_split (q r : F[X]) (n : ℕ) :
    derivative (q ^ (n + 1) * r) =
      q ^ n * (C ((n : F) + 1) * derivative q * r + q * derivative r) := by
  rw [derivative_mul, derivative_pow]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
  ring

private lemma not_dvd_deriv {q : F[X]} (hq : Irreducible q) (r : F[X]) (n : ℕ)
    (hr : ¬ q ∣ r) : ¬ q ^ (n + 1) ∣ derivative (q ^ (n + 1) * r) := by
  intro h
  rw [deriv_split, pow_succ] at h
  have h0 : q ^ n ≠ 0 := pow_ne_zero _ hq.ne_zero
  have h1 : q ∣ C ((n : F) + 1) * derivative q * r + q * derivative r :=
    (mul_dvd_mul_iff_left h0).1 h
  have h2 : q ∣ C ((n : F) + 1) * derivative q * r :=
    (dvd_add_left (dvd_mul_right q _)).1 h1
  have hpr := hq.prime
  have hn : (n : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rcases hpr.dvd_or_dvd h2 with h3 | h3
  · rcases hpr.dvd_or_dvd h3 with h4 | h4
    · exact hq.not_isUnit (isUnit_of_dvd_unit h4 (isUnit_C.2 (Ne.isUnit hn)))
    · have hd : derivative q ≠ 0 := by
        intro h0
        have := derivative_eq_zero.1 h0
        have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hq)
        omega
      have := degree_le_of_dvd h4 hd
      have := degree_derivative_lt hq.ne_zero
      exact absurd (lt_of_le_of_lt ‹_› ‹_›) (lt_irrefl _)
  · exact hr h3

/-- `Q = p / gcd(p, p′)` is squarefree. `G` is any gcd of `p` and `p′`. -/
theorem squarefree_div_gcd (p Q G : F[X]) (hp : p ≠ 0) (hQG : p = Q * G)
    (hmax : ∀ k, k ∣ p → k ∣ derivative p → k ∣ G) : Squarefree Q := by
  intro x hx
  by_contra hxu
  obtain ⟨q, hq, hqx⟩ := WfDvdMonoid.exists_irreducible_factor hxu
    (by rintro rfl; simp at hx; subst hx; simp at hQG; exact hp hQG)
  have hqQ : q * q ∣ Q := (mul_dvd_mul hqx hqx).trans hx
  obtain ⟨m, r, hr, hpr⟩ := WfDvdMonoid.max_power_factor hp hq
  have hqp : q ∣ p := hQG ▸ (dvd_mul_right q q |>.trans hqQ |>.trans (dvd_mul_right _ _))
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := by
    rcases m with _ | n
    · simp at hpr; exact absurd (hpr ▸ hqp) hr
    · exact ⟨n, rfl⟩
  have hd : q ^ n ∣ derivative p := by
    rw [hpr, deriv_split]; exact dvd_mul_right _ _
  have hpn : q ^ n ∣ p := by
    rw [hpr]; exact (pow_dvd_pow q (Nat.le_succ n)).trans (dvd_mul_right _ _)
  have hG := hmax _ hpn hd
  obtain ⟨s, hs⟩ := hqQ
  obtain ⟨g, hg⟩ := hG
  have : q ^ (n + 1 + 1) ∣ q ^ (n + 1) * r := by
    rw [← hpr, hQG, hs, hg]
    exact ⟨s * g, by ring⟩
  have := (mul_dvd_mul_iff_left (pow_ne_zero _ hq.ne_zero)).1
    (by simpa [pow_succ, mul_comm] using this : q ^ (n + 1) * q ∣ q ^ (n + 1) * r)
  exact hr this

/-- Every irreducible factor of `p` divides `Q = p / gcd(p, p′)`. -/
theorem irreducible_dvd_div_gcd (p Q G : F[X]) (hp : p ≠ 0) (hQG : p = Q * G)
    (hG : G ∣ derivative p) {q : F[X]} (hq : Irreducible q) (hqp : q ∣ p) : q ∣ Q := by
  by_contra hQ
  obtain ⟨m, r, hr, hpr⟩ := WfDvdMonoid.max_power_factor hp hq
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := by
    rcases m with _ | n
    · simp at hpr; exact absurd (hpr ▸ hqp) hr
    · exact ⟨n, rfl⟩
  have h1 : q ^ (n + 1) ∣ Q * G := hQG ▸ hpr ▸ dvd_mul_right _ _
  have h2 : q ^ (n + 1) ∣ G := hq.prime.pow_dvd_of_dvd_mul_left _ hQ h1
  have h3 : q ^ (n + 1) ∣ derivative (q ^ (n + 1) * r) := hpr ▸ h2.trans hG
  exact not_dvd_deriv hq r n hr h3

end VerifiedRisch
