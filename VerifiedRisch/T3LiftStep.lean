import VerifiedRisch.T3LiftSer

/-!
# T3c (2): the truncated Newton step at a root of known derivative order

`nstepD H d L Z`: `Z − (H(Z)/Tᵈ) / (H_Y(Z)/Tᵈ)` on truncated series (precision `L`), the two
quotients by `Tᵈ` being the coefficient lists with the first `d` dropped.

* **`nstepD_spec`**: if `H_Y` has order `d` along the root `ρ` and `Z ≡ ρ mod T^{d+t}` (`t ≥ 1`),
  then `nstepD H d L Z ≡ ρ mod T^{min(L, d+2t)}`;
* **`newtonD_spec`**: `k` steps give `T^{min(L, d + 2ᵏ t)}`;
* **`liftD_spec`**: `liftD H d L Z` (`log₂ L + 1` steps) agrees with `ρ` modulo `T^L`.
-/

open Polynomial

namespace Curves

open CPoly Sup

variable {F : Type*} [Field F] [DecidableEq F]

local notation "XX" => (PowerSeries.X : PowerSeries F)

/-- **One Newton step** at derivative order `d`, to precision `L`. -/
def nstepD (H : BPoly F) (d L : ℕ) (Z : CPoly F) : CPoly F :=
  let q := divTrunc ((evalBT H Z (L + d)).drop d) ((evalBT (derivYB H) Z (L + d)).drop d) L
  (List.range L).map fun m ↦ Z.getD m 0 - q.getD m 0

/-- `k` Newton steps. -/
def newtonD (H : BPoly F) (d L : ℕ) : ℕ → CPoly F → CPoly F
  | 0, Z => Z
  | k + 1, Z => newtonD H d L k (nstepD H d L Z)

/-- **The lift** of an approximate root to precision `L`. -/
def liftD (H : BPoly F) (d L : ℕ) (Z : CPoly F) : CPoly F := newtonD H d L (Nat.log2 L + 1) Z

omit [DecidableEq F] in
lemma coeff_valT (Z : CPoly F) (m : ℕ) : PowerSeries.coeff m (valT Z) = Z.getD m 0 := by
  rw [valT, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, coeff_toPoly]

omit [DecidableEq F] in
lemma getD_drop (l : List F) (d m : ℕ) : (l.drop d).getD m 0 = l.getD (m + d) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
    Nat.add_comm]

/-- The dropped truncated evaluation computes `H(Z)/Tᵈ`. -/
lemma evalBT_drop (H : BPoly F) (Z : CPoly F) {L d : ℕ} {w : PowerSeries F}
    (hw : (HS H).eval (valT Z) = XX ^ d * w) {m : ℕ} (hm : m < L) :
    ((evalBT H Z (L + d)).drop d).getD m 0 = PowerSeries.coeff m w := by
  rw [getD_drop, evalBT_getD Z (L + d) H (m + d) (by omega), coeff_of_X_pow_mul hw, valT_eval,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]

/-- **One step** from precision `d + t` to `min(L, d + 2t)`. -/
theorem nstepD_spec (H : BPoly F) {d t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) {ρ : PowerSeries F}
    (hρ : (HS H).eval ρ = 0)
    (hd0 : ∀ i < d, PowerSeries.coeff i ((derivative (HS H)).eval ρ) = 0)
    (hd1 : PowerSeries.coeff d ((derivative (HS H)).eval ρ) ≠ 0) {Z : CPoly F}
    (hZ : XX ^ (d + t) ∣ valT Z - ρ) :
    XX ^ (min L (d + 2 * t)) ∣ valT (nstepD H d L Z) - ρ := by
  obtain ⟨w, u₀, hw, hu, hu0, hkey⟩ := newtonD_key (HS H) ht hρ hd0 hd1 hZ
  rw [derivative_HS] at hu
  set A := (evalBT H Z (L + d)).drop d
  set B := (evalBT (derivYB H) Z (L + d)).drop d
  set q := divTrunc A B L with hq
  have hA : ∀ m < L, A.getD m 0 = PowerSeries.coeff m w := fun m hm ↦ evalBT_drop H Z hw hm
  have hB : ∀ m < L, B.getD m 0 = PowerSeries.coeff m u₀ := fun m hm ↦
    evalBT_drop (derivYB H) Z hu hm
  have hB0 : B.getD 0 0 ≠ 0 := by
    rw [hB 0 hL, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hu0
  -- `u₀ q ≡ w`
  have h1 : XX ^ L ∣ u₀ * valT q - w := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    have e := coeff_mul_divTrunc A B hB0 L j hj
    rw [map_sub, PowerSeries.coeff_mul, ← hA j hj, ← e, coeff_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [coeff_valT, coeff_toPoly, coeff_toPoly, hB ij.1 (by omega)]
  -- the computed step
  have h2 : XX ^ L ∣ valT (nstepD H d L Z) - (valT Z - valT q) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sub, coeff_valT, coeff_valT, coeff_valT, nstepD,
      List.getD_eq_getElem _ _ (by simpa using hm)]
    simp only [List.getElem_map, List.getElem_range]
    exact sub_self _
  have hmin1 : XX ^ (min L (d + 2 * t)) ∣ XX ^ L := pow_dvd_pow _ (min_le_left _ _)
  have hmin2 : XX ^ (min L (d + 2 * t)) ∣ XX ^ (d + 2 * t) := pow_dvd_pow _ (min_le_right _ _)
  refine X_pow_dvd_of_mul_unit hu0 ?_
  have e : (valT (nstepD H d L Z) - ρ) * u₀ = (valT (nstepD H d L Z) - (valT Z - valT q)) * u₀ +
      ((valT Z - ρ) * u₀ - w) - (u₀ * valT q - w) := by ring
  rw [e]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (hmin1.trans h2) _) (hmin2.trans hkey))
    (hmin1.trans h1)

/-- **`k` steps** from precision `d + t` to `min(L, d + 2ᵏ t)`. -/
theorem newtonD_spec (H : BPoly F) {d L : ℕ} (hL : d + 1 ≤ L) {ρ : PowerSeries F}
    (hρ : (HS H).eval ρ = 0)
    (hd0 : ∀ i < d, PowerSeries.coeff i ((derivative (HS H)).eval ρ) = 0)
    (hd1 : PowerSeries.coeff d ((derivative (HS H)).eval ρ) ≠ 0) :
    ∀ (k t : ℕ) (Z : CPoly F), 1 ≤ t → XX ^ (d + t) ∣ valT Z - ρ →
      XX ^ (min L (d + 2 ^ k * t)) ∣ valT (newtonD H d L k Z) - ρ
  | 0, t, Z, _, hZ => by
    rw [pow_zero, one_mul]; exact (pow_dvd_pow _ (min_le_right _ _)).trans hZ
  | k + 1, t, Z, ht, hZ => by
    rw [newtonD]
    have h1 := nstepD_spec H (L := L) ht (by omega) hρ hd0 hd1 hZ
    rcases le_total L (d + 2 * t) with h | h
    · rw [min_eq_left h] at h1
      have h2 := newtonD_spec H hL hρ hd0 hd1 k (L - d) (nstepD H d L Z) (by omega)
        (by rw [Nat.add_sub_cancel' (by omega)]; exact h1)
      refine (pow_dvd_pow _ ?_).trans h2
      have : L ≤ d + 2 ^ k * (L - d) := by
        have := Nat.le_mul_of_pos_left (L - d) (Nat.two_pow_pos k)
        omega
      omega
    · rw [min_eq_right h] at h1
      have h2 := newtonD_spec H hL hρ hd0 hd1 k (2 * t) (nstepD H d L Z) (by omega) h1
      rw [pow_succ, mul_assoc]; exact h2

/-- **The lift agrees with the root** modulo `T^L`, from an approximation modulo `T^{d+1}`. -/
theorem liftD_spec (H : BPoly F) {d L : ℕ} (hL : d + 1 ≤ L) {ρ : PowerSeries F}
    (hρ : (HS H).eval ρ = 0)
    (hd0 : ∀ i < d, PowerSeries.coeff i ((derivative (HS H)).eval ρ) = 0)
    (hd1 : PowerSeries.coeff d ((derivative (HS H)).eval ρ) ≠ 0) {Z : CPoly F}
    (hZ : XX ^ (d + 1) ∣ valT Z - ρ) : XX ^ L ∣ valT (liftD H d L Z) - ρ := by
  have h := newtonD_spec H hL hρ hd0 hd1 (Nat.log2 L + 1) 1 Z le_rfl hZ
  have hl : L < 2 ^ (Nat.log2 L + 1) := Nat.lt_log2_self
  rwa [min_eq_left (by omega)] at h

end Curves
