import VerifiedRisch.SeidLocal
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Seidenberg at one place

For a Dedekind domain `B` with fraction field `L` and a height-one prime `v`, the local step
(`deriv_mem`) applies to the valuation ring of `v`: if `v(x) ≤ 1` then `v(x′) ≤ 1`.
`val_deriv_lt_one` (`deriv_mem_max`): if moreover `v(a′) < 1` on `K₀`, then `v(x′) < 1`.
-/

open Polynomial Differential WithZero IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.Seid

variable {L : Type*} [Field L] [CharZero L] [Differential L]
  {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra B L] [IsFractionRing B L]

local notation "ι" => algebraMap B L

lemma le_exp_neg_one {x : ℤᵐ⁰} (hx : x < 1) : x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  rw [← exp_log h0] at hx ⊢
  rw [← exp_zero, exp_lt_exp] at hx
  rw [exp_le_exp]; omega

variable (v : HeightOneSpectrum B)

lemma dvd_of_lt_one {π y : L} (hπ : v.valuation L π = exp (-1)) (hy : v.valuation L y < 1) :
    ∃ y1, v.valuation L y1 ≤ 1 ∧ y = π * y1 := by
  have hπ0 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact exp_ne_zero hπ.symm
  refine ⟨y / π, ?_, by field_simp⟩
  rw [map_div₀, hπ, div_le_iff₀ (by simp [exp_ne_zero, zero_lt_iff]), one_mul]
  exact le_exp_neg_one hy

/-- **Seidenberg at one place.** -/
theorem val_deriv_le_one (K0 : Subfield L) (hK0 : ∀ a ∈ K0, ∃ b : B, ι b = a)
    (hK0d : ∀ a ∈ K0, v.valuation L a′ ≤ 1) {z : B} (hz : z ∈ v.asIdeal) (hz0 : z ≠ 0) {c : B}
    (hzc : (ι z)′ = ι z * ι c) {d : B} (hd0 : d ≠ 0) (hd : ∀ b : B, ∃ b' : B, ι d * (ι b)′ = ι b')
    {α : B} {g : L[X]} (hg : ∀ i, g.coeff i ∈ K0) (hgα : ∃ β ∈ v.asIdeal, g.eval (ι α) = ι β)
    (hg' : ∃ γ ∉ v.asIdeal, (derivative g).eval (ι α) = ι γ)
    (hres : ∀ b : B, ∃ h : L[X], (∀ i, h.coeff i ∈ K0) ∧ ∃ β ∈ v.asIdeal,
      ι b = h.eval (ι α) + ι β)
    (x : L) (hx : v.valuation L x ≤ 1) : v.valuation L x′ ≤ 1 := by
  set w := v.valuation L
  set O := w.valuationSubring.toSubring
  have hO : ∀ y, y ∈ O ↔ w y ≤ 1 := fun y ↦ Valuation.mem_valuationSubring_iff _ _
  have hB : ∀ b : B, ι b ∈ O := fun b ↦ (hO _).2 (v.valuation_le_one (K := L) b)
  have hBv : ∀ b ∈ v.asIdeal, w (ι b) < 1 := fun b hb ↦ (v.valuation_lt_one_iff_mem (K := L) b).2 hb
  have hBu : ∀ b ∉ v.asIdeal, w (ι b) = 1 := fun b hb ↦
    (v.valuation_eq_one_iff_notMem (K := L)).2 hb
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer L
  have hπ0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact exp_ne_zero hπ.symm
  have hπO : π ∈ O := (hO _).2 (by rw [hπ, exp_le_one_iff]; omega)
  have hι : ∀ b : B, b ≠ 0 → ι b ≠ 0 := fun b hb ↦
    (map_ne_zero_iff _ (IsFractionRing.injective B L)).2 hb
  have hpow : ∀ b : B, b ≠ 0 → ∃ n : ℕ, w (ι b) = w π ^ n := fun b hb ↦ by
    have h0 : w (ι b) ≠ 0 := (Valuation.ne_zero_iff _).2 (hι b hb)
    have hle : log (w (ι b)) ≤ 0 := by
      rw [← exp_le_one_iff, exp_log h0]; exact (hO _).1 (hB b)
    refine ⟨(-log (w (ι b))).toNat, ?_⟩
    rw [hπ, ← exp_nsmul, ← exp_log h0, log_exp]
    congr 1; rw [nsmul_eq_mul, Int.toNat_of_nonneg (by omega)]; ring
  have hwπ : w π ≠ 0 := by rw [hπ]; exact exp_ne_zero
  have hunit : ∀ y, w y = 1 → y ∈ O ∧ y⁻¹ ∈ O ∧ y ≠ 0 := fun y hy ↦
    ⟨(hO _).2 hy.le, (hO _).2 (by rw [map_inv₀, hy, inv_one]),
      fun h ↦ by rw [h, map_zero] at hy; exact zero_ne_one hy⟩
  -- `z = π^e u`
  obtain ⟨e, he⟩ := hpow z hz0
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · rw [pow_zero] at he; exact absurd he (hBv z hz).ne
    · exact h
  have hu := hunit (ι z / π ^ e) (by rw [map_div₀, map_pow, he, div_self (pow_ne_zero _ hwπ)])
  -- the bound
  obtain ⟨N, hN⟩ := hpow d hd0
  have hNO : ∀ y ∈ O, π ^ N * y′ ∈ O := fun y hy ↦ by
    obtain ⟨n, ⟨s, hs⟩, hns⟩ := v.exists_primeCompl_mul_eq_of_integer (K := L) y ((hO y).1 hy)
    have hs1 := hunit _ (hBu s hs)
    obtain ⟨n1, hn1⟩ := hd n
    obtain ⟨s1, hs1'⟩ := hd s
    have hdy : ι d * y′ = (ι n1 - y * ι s1) * (ι s)⁻¹ := by
      have h1 := congrArg (fun q ↦ q′) hns
      simp only [Derivation.leibniz, smul_eq_mul] at h1
      rw [← hn1, ← hs1', ← h1]; field_simp [hs1.2.2]; ring
    have hmem : ι d * y′ ∈ O := by
      rw [hdy]; exact O.mul_mem (O.sub_mem (hB _) (O.mul_mem hy (hB _))) hs1.2.1
    rw [hO] at hmem ⊢
    rwa [map_mul, map_pow, ← hN, ← map_mul]
  have hsmall : ∀ q, w q < 1 → ∃ y1 ∈ O, q = π * y1 := fun q hq ↦ by
    obtain ⟨y1, h1, h2⟩ := dvd_of_lt_one v hπ hq
    exact ⟨y1, (hO _).2 h1, h2⟩
  have hresO : ∀ y ∈ O, ∃ h : L[X], (∀ i, h.coeff i ∈ K0) ∧ ∃ y1 ∈ O,
      y = h.eval (ι α) + π * y1 := fun y hy ↦ by
    obtain ⟨n, ⟨s, hs⟩, hns⟩ := v.exists_primeCompl_mul_eq_of_integer (K := L) y ((hO y).1 hy)
    obtain ⟨s', i, hi, hsi⟩ := v.isMaximal.exists_inv hs
    obtain ⟨h, hh, β, hβ, hnb⟩ := hres (n * s')
    have hy' : y = h.eval (ι α) + (ι β + y * ι i) := by
      have h1 : y = y * ι (s' * s + i) := by rw [hsi, map_one, mul_one]
      rw [← add_assoc, ← hnb, map_mul, ← hns]
      conv_lhs => rw [h1]
      rw [map_add, map_mul]; ring
    have hlt : w (ι β + y * ι i) < 1 := by
      refine Valuation.map_add_lt _ (hBv β hβ) ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((hO y).1 hy)) (hBv i hi)
    obtain ⟨y1, hy1, hq⟩ := hsmall _ hlt
    exact ⟨h, hh, y1, hy1, by rw [hy', hq]⟩
  obtain ⟨β, hβ, hgβ⟩ := hgα
  obtain ⟨γ, hγ, hgγ⟩ := hg'
  have hγu := hunit (ι γ) (hBu γ hγ)
  obtain ⟨y2, hy2, hβy⟩ := hsmall _ (hBv β hβ)
  exact deriv_mem O K0 (fun a ha ↦ by obtain ⟨b, rfl⟩ := hK0 a ha; exact hB b)
    (fun a ha ↦ (hO _).2 (hK0d a ha)) hπO
    (hι z hz0) he1 (show ι z = π ^ e * (ι z / π ^ e) by field_simp) hu.1 hu.2.1 (hB c) hzc
    (hB α) hg ⟨y2, hy2, by rw [hgβ, hβy]⟩ (by rw [hgγ]; exact hγu.2.2)
    (by rw [hgγ]; exact hγu.2.1) hresO N hNO x ((hO x).2 hx)

/-- **Seidenberg at one place, strictly**: if moreover `v(a′) < 1` on `K₀`, then `v(x) ≤ 1`
implies `v(x′) < 1`. -/
theorem val_deriv_lt_one (K0 : Subfield L) (hK0 : ∀ a ∈ K0, ∃ b : B, ι b = a)
    (hK0d : ∀ a ∈ K0, v.valuation L a′ ≤ 1) {z : B} (hz : z ∈ v.asIdeal) (hz0 : z ≠ 0) {c : B}
    (hzc : (ι z)′ = ι z * ι c) {d : B} (hd0 : d ≠ 0) (hd : ∀ b : B, ∃ b' : B, ι d * (ι b)′ = ι b')
    {α : B} {g : L[X]} (hg : ∀ i, g.coeff i ∈ K0) (hgα : ∃ β ∈ v.asIdeal, g.eval (ι α) = ι β)
    (hg' : ∃ γ ∉ v.asIdeal, (derivative g).eval (ι α) = ι γ)
    (hres : ∀ b : B, ∃ h : L[X], (∀ i, h.coeff i ∈ K0) ∧ ∃ β ∈ v.asIdeal,
      ι b = h.eval (ι α) + ι β)
    (hK0s : ∀ a ∈ K0, v.valuation L a′ < 1)
    (x : L) (hx : v.valuation L x ≤ 1) : v.valuation L x′ < 1 := by
  have hall := val_deriv_le_one v K0 hK0 hK0d hz hz0 hzc hd0 hd hg hgα hg' hres
  set w := v.valuation L
  set O := w.valuationSubring.toSubring
  have hO : ∀ y, y ∈ O ↔ w y ≤ 1 := fun y ↦ Valuation.mem_valuationSubring_iff _ _
  have hB : ∀ b : B, ι b ∈ O := fun b ↦ (hO _).2 (v.valuation_le_one (K := L) b)
  have hBv : ∀ b ∈ v.asIdeal, w (ι b) < 1 := fun b hb ↦ (v.valuation_lt_one_iff_mem (K := L) b).2 hb
  have hBu : ∀ b ∉ v.asIdeal, w (ι b) = 1 := fun b hb ↦
    (v.valuation_eq_one_iff_notMem (K := L)).2 hb
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer L
  have hπ0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact exp_ne_zero hπ.symm
  have hπO : π ∈ O := (hO _).2 (by rw [hπ, exp_le_one_iff]; omega)
  have hι : ∀ b : B, b ≠ 0 → ι b ≠ 0 := fun b hb ↦
    (map_ne_zero_iff _ (IsFractionRing.injective B L)).2 hb
  have hpow : ∀ b : B, b ≠ 0 → ∃ n : ℕ, w (ι b) = w π ^ n := fun b hb ↦ by
    have h0 : w (ι b) ≠ 0 := (Valuation.ne_zero_iff _).2 (hι b hb)
    have hle : log (w (ι b)) ≤ 0 := by
      rw [← exp_le_one_iff, exp_log h0]; exact (hO _).1 (hB b)
    refine ⟨(-log (w (ι b))).toNat, ?_⟩
    rw [hπ, ← exp_nsmul, ← exp_log h0, log_exp]
    congr 1; rw [nsmul_eq_mul, Int.toNat_of_nonneg (by omega)]; ring
  have hwπ : w π ≠ 0 := by rw [hπ]; exact exp_ne_zero
  have hunit : ∀ y, w y = 1 → y ∈ O ∧ y⁻¹ ∈ O ∧ y ≠ 0 := fun y hy ↦
    ⟨(hO _).2 hy.le, (hO _).2 (by rw [map_inv₀, hy, inv_one]),
      fun h ↦ by rw [h, map_zero] at hy; exact zero_ne_one hy⟩
  -- `z = π^e u`
  obtain ⟨e, he⟩ := hpow z hz0
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · rw [pow_zero] at he; exact absurd he (hBv z hz).ne
    · exact h
  have hu := hunit (ι z / π ^ e) (by rw [map_div₀, map_pow, he, div_self (pow_ne_zero _ hwπ)])
  -- the bound
  obtain ⟨N, hN⟩ := hpow d hd0
  have hNO : ∀ y ∈ O, π ^ N * y′ ∈ O := fun y hy ↦ by
    obtain ⟨n, ⟨s, hs⟩, hns⟩ := v.exists_primeCompl_mul_eq_of_integer (K := L) y ((hO y).1 hy)
    have hs1 := hunit _ (hBu s hs)
    obtain ⟨n1, hn1⟩ := hd n
    obtain ⟨s1, hs1'⟩ := hd s
    have hdy : ι d * y′ = (ι n1 - y * ι s1) * (ι s)⁻¹ := by
      have h1 := congrArg (fun q ↦ q′) hns
      simp only [Derivation.leibniz, smul_eq_mul] at h1
      rw [← hn1, ← hs1', ← h1]; field_simp [hs1.2.2]; ring
    have hmem : ι d * y′ ∈ O := by
      rw [hdy]; exact O.mul_mem (O.sub_mem (hB _) (O.mul_mem hy (hB _))) hs1.2.1
    rw [hO] at hmem ⊢
    rwa [map_mul, map_pow, ← hN, ← map_mul]
  have hsmall : ∀ q, w q < 1 → ∃ y1 ∈ O, q = π * y1 := fun q hq ↦ by
    obtain ⟨y1, h1, h2⟩ := dvd_of_lt_one v hπ hq
    exact ⟨y1, (hO _).2 h1, h2⟩
  have hresO : ∀ y ∈ O, ∃ h : L[X], (∀ i, h.coeff i ∈ K0) ∧ ∃ y1 ∈ O,
      y = h.eval (ι α) + π * y1 := fun y hy ↦ by
    obtain ⟨n, ⟨s, hs⟩, hns⟩ := v.exists_primeCompl_mul_eq_of_integer (K := L) y ((hO y).1 hy)
    obtain ⟨s', i, hi, hsi⟩ := v.isMaximal.exists_inv hs
    obtain ⟨h, hh, β, hβ, hnb⟩ := hres (n * s')
    have hy' : y = h.eval (ι α) + (ι β + y * ι i) := by
      have h1 : y = y * ι (s' * s + i) := by rw [hsi, map_one, mul_one]
      rw [← add_assoc, ← hnb, map_mul, ← hns]
      conv_lhs => rw [h1]
      rw [map_add, map_mul]; ring
    have hlt : w (ι β + y * ι i) < 1 := by
      refine Valuation.map_add_lt _ (hBv β hβ) ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((hO y).1 hy)) (hBv i hi)
    obtain ⟨y1, hy1, hq⟩ := hsmall _ hlt
    exact ⟨h, hh, y1, hy1, by rw [hy', hq]⟩
  obtain ⟨β, hβ, hgβ⟩ := hgα
  obtain ⟨γ, hγ, hgγ⟩ := hg'
  have hγu := hunit (ι γ) (hBu γ hγ)
  obtain ⟨y2, hy2, hβy⟩ := hsmall _ (hBv β hβ)
  obtain ⟨o, ho, hxo⟩ := deriv_mem_max O K0 (fun a ha ↦ by obtain ⟨b, rfl⟩ := hK0 a ha; exact hB b)
    hπO (hι z hz0) he1 (show ι z = π ^ e * (ι z / π ^ e) by field_simp) hu.1 hu.2.1 (hB c) hzc
    (hB α) hg ⟨y2, hy2, by rw [hgβ, hβy]⟩ (by rw [hgγ]; exact hγu.2.2)
    (by rw [hgγ]; exact hγu.2.1) hresO (fun a ha ↦ hsmall _ (hK0s a ha))
    (fun y hy ↦ (hO _).2 (hall y ((hO y).1 hy))) x ((hO x).2 hx)
  rw [hxo, map_mul, hπ]
  calc exp (-1) * w o ≤ exp (-1) * 1 := mul_le_mul_right ((hO o).1 ho) _
    _ < 1 := by rw [mul_one, ← exp_zero, exp_lt_exp]; omega

end VerifiedRisch.Seid
