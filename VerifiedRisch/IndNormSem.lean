import RischTragerBronstein.Computable.SysNorm
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The indicial norm does not vanish identically

For the denominator bound of `y′ + (A / Q) y = …` over `K(t)` (`Q` monic, `A` prime to `Q`), the
pole orders that can cancel are the natural roots `e` of `N(z) = det multMat(Q, A − z B)`
(`B = D Q`), by RTB's `det_multMat_eq_zero`. To bound them, `N` must not be the zero polynomial:

* `det_multMat_ne_zero`: the norm of a polynomial prime to `Q` is not zero;
* `exists_coprime_sub`: some `k ≤ deg Q` makes `A − k B` prime to `Q` (a prime factor of `Q`
  dividing `A − k B` for two values of `k` would divide `B`, then `A`).
-/

open Polynomial

namespace VerifiedRisch

open Tower.Sys

variable {K : Type*} [Field K]

/-- **The norm of a unit modulo `Q` is not zero.** -/
theorem det_multMat_ne_zero (Q P : K[X]) (hQ : Q.Monic) (hc : IsCoprime Q P) :
    (multMat Q P).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr h0
  set w : K[X] := ∑ j : Fin Q.natDegree, C (v j) * X ^ (j : ℕ) with hw
  have hcoeff : ∀ i : ℕ, w.coeff i = if h : i < Q.natDegree then v ⟨i, h⟩ else 0 := by
    intro i
    rw [hw, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj ↦ by
        rw [ite_eq_right]; exact fun h ↦ hj (Fin.ext h.symm)) (by simp)]
      simp
    · exact Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right]; omega
  have hwdeg : w.natDegree < Q.natDegree := by
    have hQpos : 0 < Q.natDegree := by
      obtain ⟨j0, -⟩ : ∃ j, v j ≠ 0 := by
        by_contra hn; push Not at hn; exact hv0 (funext hn)
      exact j0.pos
    refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_) (Nat.sub_lt hQpos one_pos)
    rw [hcoeff, dite_eq_right (by omega)]
  have hvec : coeffVec Q w = v := funext fun j ↦ by
    simp only [coeffVec, hcoeff, dite_eq_left j.isLt]
  rw [← hvec, multMat_mulVec Q P w hwdeg] at hv
  have hmod : (P * w) %ₘ Q = 0 := by
    have hlt : ((P * w) %ₘ Q).natDegree < Q.natDegree ∨ (P * w) %ₘ Q = 0 := by
      by_cases hz : (P * w) %ₘ Q = 0
      · exact Or.inr hz
      · left
        have := degree_modByMonic_lt (P * w) hQ
        exact (natDegree_lt_natDegree_iff hz).mpr this |>.trans_le le_rfl
    rcases hlt with hlt | hz
    · ext i
      by_cases hi : i < Q.natDegree
      · have := congrFun hv ⟨i, hi⟩
        simpa [coeffVec] using this
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]
    · exact hz
  have hdvd : Q ∣ w := hc.dvd_of_dvd_mul_left ((modByMonic_eq_zero_iff_dvd hQ).mp hmod)
  have hw0 : w = 0 := by
    by_contra hne
    exact absurd (natDegree_le_of_dvd hdvd hne) (by omega)
  apply hv0
  rw [← hvec, hw0]
  funext j; simp [coeffVec]

/-- **Some `k ≤ deg Q` makes `A − k B` prime to `Q`.** -/
theorem exists_coprime_sub [CharZero K] (A B Q : K[X]) (hQ : Q ≠ 0) (hc : IsCoprime A Q) :
    ∃ k : ℕ, k ≤ Q.natDegree ∧ IsCoprime Q (A - C (k : K) * B) := by
  classical
  by_contra hn
  push Not at hn
  have hp : ∀ k ∈ Finset.range (Q.natDegree + 1), ∃ p : K[X], Irreducible p ∧ p.Monic ∧ p ∣ Q ∧
      p ∣ A - C (k : K) * B := by
    intro k hk
    have hnc := hn k (by simpa [Nat.lt_succ_iff] using hk)
    by_contra hno
    push Not at hno
    refine hnc (isCoprime_of_irreducible_dvd (fun h ↦ hQ h.1) fun z hz hzQ hzA ↦ ?_)
    have hz0 : z ≠ 0 := hz.ne_zero
    refine hno (normalize z) ((normalize_associated z).symm.irreducible hz)
      (monic_normalize hz0) ((normalize_associated z).dvd.trans hzQ) ?_ |>.elim
    exact (normalize_associated z).dvd.trans hzA
  choose! p hp using hp
  have hcop : ((Finset.range (Q.natDegree + 1) : Finset ℕ) : Set ℕ).Pairwise (Function.onFun IsCoprime p) := by
    intro k hk l hl hkl
    obtain ⟨hk1, hk2, hk3, hk4⟩ := hp k hk
    obtain ⟨hl1, hl2, hl3, hl4⟩ := hp l hl
    refine (hk1.coprime_iff_not_dvd).mpr fun hdvd ↦ ?_
    have hpl : p k ∣ A - C (l : K) * B := hdvd.trans hl4
    have hB : p k ∣ B := by
      have h1 : p k ∣ C ((l : K) - k) * B := by
        have := dvd_sub hk4 hpl
        rwa [show A - C (k : K) * B - (A - C (l : K) * B) = C ((l : K) - k) * B by
          rw [C_sub]; ring] at this
      have hu : IsUnit (C ((l : K) - k)) :=
        isUnit_C.mpr (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hkl))).isUnit
      exact (hu.dvd_mul_left).mp h1
    have hA : p k ∣ A := by
      have := dvd_add hk4 (dvd_mul_of_dvd_right hB (C (k : K)))
      rwa [sub_add_cancel] at this
    exact hk1.not_isUnit (hc.isUnit_of_dvd' hA hk3)
  have hprod := Finset.prod_dvd_of_coprime hcop fun k hk ↦ (hp k hk).2.2.1
  have hdeg := natDegree_le_of_dvd hprod hQ
  rw [natDegree_prod_of_monic _ _ fun k hk ↦ (hp k hk).2.1] at hdeg
  have : Q.natDegree + 1 ≤ ∑ k ∈ Finset.range (Q.natDegree + 1), (p k).natDegree := by
    calc Q.natDegree + 1 = ∑ _k ∈ Finset.range (Q.natDegree + 1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk ↦ (hp k hk).1.natDegree_pos
  omega

end VerifiedRisch
