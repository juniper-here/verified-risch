import VerifiedRisch.R2Places

/-!
# Ramification is at most the degree (milestone 2, step 6e, bridge T2c)

`Br.ram_le`: if `v` is a root of a monic polynomial of degree `n` over `C[x]` and has a zero
along the finite branch `β` (`x = a + Tᴺ`), then `N ≤ n · ord_β v`. So a zero of an integral
element along `β` has order at least `N / n`, whatever `N` is (the branch's `N` need not be its
ramification index: `r` may be a series in a power of `T`).

The proof is a unique-minimum argument (`ram_series`): the coefficients of the equation, seen
along `β`, have order `0` or at least `N`; if `n · ord v < N`, the term of least index among
those with a unit coefficient has the least order, alone, so the equation cannot hold.
-/

open Polynomial HahnSeries IntermediateField

set_option linter.unusedSectionVars false

namespace Curves

open Differential

/-- **The unique-minimum argument.** A root `s` with `0 < ord s` of a monic polynomial whose
lower coefficients have order `0` or at least `N` has `N ≤ deg · ord s`. -/
theorem ram_series {K' : Type*} [Field K'] (P : (LaurentSeries K')[X]) (hP : P.Monic) (N : ℤ)
    (hc : ∀ i < P.natDegree, P.coeff i = 0 ∨ (P.coeff i).order = 0 ∨ N ≤ (P.coeff i).order)
    (s : LaurentSeries K') (hs : 0 < s.order) (hr : P.eval s = 0) :
    N ≤ P.natDegree * s.order := by
  classical
  by_contra hlt
  push Not at hlt
  set n := P.natDegree
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, order_zero] at hs; exact lt_irrefl _ hs
  set I := (Finset.range (n + 1)).filter fun i ↦ P.coeff i ≠ 0 ∧ (P.coeff i).order = 0
  have hnI : n ∈ I := by
    simp only [I, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_, ?_⟩ <;> rw [show P.coeff n = 1 from hP] <;> simp
  set i0 := I.min' ⟨n, hnI⟩
  have hi0 : i0 ∈ I := I.min'_mem _
  have hi0n : i0 ≤ n := I.min'_le n hnI
  simp only [I, Finset.mem_filter, Finset.mem_range] at hi0
  set m0 : ℤ := i0 * s.order
  have hord : ∀ i, P.coeff i ≠ 0 → (P.coeff i * s ^ i).order = (P.coeff i).order + i * s.order :=
    fun i hci ↦ by rw [order_mul hci (pow_ne_zero _ hs0), order_pow]; simp
  have hzero : ∀ i ∈ Finset.range (n + 1), i ≠ i0 → (P.coeff i * s ^ i).coeff m0 = 0 := by
    intro i hi hne
    rcases eq_or_ne (P.coeff i) 0 with h | h
    · rw [h, zero_mul, HahnSeries.coeff_zero]
    refine coeff_eq_zero_of_lt_order ?_
    rw [hord i h]
    by_cases hiI : (P.coeff i).order = 0
    · have hle : i0 ≤ i := I.min'_le i (by
        simp only [I, Finset.mem_filter, Finset.mem_range]
        exact ⟨Finset.mem_range.1 hi, h, hiI⟩)
      have : i0 < i := lt_of_le_of_ne hle (Ne.symm hne)
      rw [hiI, zero_add]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast this) hs
    · have hin : i < n := by
        refine lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) fun hin ↦ hiI ?_
        rw [hin, show P.coeff n = 1 from hP, order_one]
      rcases hc i hin with h' | h' | h'
      · exact absurd h' h
      · exact absurd h' hiI
      · have : m0 ≤ n * s.order :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hi0n) hs.le
        have : (0 : ℤ) ≤ i * s.order := mul_nonneg (by positivity) hs.le
        linarith
  have hev : (P.eval s).coeff m0 = (P.coeff i0 * s ^ i0).coeff m0 := by
    rw [eval_eq_sum_range, HahnSeries.coeff_sum, Finset.sum_eq_single i0 hzero
      (fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi0n)) h)]
  have hne : (P.coeff i0 * s ^ i0).coeff m0 ≠ 0 := by
    have h := hord i0 hi0.2.1
    rw [hi0.2.2, zero_add] at h
    change (P.coeff i0 * s ^ i0).coeff (i0 * s.order) ≠ 0
    rw [← h]
    exact fun h0 ↦ mul_ne_zero hi0.2.1 (pow_ne_zero _ hs0) (coeff_order_eq_zero.1 h0)
  rw [hr, HahnSeries.coeff_zero] at hev
  exact hne hev.symm

variable {C L : Type*} [Field C] [CharZero C] [DecidableEq C] [Field L] [CharZero L] [Algebra C L]
variable {S : CurveData C L} {K' : Type*} [Field K'] [CharZero K'] [Algebra C K']

/-- **Ramification is at most the degree**: a root `v` of a monic polynomial of degree `n` over
`C[x]` with a zero along `β` has `N ≤ n · ord_β v`. -/
theorem Br.ram_le (β : Br S K') (v : C⟮S.x⟯⟮S.y⟯) (P : C[X][X]) (hP : P.Monic)
    (hev : (P.map (aeval S.x).toRingHom).eval (v : L) = 0) (hv : 0 < β.ord v) :
    (β.N : ℤ) ≤ P.natDegree * β.ord v := by
  have hroot := S.embG_eval_poly (branchSub β.N β.a)
    (branchSub_injective β.N (Nat.pos_of_ne_zero β.hN) β.a) β.r β.hr v P hev
  have h := ram_series (P.map (branchSub β.N β.a)) (hP.map _) β.N (fun i hi ↦ ?_) _ hv hroot
  · rwa [hP.natDegree_map] at h
  rw [coeff_map]
  rcases eq_or_ne (P.coeff i) 0 with h0 | h0
  · left; rw [h0, map_zero]
  right
  rw [order_branchSub β.N (Nat.pos_of_ne_zero β.hN) β.a _ h0]
  rcases Nat.eq_zero_or_pos (((P.coeff i).map (algebraMap C K')).rootMultiplicity β.a) with hm | hm
  · left; rw [hm, mul_zero, Nat.cast_zero]
  · right; push_cast; nlinarith

end Curves
