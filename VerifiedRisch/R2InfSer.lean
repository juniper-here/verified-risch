import VerifiedRisch.R2InfLoop
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Series at infinity for the loop at infinity

`polyInf` expands a polynomial in `t` at infinity (`t ↦ T⁻¹`, Laurent series in `T`).
`sem_invSer` says `invSer E S` lists the first coefficients of `1 / E` there, and `ev_coefInf`
says `coefInf` reads off the coefficient of `tᴸ` in `R(t) tᵃ / E(t)`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

section Series

variable {K : Type*} [Field K]

/-- `1 / p` at infinity, from the reversed polynomial. -/
noncomputable def revInv (p : K[X]) : PowerSeries K := (p.reverse : PowerSeries K)⁻¹

/-- A polynomial in `t`, expanded at infinity: `t ↦ T⁻¹`. -/
noncomputable def polyInf : K[X] →+* LaurentSeries K :=
  eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : K))

lemma polyInf_X_pow (k : ℕ) : polyInf (X ^ k : K[X]) = HahnSeries.single (-(k : ℤ)) (1 : K) := by
  simp [polyInf, HahnSeries.single_pow]

lemma polyInf_monomial (k : ℕ) (c : K) :
    polyInf (monomial k c) = HahnSeries.single (-(k : ℤ)) c := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, polyInf_X_pow]
  ext m
  simp [polyInf, HahnSeries.coeff_single]

lemma coeff_polyInf (p : K[X]) (m : ℤ) :
    (polyInf p).coeff m = if m ≤ 0 then p.coeff (-m).toNat else 0 := by
  conv_lhs => rw [p.as_sum_support]
  rw [map_sum]
  simp only [polyInf_monomial, HahnSeries.coeff_sum, HahnSeries.coeff_single]
  split_ifs with hm
  · rw [Finset.sum_eq_single (-m).toNat]
    · rw [ite_eq_left (by omega)]
    · intro k _ hk; exact ite_eq_right (by omega)
    · intro hk; simp [Polynomial.notMem_support_iff.1 hk]
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)

/-- `ofPowerSeries` into Laurent series. -/
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

lemma coeff_ofPS (x : PowerSeries K) (m : ℤ) :
    (ofPS x).coeff m = if 0 ≤ m then PowerSeries.coeff m.toNat x else 0 := by
  split_ifs with hm
  · rw [← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) x m.toNat]; congr 1; omega
  · simp only [HahnSeries.ofPowerSeries_apply]
    rw [HahnSeries.embDomain_of_notMem_range]
    rintro ⟨k, hk⟩; simp at hk; omega

lemma polyInf_eq (p : K[X]) :
    polyInf p = HahnSeries.single (-(p.natDegree : ℤ)) 1 * ofPS (p.reverse : PowerSeries K) := by
  ext m
  rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, coeff_polyInf, coeff_ofPS]
  split_ifs with h1 h2 h2
  · rw [Polynomial.coeff_coe, coeff_reverse, revAt_le (by omega)]
    congr 1; omega
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [Polynomial.coeff_coe, coeff_reverse, revAt_eq_self_of_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]
  · rfl


lemma polyInf_inv (p : K[X]) (hp : p ≠ 0) :
    (polyInf p)⁻¹ = HahnSeries.single (p.natDegree : ℤ) 1 * ofPS (revInv p) := by
  refine (eq_inv_of_mul_eq_one_right ?_).symm
  have hc : PowerSeries.constantCoeff (p.reverse : PowerSeries K) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_reverse]; exact leadingCoeff_ne_zero.2 hp
  rw [polyInf_eq, mul_mul_mul_comm, HahnSeries.single_mul_single, ← map_mul, revInv,
    PowerSeries.mul_inv_cancel _ hc]
  simp

end Series

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

lemma sem_getD_rev (E : GPoly α) (i : ℕ) :
    M.sem ((GPoly.trim O E).reverse.getD i O.zero) = (tp E).reverse.coeff i := by
  by_cases h0 : tp E = 0
  · have : GPoly.trim O E = [] := (GPoly.trim_eq_nil_iff M E).2 h0
    simp [this, h0, M.sem_zero]
  have hne : GPoly.trim O E ≠ [] := fun h ↦ h0 ((GPoly.trim_eq_nil_iff M E).1 h)
  have hl := GPoly.length_trim M hne
  rw [coeff_reverse]
  by_cases hi : i < (GPoly.trim O E).length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_reverse,
      ← List.getD_eq_getElem _ O.zero, ← coeff_toPoly_sem M, GPoly.toPoly_trim,
      revAt_le (by omega)]
    congr 1; omega
  · rw [List.getD_eq_default _ _ (by simpa using hi), M.sem_zero, revAt_eq_self_of_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]

omit M in
lemma invSer_zero (E : GPoly α) :
    invSer O E 0 = [O.mul O.one (O.inv ((GPoly.trim O E).reverse.getD 0 O.zero))] := by
  simp [invSer]

omit M in
lemma invSer_succ (E : GPoly α) (S : ℕ) :
    invSer O E (S + 1) = invSer O E S ++ [O.mul (O.neg ((List.range (S + 1)).foldl (fun a i ↦
      O.add a (O.mul ((GPoly.trim O E).reverse.getD (i + 1) O.zero)
        ((invSer O E S).getD (S - i) O.zero))) O.zero))
      (O.inv ((GPoly.trim O E).reverse.getD 0 O.zero))] := by
  rw [invSer, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

omit M in
lemma length_invSer (E : GPoly α) (S : ℕ) : (invSer O E S).length = S + 1 := by
  induction S with
  | zero => simp [invSer_zero]
  | succ S ih => rw [invSer_succ, List.length_append, ih]; rfl

omit M in
lemma getD_invSer_le (E : GPoly α) {s S : ℕ} (h : s ≤ S) :
    (invSer O E S).getD s O.zero = (invSer O E s).getD s O.zero := by
  induction S with
  | zero => obtain rfl : s = 0 := by omega
            rfl
  | succ S ih =>
    rcases Nat.lt_or_ge s (S + 1) with hs | hs
    · rw [invSer_succ, List.getD_append _ _ _ _ (by rw [length_invSer]; omega), ih (by omega)]
    · obtain rfl : s = S + 1 := by omega
      rfl

lemma sem_foldl_add (f : ℕ → α) (n : ℕ) :
    M.sem ((List.range n).foldl (fun a i ↦ O.add a (f i)) O.zero) =
      ∑ i ∈ Finset.range n, M.sem (f i) := by
  induction n with
  | zero => simp [M.sem_zero]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, M.sem_add, ih,
      Finset.sum_range_succ]

/-- **`invSer` is the expansion of `1 / E` at infinity**: entry `s` is the coefficient of `Tˢ`
in `1 / Ẽ(T)`, `Ẽ(T) = T^(deg E) E(1/T)`. -/
theorem sem_invSer (E : GPoly α) (S s : ℕ) (hs : s ≤ S) :
    M.sem ((invSer O E S).getD s O.zero) = PowerSeries.coeff s (revInv (tp E)) := by
  rw [getD_invSer_le E hs]
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rw [revInv, PowerSeries.coeff_inv, Polynomial.constantCoeff_coe, ← sem_getD_rev M E 0]
    rcases s with _ | s
    · simp [invSer_zero, M.sem_mul, M.sem_one, M.sem_inv]
    · rw [invSer_succ, List.getD_append_right _ _ _ _ (by rw [length_invSer]),
        length_invSer, Nat.sub_self, List.getD_cons_zero, M.sem_mul, M.sem_neg, M.sem_inv,
        sem_foldl_add, ite_eq_right (by omega : ¬ s + 1 = 0), neg_mul, neg_mul, mul_comm]
      congr 2
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      conv_rhs => rw [Finset.sum_range_succ']
      rw [ite_eq_right (by simp : ¬ (0, s + 1 - 0).2 < s + 1), add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi : i < s + 1 := Finset.mem_range.1 hi
      rw [ite_eq_left (by simp : (i + 1, s + 1 - (i + 1)).2 < s + 1), M.sem_mul, sem_getD_rev M E,
        Polynomial.coeff_coe, getD_invSer_le E (by omega : s - i ≤ s),
        ih (s - i) (by omega) (by omega), revInv, show s + 1 - (i + 1) = s - i by omega]

lemma polyInf_polyOf (R : List (List α)) (π : ℕ → K) :
    polyInf (polyOf M R π) = ∑ m ∈ Finset.range R.length,
      HahnSeries.single (-(m : ℤ)) (VerifiedRisch.ev M (R.getD m []) π) := by
  rw [polyOf, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [C_mul_X_pow_eq_monomial, polyInf_monomial]

/-- **`coefInf` reads off a coefficient at infinity**: with `u = invSer E S` long enough, the form
`coefInf u (deg E) R a L` evaluates to the coefficient of `tᴸ` (that is, `T⁻ᴸ`) in
`R(t) tᵃ / E(t)`. -/
theorem ev_coefInf (E : GPoly α) (hE : tp E ≠ 0) (S : ℕ) (R : List (List α)) (a L : ℤ)
    (π : ℕ → K) (hS : ∀ m < R.length, (m : ℤ) + a - L - (tp E).natDegree ≤ S) :
    VerifiedRisch.ev M (coefInf O (invSer O E S) (tp E).natDegree R a L) π =
      (polyInf (polyOf M R π) * HahnSeries.single (-a) 1 * (polyInf (tp E))⁻¹).coeff (-L) := by
  rw [coefInf, ev_fSum, List.map_map, sum_map_range, polyInf_inv _ hE, polyInf_polyOf,
    Finset.sum_mul, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm : m < R.length := Finset.mem_range.1 hm
  rw [HahnSeries.single_mul_single, mul_one, ← mul_assoc, HahnSeries.single_mul_single, mul_one,
    HahnSeries.coeff_single_mul, coeff_ofPS]
  simp only [Function.comp_apply]
  split_ifs with h1 h2 h2
  · rw [ev_fSmul, sem_invSer M E S ((m : ℤ) + a - L - (tp E).natDegree).toNat
      (by have := hS m hm; omega), mul_comm,
      show -L - (-(m : ℤ) + -a + (tp E).natDegree) = m + a - L - (tp E).natDegree by ring]
  · omega
  · omega
  · simp

end VerifiedRisch.R2
