import VerifiedRisch.R2InfSer
import VerifiedRisch.R2InfLen
import VerifiedRisch.R2RbarVal
import VerifiedRisch.R2InfRam

/-!
# Level `0` of `expandInf` (milestone S4b)

`sem_expandInf_zero`: the coefficient of `s⁰` that `expandInf` computes is `valInf`, the value at
infinity of `c sᵃ / q`, when there is no pole.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

section Laurent

variable {K : Type*} [Field K]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

lemma laurent_prod (p q : K[X]) (hq : q ≠ 0) (a : ℤ) :
    polyInf p * HahnSeries.single (-a) (1 : K) * (polyInf q)⁻¹ =
      HahnSeries.single ((q.natDegree : ℤ) - p.natDegree - a) (1 : K) *
        ofPS ((p.reverse : PowerSeries K) * revInv q) := by
  rw [polyInf_eq p, polyInf_inv q hq, map_mul]
  calc _ = (HahnSeries.single (-(p.natDegree : ℤ)) (1 : K) * HahnSeries.single (-a) (1 : K) *
        HahnSeries.single (q.natDegree : ℤ) (1 : K)) * (ofPS (p.reverse : PowerSeries K) *
        ofPS (revInv q)) := by ring
    _ = _ := by
      rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single]
      simp only [mul_one]
      congr 3; ring

/-- The leading coefficient of the expansion, when the degrees match. -/
lemma coeff_zero_laurent_eq (p q : K[X]) (hq : q ≠ 0) (a : ℤ)
    (h : (p.natDegree : ℤ) + a = q.natDegree) :
    (polyInf p * HahnSeries.single (-a) (1 : K) * (polyInf q)⁻¹).coeff 0 =
      p.leadingCoeff / q.leadingCoeff := by
  rw [laurent_prod p q hq, show (q.natDegree : ℤ) - p.natDegree - a = 0 by omega,
    HahnSeries.coeff_single_mul, zero_sub, neg_zero, one_mul, coeff_ofPS]
  simp only [le_refl, ↓reduceIte, Int.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul]
  have hc : PowerSeries.constantCoeff (q.reverse : PowerSeries K) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_reverse]; exact leadingCoeff_ne_zero.2 hq
  rw [revInv, PowerSeries.constantCoeff_inv, Polynomial.constantCoeff_coe,
    Polynomial.constantCoeff_coe,
    coeff_zero_reverse, coeff_zero_reverse, div_eq_mul_inv]

/-- Below the leading degree the coefficient vanishes. -/
lemma coeff_zero_laurent_lt (p q : K[X]) (hq : q ≠ 0) (a : ℤ)
    (h : p = 0 ∨ (p.natDegree : ℤ) + a < q.natDegree) :
    (polyInf p * HahnSeries.single (-a) (1 : K) * (polyInf q)⁻¹).coeff 0 = 0 := by
  rcases h with rfl | h
  · simp
  rw [laurent_prod p q hq, HahnSeries.coeff_single_mul, coeff_ofPS]
  rw [ite_eq_right_iff.2 fun h0 ↦ by omega, mul_zero]

end Laurent

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

open GPoly Ech

lemma polyOf_map_single (c : GPoly α) (π : ℕ → K) (h1 : π 0 = 1) :
    polyOf M (c.map fun x ↦ [x]) π = tp c := by
  ext m
  rw [coeff_polyOf, coeff_toPoly_sem M]
  rcases lt_or_ge m c.length with hm | hm
  · rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map,
      List.getD_eq_getElem _ _ hm]
    simp [VerifiedRisch.ev, h1]
  · rw [List.getD_eq_default _ _ (by simpa using hm), List.getD_eq_default _ _ hm]
    simp [VerifiedRisch.ev, M.sem_zero]

/-- **Level `0` of `expandInf` is `valInf`.** -/
theorem sem_expandInf_zero (q c : GPoly α) (a : ℤ) (E : ℕ) (hE : 0 < E) (hq : tp q ≠ 0)
    (hpole : tp c = 0 ∨ ((tp c).natDegree : ℤ) + a ≤ (tp q).natDegree) :
    M.sem ((expandInf O q c a E).getD 0 O.zero) = M.sem (valInf O c q a) := by
  have hne : GPoly.trim O q ≠ [] := fun h ↦ hq ((GPoly.trim_eq_nil_iff M q).1 h)
  have hdq : (GPoly.trim O q).length - 1 = (tp q).natDegree := by
    have := GPoly.length_trim M hne
    omega
  have hform : ∀ u : List α, u.length ≤ 1 →
      M.sem (u.getD 0 O.zero) = VerifiedRisch.ev M u (fun _ ↦ 1) := by
    intro u hu
    rw [ev_eq_sum M u _ 1 hu]; simp
  have hlen : (coefInf O (invSer O q (c.length + a.natAbs + E + q.length))
      (tp q).natDegree (c.map fun x ↦ [x]) a (-(0 : ℤ))).length ≤ 1 :=
    length_coefInf_le _ _ _ _ _ fun l ↦ by
      rcases lt_or_ge l c.length with hl | hl
      · rw [List.getD_eq_getElem _ _ (by simpa using hl)]; simp
      · rw [List.getD_eq_default _ _ (by simpa using hl)]; simp
  have hS : ∀ m < (c.map fun x ↦ [x]).length, (m : ℤ) + a - (-(0 : ℤ)) - (tp q).natDegree ≤
      ((c.length + a.natAbs + E + q.length : ℕ) : ℤ) := fun m hm ↦ by
    simp only [List.length_map] at hm
    omega
  unfold expandInf
  simp only [List.getD_eq_getElem?_getD]
  have hz : (List.flatMap (fun a : ℕ ↦ (pure (a : ℤ) : List ℤ)) (List.range E))[0]? =
      some 0 := by
    obtain ⟨E', rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
    simp [List.range_succ_eq_map, List.flatMap_cons]
  simp only [List.bind_eq_flatMap, List.getElem?_map, hz, Option.map_some, Option.getD_some]
  rw [← List.getD_eq_getElem?_getD, hdq, hform _ hlen, ev_coefInf M q hq _ _ a _ (fun _ ↦ 1) hS,
    polyOf_map_single M c _ rfl, neg_zero, neg_zero]
  unfold valInf
  by_cases hc : tp c = 0
  · have : degZ O c < 0 := by rw [degZ_of_eq M c hc]; omega
    simp only [this, ↓reduceIte, M.sem_zero]
    exact coeff_zero_laurent_lt _ _ hq a (Or.inl hc)
  · have hd : degZ O c = (tp c).natDegree := degZ_of_ne M c hc
    have hdq' : degZ O q = (tp q).natDegree := degZ_of_ne M q hq
    have h0 : ¬ degZ O c < 0 := by rw [hd]; omega
    simp only [h0, ↓reduceIte]
    simp only [hd, hdq']
    by_cases he : ((tp c).natDegree : ℤ) + a = (tp q).natDegree
    · simp only [he, ↓reduceIte, M.sem_mul, M.sem_inv, sem_lcP]
      rw [coeff_zero_laurent_eq _ _ hq a he, div_eq_mul_inv]
    · simp only [he, ↓reduceIte, M.sem_zero]
      exact coeff_zero_laurent_lt _ _ hq a (Or.inr (lt_of_le_of_ne (hpole.resolve_left hc) he))

end VerifiedRisch.R2
