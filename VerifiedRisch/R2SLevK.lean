import VerifiedRisch.R2SLevel0

/-!
# Level `k` of `expandInf` (milestone S5)

`sem_expandInf`: the entry `k < E` of `expandInf q c a E` is the coefficient of `Tᵏ = s⁻ᵏ` in the
expansion at infinity of `c sᵃ / q`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

theorem sem_expandInf (q c : GPoly α) (a : ℤ) (E k : ℕ) (hk : k < E) (hq : tp q ≠ 0) :
    M.sem ((expandInf O q c a E).getD k O.zero) =
      (polyInf (tp c) * HahnSeries.single (-a) (1 : K) * (polyInf (tp q))⁻¹).coeff (k : ℤ) := by
  have hne : GPoly.trim O q ≠ [] := fun h ↦ hq ((GPoly.trim_eq_nil_iff M q).1 h)
  have hdq : (GPoly.trim O q).length - 1 = (tp q).natDegree := by
    have := GPoly.length_trim M hne
    omega
  have hform : ∀ u : List α, u.length ≤ 1 →
      M.sem (u.getD 0 O.zero) = VerifiedRisch.ev M u (fun _ ↦ 1) := by
    intro u hu
    rw [ev_eq_sum M u _ 1 hu]; simp
  have hlen : (coefInf O (invSer O q (c.length + a.natAbs + E + q.length))
      (tp q).natDegree (c.map fun x ↦ [x]) a (-(k : ℤ))).length ≤ 1 :=
    length_coefInf_le _ _ _ _ _ fun l ↦ by
      rcases lt_or_ge l c.length with hl | hl
      · rw [List.getD_eq_getElem _ _ (by simpa using hl)]; simp
      · rw [List.getD_eq_default _ _ (by simpa using hl)]; simp
  have hS : ∀ m < (c.map fun x ↦ [x]).length, (m : ℤ) + a - (-(k : ℤ)) - (tp q).natDegree ≤
      ((c.length + a.natAbs + E + q.length : ℕ) : ℤ) := fun m hm ↦ by
    simp only [List.length_map] at hm
    omega
  unfold expandInf
  simp only [List.getD_eq_getElem?_getD]
  have hz : (List.flatMap (fun a : ℕ ↦ (pure (a : ℤ) : List ℤ)) (List.range E))[k]? =
      some (k : ℤ) := by
    have : List.flatMap (fun a : ℕ ↦ (pure (a : ℤ) : List ℤ)) (List.range E) =
        (List.range E).map (fun a : ℕ ↦ (a : ℤ)) := by
      exact Eq.symm List.map_eq_flatMap
    rw [this, List.getElem?_map, List.getElem?_range hk]; rfl
  simp only [List.bind_eq_flatMap, List.getElem?_map, hz, Option.map_some, Option.getD_some]
  rw [← List.getD_eq_getElem?_getD, hdq, hform _ hlen, ev_coefInf M q hq _ _ a _ (fun _ ↦ 1) hS,
    polyOf_map_single M c _ rfl, neg_neg]

end VerifiedRisch.R2
