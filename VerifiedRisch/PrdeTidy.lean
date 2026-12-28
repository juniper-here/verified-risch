import VerifiedRisch.ConstNull

/-!
# Few parameters in a parametric Risch equation

The answer `(hs, rows)` of `prde f bs` has one parameter `dⱼ` for every `hⱼ`, tied to the `cᵢ` by
the conditions `rows`. Most are determined by the `cᵢ`. `prdeTidy` solves the conditions for the
`dⱼ` first and then for the `cᵢ`: every solution is a combination of the free `cᵢ` and the free
`dⱼ`, and the free `dⱼ` belong to solutions of `y′ + f y = 0`, so there is at most one. The result
is a form in the old parameters `c₀, …, c_{np-1}` and the free `dⱼ` as new ones, with linear
conditions on the `cᵢ`.

`prdeTidy_complete`: no solution is lost. This is all `polyPrde` needs, since it checks the
equation itself at the end.
-/

universe u

open Differential

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- The conditions with the `m` unknowns `d` first, then the `np` unknowns `c`. -/
def swapRow (np m : ℕ) (ρ : List α) : List α :=
  (List.range (m + np)).map fun q ↦ if q < m then ρ.getD (np + q) O.zero else ρ.getD (q - m) O.zero

/-- The parameter of the `l`-th basis vector: a new one for a free `d` (there are `κ`), and
otherwise the free `c`. -/
def tidyIdx (np m κ : ℕ) (vs : List (ℕ × List α)) (l : ℕ) : ℕ :=
  if l < κ then np + l else (vs.getD l (0, [])).1 - m

/-- The form of the solution, the conditions, and the number of new parameters. -/
def prdeTidy (np : ℕ) (hs : List α) (rows : List (List α)) : List α × List (List α) × ℕ :=
  let m := hs.length
  let vs := constNullIdx O (m + np) (rows.map (swapRow O np m))
  let κ := vs.findIdx fun v ↦ decide (m ≤ v.1)
  let comb := fun g : List α → α ↦ fSum O ((List.range vs.length).map fun l ↦
    fSmul O (g (vs.getD l (0, [])).2) (fUnit O (tidyIdx np m κ vs l)))
  (comb fun v ↦ dotC O m v hs,
    ((List.range np).map fun i ↦
      fAdd O (fUnit O i) (fSmul O (O.neg O.one) (comb fun v ↦ v.getD (m + i) O.zero))).filter
        fun ρ ↦ ρ.any fun a ↦ !O.isZero a,
    κ)

section Semantics

variable {O} {K : Type u} [Field K] [Differential K] (M : CField α K O)

omit [Differential K] in
lemma combo_eq_sum (xs ys : List K) :
    combo xs ys = ∑ k ∈ Finset.range ys.length, xs.getD k 0 * ys.getD k 0 :=
  combo_eq_dotN xs ys _ le_rfl

lemma rapp_swapRow (np m : ℕ) (ρ : List α) (cs ds : List K) (hcs : cs.length = np)
    (hds : ds.length = m) :
    rapp M (m + np) (swapRow O np m ρ)
        (fun q ↦ if q < m then ds.getD q 0 else cs.getD (q - m) 0) =
      combo (ρ.map M.sem) (cs ++ ds) := by
  have hget : ∀ q < m + np, (swapRow O np m ρ).getD q O.zero =
      if q < m then ρ.getD (np + q) O.zero else ρ.getD (q - m) O.zero := fun q hq ↦ by
    rw [swapRow, List.getD_eq_getElem _ _ (by simpa using hq)]; simp
  rw [combo_eq_sum, List.length_append, hcs, hds, Finset.sum_range_add, rapp, Finset.sum_range_add,
    add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi := Finset.mem_range.1 hi
    rw [hget _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      Nat.add_sub_cancel_left, getD_map_sem, List.getD_append _ _ _ _ (by omega)]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq := Finset.mem_range.1 hq
    rw [hget _ (by omega), ite_eq_left hq, ite_eq_left hq, getD_map_sem,
      List.getD_append_right _ _ _ _ (by omega), hcs, Nat.add_sub_cancel_left]


lemma findIdx_le_of_ge {vs : List (ℕ × List α)} (m : ℕ)
    (hs : (vs.map Prod.fst).Pairwise (· < ·)) {l : ℕ} (hl : l < vs.length)
    (h : (vs.findIdx fun v ↦ decide (m ≤ v.1)) ≤ l) : m ≤ (vs[l]).1 := by
  set κ := vs.findIdx fun v ↦ decide (m ≤ v.1) with hκ
  have hκl : κ < vs.length := h.trans_lt hl
  have h1 : m ≤ (vs[κ]).1 := by simpa using List.findIdx_getElem (w := hκl)
  rcases h.eq_or_lt with h2 | h2
  · simpa only [← h2] using h1
  · have := List.pairwise_iff_getElem.1 hs κ l (by simpa using hκl) (by simpa using hl) h2
    simp only [List.getElem_map] at this
    omega

/-- The indices used lie below `np + κ`. -/
lemma tidyIdx_lt (np m : ℕ) (rows : List (List α)) {l : ℕ}
    (hl : l < (constNullIdx O (m + np) rows).length) :
    tidyIdx np m ((constNullIdx O (m + np) rows).findIdx fun v ↦ decide (m ≤ v.1))
      (constNullIdx O (m + np) rows) l <
      np + (constNullIdx O (m + np) rows).findIdx fun v ↦ decide (m ≤ v.1) := by
  obtain ⟨hs, hlt⟩ := constNullIdx_lt (O := O) (m + np) rows
  rw [tidyIdx]
  split_ifs with h
  · omega
  · have h1 := findIdx_le_of_ge m hs hl (not_lt.1 h)
    have h2 := hlt _ (List.getElem_mem hl)
    rw [List.getD_eq_getElem _ _ hl]
    omega

/-- **No solution is lost**, and the forms use only the old and the `κ` new parameters. -/
theorem prdeTidy_complete (np : ℕ) (hs : List α) (rows : List (List α)) :
    (prdeTidy O np hs rows).1.length ≤ np + (prdeTidy O np hs rows).2.2 ∧
    (∀ ρ ∈ (prdeTidy O np hs rows).2.1, ρ.length ≤ np + (prdeTidy O np hs rows).2.2) ∧
    ∀ cs ds : List K, cs.length = np → ds.length = hs.length → (∀ c ∈ cs, c′ = 0) →
      (∀ d ∈ ds, d′ = 0) → (∀ ρ ∈ rows, combo (ρ.map M.sem) (cs ++ ds) = 0) →
      ∃ π : ℕ → K, (∀ p, (π p)′ = 0) ∧ (∀ p < np, π p = cs.getD p 0) ∧
        ev M (prdeTidy O np hs rows).1 π = combo ds (hs.map M.sem) ∧
        ∀ ρ ∈ (prdeTidy O np hs rows).2.1, ev M ρ π = 0 := by
  simp only [prdeTidy]
  set m := hs.length with hm
  set rows' := rows.map (swapRow O np m) with hrows'
  have hidx := fun l hl ↦ tidyIdx_lt (O := O) np m rows' (l := l) hl
  obtain ⟨hsort, hlt⟩ := constNullIdx_lt (O := O) (m + np) rows'
  have hvec := constNullIdx_vec M (m + np) rows'
  obtain ⟨-, -, hspan⟩ := constNull_spec M (m + np) rows'
  rw [constNull] at hspan
  set vs := constNullIdx O (m + np) rows'
  set κ := vs.findIdx fun v ↦ decide (m ≤ v.1)
  have hcomb : ∀ g : List α → α, (fSum O ((List.range vs.length).map fun l ↦
      fSmul O (g (vs.getD l (0, [])).2) (fUnit O (tidyIdx np m κ vs l)))).length ≤ np + κ :=
    fun g ↦ length_fSum_le _ _ fun u hu ↦ by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
      rw [length_fSmul, length_fUnit]
      exact hidx l (List.mem_range.1 hl)
  refine ⟨hcomb fun v ↦ dotC O m v hs, fun ρ hρ ↦ ?_, fun cs ds hcs hds hc hd hr ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hρ).1
    rw [length_fAdd, length_fUnit, length_fSmul]
    exact max_le (by have := List.mem_range.1 hi; omega) (hcomb fun v ↦ v.getD (m + i) O.zero)
  -- the solution as a vector, `d` first
  set x : ℕ → K := fun q ↦ if q < m then ds.getD q 0 else cs.getD (q - m) 0 with hx
  have hxc : ∀ q, (x q)′ = 0 := fun q ↦ by
    simp only [hx]; split_ifs
    · exact deriv_getD_eq_zero _ hd _
    · exact deriv_getD_eq_zero _ hc _
  obtain ⟨z, hz, hzx⟩ := hspan x (fun q _ ↦ hxc q) (by
    intro ρ' hρ'
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hρ'
    rw [rapp_swapRow M np m ρ cs ds hcs hds]
    exact hr ρ hρ)
  have hzx' : ∀ q < m + np, x q = ∑ l ∈ Finset.range vs.length,
      z l * M.sem ((vs.getD l (0, [])).2.getD q O.zero) := fun q hq ↦ by
    rw [hzx q hq, bval, List.length_map]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl := Finset.mem_range.1 hl
    rw [vec, List.getD_eq_getElem (vs.map Prod.snd) _ (by simpa using hl), List.getElem_map,
      List.getD_eq_getElem vs _ hl]
  -- the coefficient of a basis vector is the value of its free unknown
  have hzfree : ∀ l (hl : l < vs.length), z l = x (vs[l]).1 := fun l hl ↦ by
    rw [hzx' _ (hlt _ (List.getElem_mem hl)), Finset.sum_eq_single l]
    · have := hvec _ (List.getElem_mem hl) _ (List.getElem_mem hl)
      rw [ite_eq_left rfl, vec] at this
      rw [List.getD_eq_getElem _ _ hl, this, mul_one]
    · intro l' hl' hne
      have hl' := Finset.mem_range.1 hl'
      have := hvec _ (List.getElem_mem hl') _ (List.getElem_mem hl)
      rw [ite_eq_right, vec] at this
      · rw [List.getD_eq_getElem _ _ hl', this, mul_zero]
      · intro h
        have hp := List.pairwise_iff_getElem.1 hsort
        rcases lt_or_gt_of_ne hne with h1 | h1
        · have := hp l' l (by simpa using hl') (by simpa using hl) h1
          simp only [List.getElem_map] at this; omega
        · have := hp l l' (by simpa using hl) (by simpa using hl') h1
          simp only [List.getElem_map] at this; omega
    · exact fun h ↦ absurd (Finset.mem_range.2 hl) h
  set π : ℕ → K := fun p ↦ if p < np then cs.getD p 0 else if p - np < κ then z (p - np) else 0
  have hπidx : ∀ l < vs.length, π (tidyIdx np m κ vs l) = z l := fun l hl ↦ by
    simp only [tidyIdx, π]
    by_cases h : l < κ
    · simp [h]
    · have h1 := findIdx_le_of_ge m hsort hl (not_lt.1 h)
      have h2 := hlt _ (List.getElem_mem hl)
      rw [ite_eq_right h, List.getD_eq_getElem _ _ hl, ite_eq_left (by omega), hzfree l hl]
      simp only [hx]
      rw [ite_eq_right (by omega)]
  have hev : ∀ g : List α → α, ev M (fSum O ((List.range vs.length).map fun l ↦
      fSmul O (g (vs.getD l (0, [])).2) (fUnit O (tidyIdx np m κ vs l)))) π =
      ∑ l ∈ Finset.range vs.length, z l * M.sem (g (vs.getD l (0, [])).2) := fun g ↦ by
    rw [ev_fSum, List.map_map, sum_map_range]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Function.comp_apply, ev_fSmul, ev_fUnit, hπidx l (Finset.mem_range.1 hl), mul_comm]
  refine ⟨π, fun p ↦ ?_, fun p hp ↦ by simp [π, hp], ?_, fun ρ hρ ↦ ?_⟩
  · simp only [π]
    split_ifs
    · exact deriv_getD_eq_zero _ hc _
    · exact hz _
    · exact map_zero _
  · rw [hev fun v ↦ dotC O m v hs]
    simp only [sem_dotC, dotN, Finset.mul_sum]
    rw [Finset.sum_comm, combo_eq_sum, List.length_map]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq := Finset.mem_range.1 hq
    have h1 : ds.getD q 0 = x q := by simp only [hx]; rw [ite_eq_left hq]
    rw [h1, hzx' q (by omega), Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [getD_map_sem, getD_map_sem, mul_assoc]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hρ).1
    have hi := List.mem_range.1 hi
    have h1 : x (m + i) = π i := by
      simp only [hx, π]
      rw [ite_eq_right (by omega), ite_eq_left hi, Nat.add_sub_cancel_left]
    rw [ev_fAdd, ev_fUnit, ev_fSmul, hev fun v ↦ v.getD (m + i) O.zero, ← hzx' (m + i) (by omega),
      h1, M.sem_neg, M.sem_one, neg_one_mul, add_neg_cancel]

end Semantics

end VerifiedRisch
