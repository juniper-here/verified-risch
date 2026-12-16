import VerifiedRisch.R2InfRde
import VerifiedRisch.ConstNull
import VerifiedRisch.LdrBasic

/-!
# The specification of `primK`

`primK_eq`: at a primitive level `t′ = η` (`η` not a derivative in `K`), if `a = q η − v′` with
`q ∈ ℚ` and `v ∈ K`, then `primK` returns `q`. The constant solutions `(c₀, c₁)` of
`y′ = c₀ a + c₁ η` all have `c₁ = −q c₀`, since `(c₀ q + c₁) η = (y + c₀ v)′`; one of them has
`c₀ ≠ 0` (`c₀ = 1`, `y = −v`), so `constNull` returns a basis vector with `c₀ ≠ 0`, and `q` is the
root of `c₀ X + c₁`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {P : RischOps α}
  (R : RischField K P)

local notation "sem" => R.M.sem

lemma combo_two (c0 c1 a b : K) : combo [c0, c1] [a, b] = c0 * a + c1 * b := by
  simp [combo]

/-- **`primK` finds `q`** when `a = q η − v′`. -/
theorem primK_eq (η a : α) (hη : ∀ y : K, y′ ≠ sem η) (q : ℚ) (v : K)
    (h : sem a = (q : K) * sem η - v′) : primK P η a = some q := by
  set pr := P.prde P.O.zero [a, η] with hpr
  set N := 2 + pr.1.length with hN
  have hspec := R.prde_spec P.O.zero [a, η]
  rw [← hpr] at hspec
  obtain ⟨hconst, hsol, hall⟩ := constNull_spec R.M N pr.2
  -- the rows as `rapp`
  have hrow : ∀ (ρ : List α) (ds : List K), ds.length ≤ N →
      combo (ρ.map sem) ds = rapp R.M N ρ (fun j ↦ ds.getD j 0) := by
    intro ρ ds hds
    rw [combo_eq_dotN _ _ N hds, dotN, rapp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [getD_map_sem R.M]
  -- every constant solution has `c₁ = −q c₀`
  have hrel : ∀ x : ℕ → K, (∀ j < N, (x j)′ = 0) → (∀ ρ ∈ pr.2, rapp R.M N ρ x = 0) →
      x 1 = -(q : K) * x 0 := by
    intro x hx hρs
    have hc : ∀ c ∈ [x 0, x 1], c′ = 0 := by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hx 0 (by omega)
      · exact hx 1 (by omega)
    set ds := (List.range pr.1.length).map fun l ↦ x (l + 2)
    have hds : ds.length = (pr.1.map sem).length := by simp [ds]
    have hcs : ∀ j < N, ([x 0, x 1] ++ ds).getD j 0 = x j := by
      intro j hj
      rcases j with _ | _ | j
      · rfl
      · rfl
      · rw [List.getD_append_right _ _ _ _ (by simp)]
        simp only [List.length_cons, List.length_nil, ds]
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp
    have key := (hspec (combo ds (pr.1.map sem)) [x 0, x 1] (by simp) hc).2
      ⟨ds, hds, fun d hd ↦ ?_, rfl, fun ρ hρ ↦ ?_⟩
    · simp only [List.map_cons, List.map_nil, R.M.sem_zero, zero_mul, add_zero, combo_two,
        h] at key
      by_contra hne
      have hne' : x 0 * q + x 1 ≠ 0 := fun h0 ↦ hne (by linear_combination h0)
      apply hη ((combo ds (pr.1.map sem) + x 0 * v) / (x 0 * q + x 1))
      have hc0 : (x 0)′ = 0 := hx 0 (by omega)
      have hc1 : (x 1)′ = 0 := hx 1 (by omega)
      have hq' : ((q : K))′ = 0 := deriv_ratCast q
      have hd' : (x 0 * q + x 1)′ = 0 := by
        rw [map_add, Derivation.leibniz, hq', hc0, hc1]; simp
      rw [Derivation.leibniz_div, hd', smul_zero, sub_zero, map_add, Derivation.leibniz, hc0,
        smul_zero, add_zero, key, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hd
      exact hx _ (by simp at hl; omega)
    · obtain ⟨ρ', hρ', rfl⟩ := List.mem_map.1 hρ
      rw [hrow ρ' _ (by simp [ds]; omega), rapp_congr R.M N ρ' _ x hcs]
      exact hρs ρ' hρ'
  -- a constant solution with `c₀ = 1`
  have hc : ∀ c ∈ [(1 : K), -(q : K)], c′ = 0 := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Derivation.map_one_eq_zero _
    · rw [map_neg, deriv_ratCast, neg_zero]
  obtain ⟨ds, hds, hdc, -, hdr⟩ := (hspec (-v) [1, -(q : K)] (by simp) hc).1 (by
    simp only [List.map_cons, List.map_nil, R.M.sem_zero, zero_mul, add_zero, combo_two, h,
      map_neg]
    ring)
  set x : ℕ → K := fun j ↦ ([(1 : K), -(q : K)] ++ ds).getD j 0 with hx
  have hxl : ([(1 : K), -(q : K)] ++ ds).length ≤ N := by simp [hN, hds]; omega
  have hxc : ∀ j < N, (x j)′ = 0 := by
    intro j hj
    show (([(1 : K), -(q : K)] ++ ds).getD j 0)′ = 0
    by_cases hj2 : j < 2
    · rw [List.getD_append _ _ _ _ (by simpa using hj2)]
      rcases j with _ | _ | j
      · exact hc _ (by simp)
      · exact hc _ (by simp)
      · omega
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      by_cases hjd : j - 2 < ds.length
      · rw [List.getD_eq_getElem _ _ (by simpa using hjd)]
        exact hdc _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (by simp at hjd ⊢; omega)]; exact Derivation.map_zero _
  have hxr : ∀ ρ ∈ pr.2, rapp R.M N ρ x = 0 := by
    intro ρ hρ
    rw [← hrow ρ _ hxl]
    exact hdr _ (List.mem_map_of_mem hρ)
  obtain ⟨z, -, hz⟩ := hall x hxc hxr
  have hx0 : x 0 = 1 := rfl
  -- `constNull` has a basis vector with `c₀ ≠ 0`
  obtain ⟨w, hfind⟩ : ∃ w, (constNull P.O N pr.2).find?
      (fun v ↦ !P.O.isZero (v.getD 0 P.O.zero)) = some w := by
    rcases hf : (constNull P.O N pr.2).find? (fun v ↦ !P.O.isZero (v.getD 0 P.O.zero)) with
      _ | w
    · exfalso
      have h0 := hz 0 (by omega)
      rw [hx0, bval] at h0
      refine one_ne_zero (h0.trans (Finset.sum_eq_zero fun l hl ↦ ?_))
      have hmem : (constNull P.O N pr.2).getD l [] ∈ constNull P.O N pr.2 := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hl)]; exact List.getElem_mem _
      have := List.find?_eq_none.1 hf _ hmem
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false] at this
      rw [vec, (R.M.isZero_iff _).1 this, mul_zero]
    · exact ⟨w, hf⟩
  have hw := List.mem_of_find?_eq_some hfind
  have hw0 : vec R.M w 0 ≠ 0 := by
    have := List.find?_some hfind
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
    rw [vec]; intro h0; rw [(R.M.isZero_iff _).2 h0] at this; exact Bool.noConfusion this
  have hw1 := hrel (vec R.M w) (fun j _ ↦ hconst w hw j) (hsol w hw)
  -- `q` is the root of `c₀ X + c₁`
  show (match (constNull P.O N pr.2).find? (fun v ↦ !P.O.isZero (v.getD 0 P.O.zero)) with
    | some v => (P.ratRoots [v.getD 1 P.O.zero, v.getD 0 P.O.zero]).head?
    | none => none) = some q
  rw [hfind]
  dsimp only
  have hev : ∀ r : ℚ, (toPoly R.M [w.getD 1 P.O.zero, w.getD 0 P.O.zero]).eval (r : K) =
      ((r : K) - q) * vec R.M w 0 := by
    intro r
    simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, eval_add, eval_C, eval_mul, eval_X]
    rw [show sem (w.getD 1 P.O.zero) = vec R.M w 1 from rfl,
      show sem (w.getD 0 P.O.zero) = vec R.M w 0 from rfl, hw1]
    ring
  have hp0 : toPoly R.M [w.getD 1 P.O.zero, w.getD 0 P.O.zero] ≠ 0 := by
    intro h0
    have := hev ((q : ℚ) + 1)
    rw [h0, eval_zero] at this
    push_cast at this
    exact hw0 (by simpa using this.symm)
  have hmem := R.ratRoots_spec _ hp0
  rcases hl : P.ratRoots [w.getD 1 P.O.zero, w.getD 0 P.O.zero] with _ | ⟨r, l⟩
  · have := (hmem q).2 (by rw [hev]; ring)
    rw [hl] at this; simp at this
  · have := (hmem r).1 (by rw [hl]; simp)
    rw [hev] at this
    have hr : (r : K) = q := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hw0)
    simp only [List.head?_cons, Option.some.injEq]
    exact_mod_cast hr

end VerifiedRisch.R2
