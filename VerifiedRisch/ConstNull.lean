import VerifiedRisch.Forms

/-!
# Constant solutions of a linear system over `K`

A parametric Risch equation describes its constants by linear conditions whose coefficients lie
in `K`, not only among the constants. `constNull N rows` finds all **constant** solutions
`x₀, …, x_{N-1}` of `Σⱼ ρⱼ xⱼ = 0` (`ρ ∈ rows`), as the constant combinations of a list of
constant vectors.

It eliminates `x₀` with a row whose first entry is not zero, `x₀ = −Σ aⱼ xⱼ₊₁`. As `x₀` is
constant, `Σ aⱼ′ xⱼ₊₁ = 0` is one more condition on the rest, and with it `Σ aⱼ xⱼ₊₁` is a
constant. So the recursion on `N` alone ends, with no fuel and no rank argument, and the answer is
exact (`constNull_spec`): it never gives up.
-/

open Differential

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- `ρ` with `x₀ = −Σ aⱼ xⱼ₊₁` put in, on the remaining variables. -/
def rowSub (a ρ : List α) : List α := fAdd O ρ.tail (fSmul O (O.neg (ρ.getD 0 O.zero)) a)

/-- A basis of the constant solutions of `rows` in `N` unknowns, each vector with the index of its
free unknown: its entry there is `1`, and that of every other vector is `0`. -/
def constNullIdx : ℕ → List (List α) → List (ℕ × List α)
  | 0, _ => []
  | N + 1, rows =>
    match rows.find? (fun ρ ↦ !O.isZero (ρ.getD 0 O.zero)) with
    | none => (0, O.one :: List.replicate N O.zero) ::
        (constNullIdx N (rows.map List.tail)).map fun v ↦ (v.1 + 1, O.zero :: v.2)
    | some r =>
      let a := fSmul O (O.inv (r.getD 0 O.zero)) r.tail
      (constNullIdx N (rows.map (rowSub O a) ++ [fDeriv O a])).map
        fun v ↦ (v.1 + 1, O.neg (dotC O N a v.2) :: v.2)

/-- A basis of the constant solutions of `rows` in `N` unknowns. -/
def constNull (N : ℕ) (rows : List (List α)) : List (List α) :=
  (constNullIdx O N rows).map Prod.snd

lemma constNull_zero (rows : List (List α)) : constNull O 0 rows = [] := rfl

lemma constNull_succ (N : ℕ) (rows : List (List α)) :
    constNull O (N + 1) rows =
      match rows.find? (fun ρ ↦ !O.isZero (ρ.getD 0 O.zero)) with
      | none => (O.one :: List.replicate N O.zero) ::
          (constNull O N (rows.map List.tail)).map (O.zero :: ·)
      | some r =>
        let a := fSmul O (O.inv (r.getD 0 O.zero)) r.tail
        (constNull O N (rows.map (rowSub O a) ++ [fDeriv O a])).map
          fun v ↦ O.neg (dotC O N a v) :: v := by
  simp only [constNull, constNullIdx]
  split <;> simp only [List.map_cons, List.map_map] <;> rfl

section Semantics

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)

/-- `Σ_{j<N} ρⱼ xⱼ`. -/
noncomputable def rapp (N : ℕ) (ρ : List α) (x : ℕ → K) : K :=
  ∑ j ∈ Finset.range N, M.sem (ρ.getD j O.zero) * x j

/-- A vector of codes, as a function. -/
noncomputable def vec (v : List α) (j : ℕ) : K := M.sem (v.getD j O.zero)

/-- `Σₗ zₗ vₗ`, entry `j`. -/
noncomputable def bval (vs : List (List α)) (z : ℕ → K) (j : ℕ) : K :=
  ∑ l ∈ Finset.range vs.length, z l * vec M (vs.getD l []) j

lemma sem_getD_fSmul (c : α) (u : List α) (p : ℕ) :
    M.sem ((fSmul O c u).getD p O.zero) = M.sem c * M.sem (u.getD p O.zero) := by
  rcases lt_or_ge p u.length with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa [fSmul] using h), List.getD_eq_getElem _ _ h]
    simp [fSmul, M.sem_mul]
  · rw [List.getD_eq_default _ _ (by simpa [fSmul] using h), List.getD_eq_default _ _ h,
      M.sem_zero, mul_zero]

lemma sem_getD_fDeriv (u : List α) (p : ℕ) :
    M.sem ((fDeriv O u).getD p O.zero) = (M.sem (u.getD p O.zero))′ := by
  rcases lt_or_ge p u.length with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa [fDeriv] using h), List.getD_eq_getElem _ _ h]
    simp [fDeriv, M.sem_deriv]
  · rw [List.getD_eq_default _ _ (by simpa [fDeriv] using h), List.getD_eq_default _ _ h,
      M.sem_zero, map_zero]

lemma getD_tail (ρ : List α) (j : ℕ) : ρ.tail.getD j O.zero = ρ.getD (j + 1) O.zero := by
  cases ρ <;> simp

lemma rapp_succ (N : ℕ) (ρ : List α) (x : ℕ → K) :
    rapp M (N + 1) ρ x = M.sem (ρ.getD 0 O.zero) * x 0 + rapp M N ρ.tail (fun j ↦ x (j + 1)) := by
  rw [rapp, Finset.sum_range_succ', add_comm, rapp]
  simp only [getD_tail]

lemma rapp_fAdd (N : ℕ) (u v : List α) (x : ℕ → K) :
    rapp M N (fAdd O u v) x = rapp M N u x + rapp M N v x := by
  simp only [rapp, sem_getD_fAdd, add_mul, Finset.sum_add_distrib]

lemma rapp_fSmul (N : ℕ) (c : α) (u : List α) (x : ℕ → K) :
    rapp M N (fSmul O c u) x = M.sem c * rapp M N u x := by
  simp only [rapp, sem_getD_fSmul, Finset.mul_sum, mul_assoc]

lemma rapp_rowSub (N : ℕ) (a ρ : List α) (x : ℕ → K) :
    rapp M N (rowSub O a ρ) x = rapp M N ρ.tail x - M.sem (ρ.getD 0 O.zero) * rapp M N a x := by
  rw [rowSub, rapp_fAdd, rapp_fSmul, M.sem_neg]; ring

lemma rapp_fDeriv (N : ℕ) (u : List α) (x : ℕ → K) (hx : ∀ j < N, (x j)′ = 0) :
    rapp M N (fDeriv O u) x = (rapp M N u x)′ := by
  rw [rapp, rapp, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [sem_getD_fDeriv, Derivation.leibniz, hx j (by simpa using hj), smul_zero, zero_add,
    smul_eq_mul, mul_comm]

lemma rapp_congr (N : ℕ) (ρ : List α) (x y : ℕ → K) (h : ∀ j < N, x j = y j) :
    rapp M N ρ x = rapp M N ρ y :=
  Finset.sum_congr rfl fun j hj ↦ by rw [h j (by simpa using hj)]

lemma rapp_bval (N : ℕ) (ρ : List α) (vs : List (List α)) (z : ℕ → K) :
    rapp M N ρ (bval M vs z) = ∑ l ∈ Finset.range vs.length, z l * rapp M N ρ (vec M (vs.getD l [])) := by
  simp only [rapp, bval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma sem_dotC_rapp (N : ℕ) (a v : List α) : M.sem (dotC O N a v) = rapp M N a (vec M v) := by
  rw [sem_dotC, dotN, rapp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [getD_map_sem, getD_map_sem, vec]

lemma bval_length (vs : List (List α)) (z : ℕ → K) (j : ℕ) :
    bval M vs z j = ∑ l ∈ Finset.range vs.length, z l * vec M (vs.getD l []) j := rfl

lemma getD_map_nil {β : Type*} (vs : List (List β)) (f : List β → List β) (l : ℕ)
    (h : l < vs.length) : (vs.map f).getD l [] = f (vs.getD l []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

/-- A basis vector's entries are constants, every basis vector solves the system, and every
constant solution is a constant combination of the basis. -/
def NullSpec (N : ℕ) (rows vs : List (List α)) : Prop :=
  (∀ v ∈ vs, ∀ j, (vec M v j)′ = 0) ∧ (∀ v ∈ vs, ∀ ρ ∈ rows, rapp M N ρ (vec M v) = 0) ∧
    ∀ x : ℕ → K, (∀ j < N, (x j)′ = 0) → (∀ ρ ∈ rows, rapp M N ρ x = 0) →
      ∃ z : ℕ → K, (∀ l, (z l)′ = 0) ∧ ∀ j < N, x j = bval M vs z j

/-- **`constNull` is exact.** -/
theorem constNull_spec (N : ℕ) (rows : List (List α)) :
    NullSpec M N rows (constNull O N rows) := by
  induction N generalizing rows with
  | zero =>
    refine ⟨by simp [constNull_zero], by simp [constNull_zero], fun x _ _ ↦ ⟨0, by simp, by simp⟩⟩
  | succ N ih =>
    simp only [constNull_succ]
    split
    · rename_i hfind
      have h0 : ∀ ρ ∈ rows, M.sem (ρ.getD 0 O.zero) = 0 := fun ρ hρ ↦ by
        have := List.find?_eq_none.mp hfind ρ hρ
        simpa [M.isZero_iff] using this
      obtain ⟨ih1, ih2, ih3⟩ := ih (rows.map List.tail)
      have hvec0 : ∀ j, vec M (O.one :: List.replicate N O.zero) j = if j = 0 then 1 else 0 := by
        intro j; cases j with
        | zero => simp [vec, M.sem_one]
        | succ j =>
          simp only [vec, List.getD_cons_succ, Nat.succ_ne_zero, ite_false]
          rw [List.getD_eq_getElem?_getD, List.getElem?_getD_replicate_default_eq, M.sem_zero]
      have hvecs : ∀ v j, vec M (O.zero :: v) j = if j = 0 then 0 else vec M v (j - 1) := by
        intro v j; cases j <;> simp [vec, M.sem_zero]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.mem_map]
        rintro v (rfl | ⟨w, hw, rfl⟩) j
        · rw [hvec0]; split_ifs <;> simp
        · rw [hvecs]; split_ifs
          · simp
          · exact ih1 w hw _
      · simp only [List.mem_cons, List.mem_map]
        rintro v (rfl | ⟨w, hw, rfl⟩) ρ hρ
        · rw [rapp_succ, h0 ρ hρ, zero_mul, zero_add, rapp]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [hvec0, ite_eq_right (by omega), mul_zero]
        · rw [rapp_succ, h0 ρ hρ, zero_mul, zero_add]
          simp only [hvecs, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
          exact ih2 w hw _ (List.mem_map_of_mem hρ)
      · intro x hx hrows
        obtain ⟨z, hz, hzx⟩ := ih3 (fun j ↦ x (j + 1)) (fun j hj ↦ hx _ (by omega)) (by
          simp only [List.mem_map]
          rintro _ ⟨ρ, hρ, rfl⟩
          have := hrows ρ hρ
          rwa [rapp_succ, h0 ρ hρ, zero_mul, zero_add] at this)
        refine ⟨fun l ↦ Nat.casesOn l (x 0) z, fun l ↦ ?_, fun j hj ↦ ?_⟩
        · cases l with
          | zero => exact hx 0 (by omega)
          | succ l => exact hz l
        · rw [bval, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, hvec0]
          cases j with
          | zero =>
            simp only [ite_true, mul_one]
            rw [Finset.sum_eq_zero fun l hl ↦ ?_, zero_add]
            · rfl
            · rw [List.getD_cons_succ, getD_map_nil _ _ _ (by simpa using hl), hvecs, ite_eq_left rfl,
                mul_zero]
          | succ j =>
            simp only [ite_eq_right (Nat.succ_ne_zero _), mul_zero, add_zero]
            rw [hzx j (by omega), bval, List.length_map]
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            rw [List.getD_cons_succ, getD_map_nil _ _ _ (by simpa using hl), hvecs,
              ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    · rename_i r hfind
      have hr := List.mem_of_find?_eq_some hfind
      have hr0 : M.sem (r.getD 0 O.zero) ≠ 0 := by
        have := List.find?_some hfind
        intro h; rw [← M.isZero_iff, List.getD_eq_getElem?_getD] at h; simp [h] at this
      set a := fSmul O (O.inv (r.getD 0 O.zero)) r.tail
      set rows' := rows.map (rowSub O a) ++ [fDeriv O a]
      obtain ⟨ih1, ih2, ih3⟩ := ih rows'
      have hA : ∀ x : ℕ → K, rapp M (N + 1) r x = 0 →
          x 0 = -rapp M N a (fun j ↦ x (j + 1)) := fun x h ↦ by
        rw [rapp_succ] at h
        rw [rapp_fSmul, M.sem_inv]
        field_simp
        linear_combination h
      have hrow : ∀ ρ (x : ℕ → K), x 0 = -rapp M N a (fun j ↦ x (j + 1)) →
          rapp M (N + 1) ρ x = rapp M N (rowSub O a ρ) (fun j ↦ x (j + 1)) := fun ρ x h ↦ by
        rw [rapp_succ, rapp_rowSub, h]; ring
      have hw : ∀ v j, vec M (O.neg (dotC O N a v) :: v) j =
          if j = 0 then -rapp M N a (vec M v) else vec M v (j - 1) := by
        intro v j; cases j <;> simp [vec, M.sem_neg, sem_dotC_rapp]
      have hw0 : ∀ v, (fun j ↦ vec M (O.neg (dotC O N a v) :: v) (j + 1)) = vec M v := by
        intro v; funext j; rw [hw, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
      have hderiv : fDeriv O a ∈ rows' := List.mem_append_right _ (List.mem_singleton_self _)
      have hsub : ∀ ρ ∈ rows, rowSub O a ρ ∈ rows' := fun ρ hρ ↦
        List.mem_append_left _ (List.mem_map_of_mem hρ)
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.mem_map]
        rintro _ ⟨v, hv, rfl⟩ j
        rw [hw]; split_ifs
        · rw [map_neg, ← rapp_fDeriv M N a _ (fun j _ ↦ ih1 v hv j), ih2 v hv _ hderiv, neg_zero]
        · exact ih1 v hv _
      · simp only [List.mem_map]
        rintro _ ⟨v, hv, rfl⟩ ρ hρ
        rw [hrow ρ _ (by rw [hw, ite_eq_left rfl, hw0]), hw0]
        exact ih2 v hv _ (hsub ρ hρ)
      · intro x hx hrows
        have hx0 := hA x (hrows r hr)
        have hxc : ∀ j < N, (x (j + 1))′ = 0 := fun j hj ↦ hx _ (by omega)
        obtain ⟨z, hz, hzx⟩ := ih3 (fun j ↦ x (j + 1)) hxc (by
          intro ρ' hρ'
          rcases List.mem_append.mp hρ' with h | h
          · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp h
            rw [← hrow ρ x hx0]; exact hrows ρ hρ
          · rw [List.mem_singleton.mp h, rapp_fDeriv M N a _ hxc, ← neg_neg (rapp M N a _),
              ← hx0, map_neg, hx 0 (by omega), neg_zero])
        refine ⟨z, hz, fun j hj ↦ ?_⟩
        rw [bval, List.length_map]
        cases j with
        | zero =>
          rw [hx0, rapp_congr M N a _ (bval M _ z) hzx, rapp_bval, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [getD_map_nil _ _ _ (by simpa using hl), hw, ite_eq_left rfl]; ring
        | succ j =>
          rw [hzx j (by omega), bval]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [getD_map_nil _ _ _ (by simpa using hl), hw, ite_eq_right (Nat.succ_ne_zero _),
            Nat.add_sub_cancel]

/-- The free unknowns are in increasing order and below `N`. -/
theorem constNullIdx_lt : ∀ (N : ℕ) (rows : List (List α)),
    ((constNullIdx O N rows).map Prod.fst).Pairwise (· < ·) ∧
      ∀ v ∈ constNullIdx O N rows, v.1 < N
  | 0, _ => by simp [constNullIdx]
  | N + 1, rows => by
    simp only [constNullIdx]
    split
    · obtain ⟨h1, h2⟩ := constNullIdx_lt N (rows.map List.tail)
      simp only [List.map_cons, List.map_map, List.pairwise_cons, List.pairwise_map,
        List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, Function.comp_apply] at h1 ⊢
      exact ⟨⟨fun _ _ ↦ Nat.succ_pos _, h1.imp Nat.succ_lt_succ⟩, Nat.succ_pos _,
        fun v hv ↦ Nat.succ_lt_succ (h2 v hv)⟩
    · rename_i r _
      obtain ⟨h1, h2⟩ := constNullIdx_lt N (rows.map (rowSub O (fSmul O (O.inv (r.getD 0 O.zero))
        r.tail)) ++ [fDeriv O (fSmul O (O.inv (r.getD 0 O.zero)) r.tail)])
      simp only [List.map_map, List.pairwise_map, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, Function.comp_apply] at h1 ⊢
      exact ⟨h1.imp Nat.succ_lt_succ, fun v hv ↦ Nat.succ_lt_succ (h2 v hv)⟩

/-- A basis vector is `1` at its free unknown and `0` at the others. -/
theorem constNullIdx_vec : ∀ (N : ℕ) (rows : List (List α)),
    ∀ v ∈ constNullIdx O N rows, ∀ v' ∈ constNullIdx O N rows,
      vec M v.2 v'.1 = if v.1 = v'.1 then 1 else 0
  | 0, _ => by simp [constNullIdx]
  | N + 1, rows => by
    simp only [constNullIdx]
    split
    · have ih := constNullIdx_vec N (rows.map List.tail)
      simp only [List.mem_cons, List.mem_map]
      rintro v (rfl | ⟨v, hv, rfl⟩) v' (rfl | ⟨v', hv', rfl⟩)
      · simp [vec, M.sem_one]
      · simp [vec, List.getD_eq_getElem?_getD, List.getElem?_getD_replicate_default_eq, M.sem_zero]
      · simp [vec, M.sem_zero]
      · simpa [vec] using ih v hv v' hv'
    · rename_i r _
      have ih := constNullIdx_vec N (rows.map (rowSub O (fSmul O (O.inv (r.getD 0 O.zero))
        r.tail)) ++ [fDeriv O (fSmul O (O.inv (r.getD 0 O.zero)) r.tail)])
      simp only [List.mem_map]
      rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩
      simpa [vec] using ih v hv v' hv'

end Semantics

end VerifiedRisch
