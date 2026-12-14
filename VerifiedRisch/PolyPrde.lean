import VerifiedRisch.PolyForm

/-!
# The polynomial parametric Risch equation, coefficient by coefficient

For `t′ = w₀ + w₁ t` over `K`, we look for all `q ∈ K[t]` of degree `≤ n` and constants `cᵢ` with
`A q′ + B q = Σ cᵢ Gᵢ`. The coefficients `qⱼ` are found from the top down, as linear forms in
constant parameters (`PolyForm`): the first `m` parameters are the `cᵢ`.

With `δ = max (deg A) (deg B)`, the coefficient of `t^(j+δ)` involves `qⱼ` only through
`A_δ (qⱼ′ + j w₁ qⱼ) + B_δ qⱼ` (`coeff_top`), the rest being known forms `R`. So
* if `deg A < deg B`, `qⱼ = −R / B_δ`;
* otherwise `qⱼ′ + (j w₁ + B_δ / A_δ) qⱼ = −R / A_δ` is a parametric Risch equation over `K`,
  solved by `K`'s own `prde`, which adds new parameters and linear conditions.

At the end every coefficient of `A q′ + B q − Σ cᵢ Gᵢ` becomes a linear condition, so that any
choice of the parameters meeting the conditions gives a solution: soundness is then immediate,
and completeness (`PolyPrdeSpec`) is the work.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

/-- The state of the loop: the coefficient forms, the linear conditions, the number of
parameters. -/
structure PSt (α : Type*) where
  qs : List (List α)
  rows : List (List α)
  np : ℕ

section Code

variable (P : RischOps α) (w0 w1 : α) (A B : GPoly α) (Gs : List (GPoly α))

/-- The pivot degree offset `δ = max (deg A) (deg B)`. -/
def pDelta : ℕ := max A.length B.length - 1

/-- The form of `qⱼ` from the solutions `hs` of `K`'s parametric equation, with new parameters
numbered from `np`. -/
def newForm (O : COps α) (np : ℕ) (hs : List α) : List α :=
  fSum O ((List.range hs.length).map fun l ↦ fSmul O (hs.getD l O.zero) (fUnit O (np + l)))

/-- One step: find the form of `qⱼ`. -/
def pStep (j : ℕ) (st : PSt α) : PSt α :=
  let O := P.O
  let δ := pDelta A B
  let R := eForm O w0 w1 A B Gs st.qs (j + δ)
  if A.length < B.length then
    { st with qs := st.qs.set j (fSmul O (O.neg (O.inv (B.getD δ O.zero))) R) }
  else
    let ia := O.inv (A.getD δ O.zero)
    let f := O.add (O.mul (O.natCast j) w1) (O.mul (B.getD δ O.zero) ia)
    let bs := (List.range st.np).map fun p ↦ O.neg (O.mul (R.getD p O.zero) ia)
    let r := P.prde f bs
    { qs := st.qs.set j (newForm O st.np r.1)
      rows := st.rows ++ r.2.map (·.take (st.np + r.1.length))
      np := st.np + r.1.length }

/-- The steps for `j = s - 1, …, 0`. -/
def pRun : ℕ → PSt α → PSt α
  | 0, st => st
  | s + 1, st => pRun s (pStep P w0 w1 A B Gs s st)

/-- A bound on the degree of `A q′ + B q − Σ cᵢ Gᵢ` for `deg q ≤ n`. -/
def pBound (n : ℕ) : ℕ := n + 2 + A.length + B.length + (Gs.map List.length).sum

/-- **The polynomial parametric Risch equation**, for `A`, `B` given without trailing zeros. -/
def polyPrde (n : ℕ) : PSt α :=
  let st := pRun P w0 w1 A B Gs (n + 1) ⟨List.replicate (n + 1) [], [], Gs.length⟩
  { st with rows := st.rows ++
      (List.range (pBound A B Gs n)).map (eForm P.O w0 w1 A B Gs st.qs) }

end Code

section Lengths

variable {O : COps α}

lemma getD_set_of_lt {β : Type*} (l : List β) (j k : ℕ) (u d : β) (hj : j < l.length) :
    (l.set j u).getD k d = if k = j then u else l.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = k
  · subst h; simp [hj]
  · simp [h, Ne.symm h]

lemma getD_set_ne {β : Type*} (l : List β) (j k : ℕ) (u d : β) (h : k ≠ j) :
    (l.set j u).getD k d = l.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h]

lemma length_set_getD_le {β : Type*} (l : List (List β)) (j : ℕ) (u : List β) (N : ℕ)
    (hl : ∀ k, (l.getD k []).length ≤ N) (hu : u.length ≤ N) (k : ℕ) :
    ((l.set j u).getD k []).length ≤ N := by
  by_cases hj : j < l.length
  · rw [getD_set_of_lt _ _ _ _ _ hj]; split_ifs <;> simp_all
  · rw [List.set_eq_of_length_le (by omega)]; exact hl k

lemma length_dqForm_le (w0 w1 : α) (qs : List (List α)) (N : ℕ)
    (hq : ∀ k, (qs.getD k []).length ≤ N) (l : ℕ) : (dqForm O w0 w1 qs l).length ≤ N := by
  simp only [dqForm, length_fAdd, length_fDeriv, length_fSmul]
  exact max_le (hq l) (max_le (hq (l + 1)) (hq l))

lemma length_eForm_le (w0 w1 : α) (A B : GPoly α) (Gs : List (GPoly α)) (qs : List (List α))
    (N : ℕ) (hq : ∀ k, (qs.getD k []).length ≤ N) (hG : Gs.length ≤ N) (k : ℕ) :
    (eForm O w0 w1 A B Gs qs k).length ≤ N := by
  simp only [eForm, length_fAdd]
  refine max_le (length_fSum_le _ _ ?_) (max_le (length_fSum_le _ _ ?_) (length_fSum_le _ _ ?_))
  · simp only [List.mem_map, List.mem_range]
    rintro u ⟨i, -, rfl⟩; rw [length_fSmul]; exact length_dqForm_le w0 w1 qs N hq _
  · simp only [List.mem_map, List.mem_range]
    rintro u ⟨i, -, rfl⟩; rw [length_fSmul]; exact hq _
  · simp only [List.mem_map, List.mem_range]
    rintro u ⟨i, hi, rfl⟩; rw [length_fSmul, length_fUnit]; omega

lemma length_newForm_le (np : ℕ) (hs : List α) :
    (newForm O np hs).length ≤ np + hs.length := by
  refine length_fSum_le _ _ ?_
  simp only [List.mem_map, List.mem_range]
  rintro u ⟨l, hl, rfl⟩; rw [length_fSmul, length_fUnit]; omega

end Lengths

section Top

variable {K : Type u} [Field K] [Differential K]

/-- **The pivot coefficient.** If `A` and `B` have no coefficient beyond `δ` and `P` none beyond
`j`, the coefficient of `t^(j+δ)` in `A P′ + B P` is `A_δ (P_j′ + j w₁ P_j) + B_δ P_j`. -/
lemma coeff_top (w0 w1 : K) (A B P : K[X]) (δ j : ℕ) (hA : ∀ i, δ < i → A.coeff i = 0)
    (hB : ∀ i, δ < i → B.coeff i = 0) (hP : ∀ l, j < l → P.coeff l = 0) :
    (A * implicitDeriv (C w0 + C w1 * X) P + B * P).coeff (j + δ) =
      A.coeff δ * ((P.coeff j)′ + ((j : ℕ) * w1) * P.coeff j) + B.coeff δ * P.coeff j := by
  have hD : ∀ l, j < l → (implicitDeriv (C w0 + C w1 * X) P).coeff l = 0 := fun l hl ↦ by
    rw [coeff_implicitDeriv_lin, hP l hl, hP (l + 1) (by omega)]; simp
  have hDj : (implicitDeriv (C w0 + C w1 * X) P).coeff j = (P.coeff j)′ + ((j : ℕ) * w1) * P.coeff j := by
    rw [coeff_implicitDeriv_lin, hP (j + 1) (by omega), mul_zero, add_zero]
  rw [coeff_add, coeff_mul, coeff_mul, Finset.sum_eq_single (δ, j), Finset.sum_eq_single (δ, j), hDj]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    rcases lt_or_gt_of_ne (show a ≠ δ by rintro rfl; exact hne (by simp; omega)) with h | h
    · rw [hP b (by omega), mul_zero]
    · rw [hB a h, zero_mul]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    rcases lt_or_gt_of_ne (show a ≠ δ by rintro rfl; exact hne (by simp; omega)) with h | h
    · rw [hD b (by omega), mul_zero]
    · rw [hA a h, zero_mul]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

omit [Differential K] in
/-- A product has no coefficients at or beyond `dp + dq - 1`. -/
lemma coeff_mul_eq_zero_of_le (p q : K[X]) (dp dq k : ℕ) (hp : ∀ i, dp ≤ i → p.coeff i = 0)
    (hq : ∀ i, dq ≤ i → q.coeff i = 0) (hk : dp + dq ≤ k + 1) : (p * q).coeff k = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  by_cases ha : dp ≤ a
  · rw [hp a ha, zero_mul]
  · rw [hq b (by omega), mul_zero]

end Top

end VerifiedRisch
