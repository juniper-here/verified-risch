import VerifiedRisch.ExpIntegrate

/-!
# Linear forms in constant parameters, and the coefficients of `A q′ + B q − Σ cᵢ Gᵢ`

The parametric Risch equation over `K(t)` is solved coefficient by coefficient. The unknown
coefficients `qⱼ ∈ K` of `q = Σ qⱼ tʲ` are kept as **linear forms** `Σₚ λₚ πₚ` in constant
parameters `πₚ` (the unknown constants `cᵢ`, and the constants that each call of `K`'s own
parametric solver adds). A form is a list of codes `λₚ`; `ev M u π` is its value.

`eForm` computes, as a form, the coefficient of `tᵏ` in `A q′ + B q − Σ cᵢ Gᵢ` for
`t′ = w₀ + w₁ t` (a logarithm `w₁ = 0`, or an exponential `w₀ = 0`), where `cᵢ = π i`.
`ev_eForm`: its value is that coefficient, when all parameters are constants.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- The sum of two forms. -/
def fAdd : List α → List α → List α
  | [], v => v
  | a :: u, [] => a :: u
  | a :: u, b :: v => O.add a b :: fAdd u v

/-- A form times a scalar. -/
def fSmul (a : α) (u : List α) : List α := u.map (O.mul a)

/-- The derivative of a form (the parameters are constants). -/
def fDeriv (u : List α) : List α := u.map O.deriv

/-- The form `πᵢ`. -/
def fUnit (i : ℕ) : List α := List.replicate i O.zero ++ [O.one]

/-- A sum of forms. -/
def fSum (us : List (List α)) : List α := us.foldr (fAdd O) []

/-- The coefficient of `tˡ` in `q′`, for `t′ = w₀ + w₁ t`, as a form. -/
def dqForm (w0 w1 : α) (qs : List (List α)) (l : ℕ) : List α :=
  fAdd O (fDeriv O (qs.getD l []))
    (fAdd O (fSmul O (O.mul (O.natCast (l + 1)) w0) (qs.getD (l + 1) []))
      (fSmul O (O.mul (O.natCast l) w1) (qs.getD l [])))

/-- The coefficient of `tᵏ` in `A q′ + B q − Σ cᵢ Gᵢ`, as a form, with `cᵢ = π i`. -/
def eForm (w0 w1 : α) (A B : GPoly α) (Gs : List (GPoly α)) (qs : List (List α)) (k : ℕ) :
    List α :=
  fAdd O (fSum O ((List.range (k + 1)).map fun i ↦
      fSmul O (A.getD i O.zero) (dqForm O w0 w1 qs (k - i))))
    (fAdd O (fSum O ((List.range (k + 1)).map fun i ↦
      fSmul O (B.getD i O.zero) (qs.getD (k - i) [])))
      (fSum O ((List.range Gs.length).map fun i ↦
        fSmul O (O.neg ((Gs.getD i []).getD k O.zero)) (fUnit O i))))

section Lengths

variable {O}

lemma length_fAdd : ∀ u v : List α, (fAdd O u v).length = max u.length v.length
  | [], v => by simp [fAdd]
  | a :: u, [] => by simp [fAdd]
  | a :: u, b :: v => by simp [fAdd, length_fAdd u v, Nat.succ_max_succ]

@[simp] lemma length_fSmul (a : α) (u : List α) : (fSmul O a u).length = u.length := by
  simp [fSmul]

@[simp] lemma length_fDeriv (u : List α) : (fDeriv O u).length = u.length := by simp [fDeriv]

@[simp] lemma length_fUnit (i : ℕ) : (fUnit O i).length = i + 1 := by simp [fUnit]

lemma length_fSum_le (us : List (List α)) (N : ℕ) (h : ∀ u ∈ us, u.length ≤ N) :
    (fSum O us).length ≤ N := by
  induction us with
  | nil => simp [fSum]
  | cons u us ih =>
    simp only [fSum, List.foldr_cons] at ih ⊢
    rw [length_fAdd]
    exact max_le (h u (by simp)) (ih fun v hv ↦ h v (by simp [hv]))

end Lengths

section Semantics

variable {O} {K : Type u} [Field K] [Differential K] (M : CField α K O)

/-- The value of a form at the parameters `π`. -/
noncomputable def ev (u : List α) (π : ℕ → K) : K :=
  ∑ p ∈ Finset.range u.length, M.sem (u.getD p O.zero) * π p

lemma ev_eq_sum (u : List α) (π : ℕ → K) (N : ℕ) (hN : u.length ≤ N) :
    ev M u π = ∑ p ∈ Finset.range N, M.sem (u.getD p O.zero) * π p := by
  rw [ev, ← Finset.sum_range_add_sum_Ico _ hN, left_eq_add]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [List.getD_eq_default _ _ (by simp at hp; omega), M.sem_zero, zero_mul]

@[simp] lemma ev_nil (π : ℕ → K) : ev M ([] : List α) π = 0 := by simp [ev]

lemma sem_getD_fAdd : ∀ (u v : List α) (p : ℕ),
    M.sem ((fAdd O u v).getD p O.zero) = M.sem (u.getD p O.zero) + M.sem (v.getD p O.zero)
  | [], v, p => by simp [fAdd, M.sem_zero]
  | a :: u, [], p => by simp [fAdd, M.sem_zero]
  | a :: u, b :: v, 0 => by simp [fAdd, M.sem_add]
  | a :: u, b :: v, p + 1 => by
    simp only [fAdd, List.getD_cons_succ]; exact sem_getD_fAdd u v p

lemma ev_fAdd (u v : List α) (π : ℕ → K) : ev M (fAdd O u v) π = ev M u π + ev M v π := by
  rw [ev_eq_sum M _ π (max u.length v.length) (length_fAdd u v).le,
    ev_eq_sum M u π (max u.length v.length) (le_max_left _ _),
    ev_eq_sum M v π (max u.length v.length) (le_max_right _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sem_getD_fAdd, add_mul]

lemma ev_fSmul (a : α) (u : List α) (π : ℕ → K) :
    ev M (fSmul O a u) π = M.sem a * ev M u π := by
  rw [ev, ev, length_fSmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [fSmul, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, M.sem_mul,
    List.getD_eq_getElem _ _ (by simpa using hp), mul_assoc]

lemma ev_fDeriv (u : List α) (π : ℕ → K) (hπ : ∀ p, (π p)′ = 0) :
    ev M (fDeriv O u) π = (ev M u π)′ := by
  rw [ev, ev, length_fDeriv, map_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [fDeriv, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, M.sem_deriv,
    List.getD_eq_getElem _ _ (by simpa using hp), Derivation.leibniz, hπ, smul_zero, zero_add,
    smul_eq_mul, mul_comm]

lemma ev_fUnit (i : ℕ) (π : ℕ → K) : ev M (fUnit O i) π = π i := by
  rw [ev, length_fUnit, Finset.sum_range_succ, Finset.sum_eq_zero fun p hp ↦ ?_, zero_add]
  · rw [fUnit, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
    simp [M.sem_one]
  · rw [fUnit, List.getD_eq_getElem _ _ (by simp at hp ⊢; omega),
      List.getElem_append_left (by simp at hp ⊢; omega)]
    simp [M.sem_zero]

lemma ev_fSum (us : List (List α)) (π : ℕ → K) :
    ev M (fSum O us) π = (us.map fun u ↦ ev M u π).sum := by
  induction us with
  | nil => simp [fSum]
  | cons u us ih => simp only [fSum, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢; rw [ev_fAdd, ih]

lemma sum_map_range {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The polynomial `Σ qₗ tˡ` whose coefficients are the values of the forms `qs`. -/
noncomputable def polyOf (qs : List (List α)) (π : ℕ → K) : K[X] :=
  ∑ l ∈ Finset.range qs.length, C (ev M (qs.getD l []) π) * X ^ l

lemma coeff_polyOf (qs : List (List α)) (π : ℕ → K) (l : ℕ) :
    (polyOf M qs π).coeff l = ev M (qs.getD l []) π := by
  rw [polyOf, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by simp at h; omega), ev_nil]

/-- The coefficients of `q′` for `t′ = w₀ + w₁ t`. -/
lemma coeff_implicitDeriv_lin (w0 w1 : K) (Q : K[X]) (l : ℕ) :
    (implicitDeriv (C w0 + C w1 * X) Q).coeff l =
      (Q.coeff l)′ + ((l + 1 : ℕ) * w0) * Q.coeff (l + 1) + ((l : ℕ) * w1) * Q.coeff l := by
  have h : (C w0 + C w1 * X) * derivative Q = C w0 * derivative Q + C w1 * (X * derivative Q) := by
    ring
  rw [show implicitDeriv (C w0 + C w1 * X) Q = mapCoeffs Q + (C w0 + C w1 * X) * derivative Q
    from rfl, coeff_add, coeff_mapCoeffs, h, coeff_add, coeff_C_mul, coeff_C_mul, coeff_derivative]
  rcases l with _ | l
  · rw [coeff_X_mul_zero]; push_cast; ring
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma ev_dqForm (w0 w1 : α) (qs : List (List α)) (π : ℕ → K) (hπ : ∀ p, (π p)′ = 0) (l : ℕ) :
    ev M (dqForm O w0 w1 qs l) π =
      (implicitDeriv (C (M.sem w0) + C (M.sem w1) * X) (polyOf M qs π)).coeff l := by
  rw [coeff_implicitDeriv_lin, coeff_polyOf, coeff_polyOf, dqForm, ev_fAdd, ev_fAdd, ev_fSmul,
    ev_fSmul, ev_fDeriv M _ π hπ, M.sem_mul, M.sem_mul, M.sem_natCast, M.sem_natCast]
  ring

/-- **The value of `eForm` is the coefficient of `A q′ + B q − Σ cᵢ Gᵢ`.** -/
theorem ev_eForm (w0 w1 : α) (A B : GPoly α) (Gs : List (GPoly α)) (qs : List (List α))
    (π : ℕ → K) (hπ : ∀ p, (π p)′ = 0) (k : ℕ) :
    ev M (eForm O w0 w1 A B Gs qs k) π =
      (GPoly.toPoly M A * implicitDeriv (C (M.sem w0) + C (M.sem w1) * X) (polyOf M qs π) +
        GPoly.toPoly M B * polyOf M qs π -
        ∑ i ∈ Finset.range Gs.length, C (π i) * GPoly.toPoly M (Gs.getD i [])).coeff
        k := by
  have h1 : ev M (fSum O ((List.range (k + 1)).map fun i ↦
      fSmul O (A.getD i O.zero) (dqForm O w0 w1 qs (k - i)))) π =
      (GPoly.toPoly M A * implicitDeriv (C (M.sem w0) + C (M.sem w1) * X)
        (polyOf M qs π)).coeff k := by
    rw [ev_fSum, List.map_map, sum_map_range, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.comp, ev_fSmul, ev_dqForm M w0 w1 qs π hπ, coeff_toPoly_sem M]
  have h2 : ev M (fSum O ((List.range (k + 1)).map fun i ↦
      fSmul O (B.getD i O.zero) (qs.getD (k - i) []))) π =
      (GPoly.toPoly M B * polyOf M qs π).coeff k := by
    rw [ev_fSum, List.map_map, sum_map_range, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.comp, ev_fSmul, coeff_polyOf, coeff_toPoly_sem M]
  have h3 : ev M (fSum O ((List.range Gs.length).map fun i ↦
      fSmul O (O.neg ((Gs.getD i []).getD k O.zero)) (fUnit O i))) π =
      -(∑ i ∈ Finset.range Gs.length,
        C (π i) * GPoly.toPoly M (Gs.getD i [])).coeff k := by
    rw [ev_fSum, List.map_map, sum_map_range, finsetSum_coeff, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.comp, ev_fSmul, ev_fUnit, M.sem_neg, coeff_C_mul, coeff_toPoly_sem M]
    ring
  rw [eForm, ev_fAdd, ev_fAdd, h1, h2, h3, coeff_sub, coeff_add]
  ring

end Semantics

end VerifiedRisch
