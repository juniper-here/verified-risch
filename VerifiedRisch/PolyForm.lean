import VerifiedRisch.Forms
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

section Semantics

variable {O} {K : Type u} [Field K] [Differential K] (M : CField α K O)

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
