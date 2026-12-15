import VerifiedRisch.KtCode
import VerifiedRisch.DegBound
import VerifiedRisch.PrimDeg
import VerifiedRisch.ExpIntegrate

/-!
# `ktDeg` bounds the degree of every solution of `A W′ + B W = G`

`ktDeg_spec`: over `K(t)` with no new constants (`t′ = η t` or `t′ = η`), every polynomial
solution `W` of `A W′ + B W = G`, with `G` vanishing from the longest `Gᵢ` on, has
`deg W ≤ ktDeg P exp η A B Gs`.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

section Sem

variable {O : COps α} {K : Type u} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M

lemma toPoly_ktW_false (η : α) : tp (ktW O false η) = C (M.sem η) + C 0 * X := by
  simp [ktW]

lemma toPoly_ktW_true (η : α) : tp (ktW O true η) = C 0 + C (M.sem η) * X := by
  simp [ktW, M.sem_zero]

lemma natDegree_toPoly_le (p : GPoly α) : (tp p).natDegree ≤ p.length - 1 := by
  by_cases h0 : tp p = 0
  · simp [h0]
  have h1 := GPoly.degree_toPoly_lt M p
  have := (natDegree_lt_iff_degree_lt h0).mpr h1
  omega

lemma natDegree_toPoly_trim (p : GPoly α) (hp : GPoly.trim O p = p) (h0 : tp p ≠ 0) :
    (tp p).natDegree = p.length - 1 := by
  have hne : GPoly.trim O p ≠ [] := fun h ↦ h0 ((GPoly.trim_eq_nil_iff M p).mp h)
  have := (GPoly.natDegree_toPoly_of_trim_ne_nil M hne).1
  rwa [hp] at this

end Sem

variable {P : RischOps α} {K : Type u} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

local notation "tp" => GPoly.toPoly R.M

/-- **The degree bound.** -/
theorem ktDeg_spec (exp : Bool) (η : α)
    (hconst : letI := ratFuncOfDeriv (tp (ktW P.O exp η))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (hη : R.ldrOk (R.M.sem η))
    (A B : GPoly α) (Gs : List (GPoly α)) (hA : GPoly.trim P.O A = A)
    (hB : GPoly.trim P.O B = B) (hA0 : tp A ≠ 0) (W G : K[X])
    (hG : ∀ d, (Gs.map List.length).foldr max 0 ≤ d → G.coeff d = 0)
    (h : tp A * implicitDeriv (tp (ktW P.O exp η)) W + tp B * W = G) :
    W.natDegree ≤ ktDeg P exp η A B Gs := by
  have hdA := natDegree_toPoly_trim R.M A hA hA0
  have hco := coeff_toPoly_sem R.M
  have hAl : 0 < A.length := by
    rcases A with _ | _
    · exact absurd (by simp) hA0
    · simp
  unfold ktDeg
  by_cases hlt : A.length < B.length
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hB0 : tp B ≠ 0 := by
      intro h0
      have hBn : B = [] := by rw [← hB]; exact (GPoly.trim_eq_nil_iff R.M B).mpr h0
      rw [hBn] at hlt
      simp at hlt
    have hdB := natDegree_toPoly_trim R.M B hB hB0
    have hAB : (tp A).natDegree < (tp B).natDegree := by rw [hdA, hdB]; omega
    obtain ⟨w0, b, hw⟩ : ∃ w0 b, tp (ktW P.O exp η) = C w0 + C b * X := by
      cases exp
      exacts [⟨_, _, toPoly_ktW_false R.M η⟩, ⟨_, _, toPoly_ktW_true R.M η⟩]
    rw [hw] at h
    have := deg_bound_gt w0 b (tp A) (tp B) W G hAB _ hG h
    rwa [hdB] at this
  rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
  have hBA : (tp B).natDegree ≤ (tp A).natDegree := by
    have h1 := natDegree_toPoly_le R.M B
    rw [hdA]
    exact h1.trans (by omega)
  have hAδ : R.M.sem (A.getD (A.length - 1) P.O.zero) ≠ 0 := by
    rw [← hco, ← hdA]; exact leadingCoeff_ne_zero.mpr hA0
  cases exp
  · -- primitive
    rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
    rw [toPoly_ktW_false R.M] at h hconst
    have := deg_bound_prim _ (tp A) (tp B) W G hBA hA0 _ hG (primSpecBound P (ktBt P.O A B) η)
      (fun D _ hD ↦ ?_) h
    · rwa [hdA] at this
    refine primSpecBound_spec R _ η (prim_not_deriv (R.M.sem η) hconst) D ?_
    obtain ⟨u, hu⟩ := hD
    refine ⟨u, hu.trans ?_⟩
    congr 2
    have hX : ∀ p : GPoly α, X * tp p = tp (P.O.zero :: p) := fun p ↦ by
      simp [R.M.sem_zero]
    simp only [primBeta, primLam, ktBt, ktLam, hX, hco, hdA, R.M.sem_mul, R.M.sem_add,
      R.M.sem_neg, R.M.sem_inv]
    field_simp
    ring
  · -- exponential
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    rw [toPoly_ktW_true R.M] at h hconst
    have := deg_bound_hom _ (tp A) (tp B) W G hBA hA0 _ hG
      (expSpecBound (P.logDerivRel (P.O.neg (ktLam P.O A B)) [P.O.neg η])) (fun r hr e he ↦ ?_) h
    · rwa [hdA] at this
    have hres := R.logDerivRel_spec (P.O.neg (ktLam P.O A B)) [P.O.neg η] fun w hw ↦ by
      rw [List.mem_singleton] at hw; subst hw
      simpa [R.M.sem_neg] using R.ldrOk_qsmul (-1) _ hη
    simp only [List.map_cons, List.map_nil, R.M.sem_neg, ktLam, R.M.sem_mul,
      R.M.sem_inv] at hres
    rw [← expSpecBound_map R.M.sem] at hr
    have := expSpecBound_spec_neg (R.M.sem η) hconst _ _ hres r hr e he
    rwa [hco, hco, hdA, div_eq_mul_inv]

end VerifiedRisch
