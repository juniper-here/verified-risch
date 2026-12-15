import VerifiedRisch.NormMono
import VerifiedRisch.ExpIntegrate
import VerifiedRisch.StepNonElem

/-!
# `expIntegrate` meets the specification

`expIntegrate_spec`: at an exponential level without new constants, every answer of
`expIntegrate` is correct: an antiderivative in the sense of `Holds`, or "not elementary".
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {P : RischOps α} {K : Type u} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

/-- **Correctness of `expIntegrate`.** -/
theorem expIntegrate_spec (u : α)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M (expW P.O u))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (f : GFrac α) {r : IntResult (GFrac α)} (h : expIntegrate P u f = some r) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (expW P.O u))
    IntSpec (GFrac.sem R.M) (GPoly.toPoly (CField.nmonomial R.M (expW P.O u)))
      (GFrac.sem R.M f) r := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (expW P.O u))
  have _ := differentialAlgebra_ratFuncOfDeriv (GPoly.toPoly R.M (expW P.O u))
  have hw := toPoly_expW R.M u
  obtain ⟨A, D⟩ := f
  unfold expIntegrate at h
  split_ifs at h with hD0
  · simp only [Option.some.injEq] at h
    subst h
    have hD : GPoly.toPoly R.M D = 0 := (GPoly.isZero_iff R.M D).1 hD0
    simp only [IntSpec, List.map_nil, holds_nil_iff]
    simp [GFrac.sem, hD, COps.nmonomial, COps.monomial]
  have hD : GPoly.toPoly R.M D ≠ 0 := fun h0 ↦ hD0 ((GPoly.isZero_iff R.M D).2 h0)
  split at h
  · simp at h
  · rename_i hnp
    simp only [Option.some.injEq] at h
    subst h
    exact expNormalPart_nonElem R.M _ A D (tC P.O) _ hw hconst hD hnp
  rename_i g logs q v k hnp
  have hdec := expNormalPart_decides R.M _ A D (tC P.O) (R.M.sem u) hw hconst hD hnp
  set Λc := GPoly.add P.O (GPoly.mul P.O q (GPoly.monomial P.O k P.O.one)) v with hΛc
  have hΛ : GPoly.toPoly R.M Λc = GPoly.toPoly R.M q * X ^ k + GPoly.toPoly R.M v := by
    simp [Λc, R.M.sem_one]
  rw [← hΛ] at hdec
  dsimp only at h
  split at h
  · simp at h
  · rename_i hrd
    simp only [Option.some.injEq] at h
    subst h
    simp only [IntSpec]
    rw [hdec]
    rintro ⟨hall, -⟩
    obtain ⟨i, hik, hno⟩ := expRdes_none R hrd
    obtain ⟨y, hy⟩ := hall i hik
    exact hno y (by rw [hy, coeff_toPoly_sem])
  rename_i ys hrd
  have hspec₀ := R.integrate_spec (Λc.getD k P.O.zero)
  split at h
  · rename_i hint
    simp only [Option.some.injEq] at h
    subst h
    rw [hint] at hspec₀
    simp only [IntSpec] at hspec₀ ⊢
    rw [hdec]
    rintro ⟨-, h2⟩
    exact hspec₀ (by rwa [coeff_toPoly_sem] at h2)
  rename_i g₀ logs₀ hint
  simp only [Option.some.injEq] at h
  subst h
  rw [hint] at hspec₀
  simp only [IntSpec] at hspec₀ ⊢
  have hθ : logDeriv (GFrac.sem R.M (tC P.O)) = algebraMap K (RatFunc K) (R.M.sem u)′ := by
    rw [sem_tC, logDeriv, ratFuncOfDeriv_X, hw, map_mul, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C, RatFunc.algebraMap_X, mul_div_assoc,
      div_self RatFunc.X_ne_zero, mul_one]
  have H1 := expNormalPart_sound R.M _ A D (tC P.O) 0 (R.M.sem u)′ (by rw [hw, C_0, zero_add])
    hθ hD hnp
  set Y := GPoly.toPoly R.M ys
  have H2 := holds_deriv (algebraMap K[X] (RatFunc K) Y / RatFunc.X ^ k)
  have H3 := holds_map (L := RatFunc K) hspec₀
  have H := holds_add H1 (holds_add H2 H3)
  obtain ⟨hl, hys⟩ := expRdes_some R hrd
  have hlaur := deriv_laurent _ (R.M.sem u)′ hw Y (GPoly.toPoly R.M Λc) k Λc.length
    (hl ▸ GPoly.degree_toPoly_lt R.M ys) (GPoly.degree_toPoly_lt R.M Λc) fun i hi ↦ by
      have := hys i (hl ▸ hi)
      simp only [add_zero] at this
      rw [coeff_toPoly_sem, coeff_toPoly_sem, this]
  rw [coeff_toPoly_sem] at hlaur
  have hadd : ∀ a b, GFrac.sem R.M ((P.O.nmonomial (expW P.O u)).add a b) =
      GFrac.sem R.M a + GFrac.sem R.M b := (CField.nmonomial R.M (expW P.O u)).sem_add
  have hX : (RatFunc.X : RatFunc K) ^ k ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  convert H using 1
  · rw [hlaur, hΛ]
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X]
    field_simp
    ring
  · rw [hadd, hadd, sem_liftC]
    simp [GFrac.sem, R.M.sem_one, Y]
  · simp only [List.map_append, List.nil_append, List.map_map]
    congr 1
    refine List.map_congr_left fun l _ ↦ ?_
    simp [liftLog, LogPoly.mapAlg, toPoly_map_liftC R.M (CField.nmonomial R.M (expW P.O u))
      (fun _ ↦ rfl)]

end VerifiedRisch
