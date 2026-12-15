import VerifiedRisch.NormMono
import VerifiedRisch.PrimIntegrate
import VerifiedRisch.ExpShape

/-!
# `primIntegrate` meets the specification

`primIntegrate_spec`: at a logarithmic level `t = log u` (`u ≠ 0`) without new constants, every
answer of `primIntegrate` is correct: an antiderivative in the sense of `Holds`, or "not
elementary".
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {P : RischOps α} {K : Type u} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

/-- **Correctness of `primIntegrate`.** -/
theorem primIntegrate_spec (u : α) (hu : R.M.sem u ≠ 0)
    (hconst : letI := ratFuncOfDeriv (GPoly.toPoly R.M (primW P.O u))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (f : GFrac α) {r : IntResult (GFrac α)} (h : primIntegrate P u f = some r) :
    letI := ratFuncOfDeriv (GPoly.toPoly R.M (primW P.O u))
    IntSpec (GFrac.sem R.M) (GPoly.toPoly (CField.nmonomial R.M (primW P.O u)))
      (GFrac.sem R.M f) r := by
  let _ := ratFuncOfDeriv (GPoly.toPoly R.M (primW P.O u))
  have _ := differentialAlgebra_ratFuncOfDeriv (GPoly.toPoly R.M (primW P.O u))
  have hw := toPoly_primW R.M u
  have hη := sem_logCoef R.M u
  have hw' : GPoly.toPoly R.M (primW P.O u) = C (R.M.sem (logCoef P.O u)) := by rw [hw, hη]
  obtain ⟨A, D⟩ := f
  unfold primIntegrate at h
  split_ifs at h with hD0
  · simp only [Option.some.injEq] at h
    subst h
    have hD : GPoly.toPoly R.M D = 0 := (GPoly.isZero_iff R.M D).1 hD0
    simp only [IntSpec, List.map_nil, holds_nil_iff]
    simp [GFrac.sem, hD, COps.nmonomial, COps.monomial]
  split at h
  · simp at h
  · rename_i hnp
    simp only [Option.some.injEq] at h
    subst h
    exact normalPart_nonElem R.M _ A D _ _ hw' hconst hnp
  rename_i g logs q hnp
  have hdec := prim_elem_iff_poly R.M _ A D _ _ hw' hnp
  dsimp only at h
  split at h
  · simp at h
  · rename_i hch
    simp only [Option.some.injEq] at h
    subst h
    simp only [IntSpec]
    rw [hdec]
    exact prim_poly_nonElem R _ _ hw' q hconst hch
  rename_i ps hch
  obtain ⟨hl, h0, htop, hrec⟩ := primChain_some R hch
  have hA : (GPoly.toPoly R.M q).degree < (q.length + 1 : ℕ) :=
    lt_of_lt_of_le (GPoly.degree_toPoly_lt R.M q) (by exact_mod_cast Nat.le_succ _)
  have hG : (GPoly.toPoly R.M ps).degree < (q.length + 2 : ℕ) :=
    hl ▸ GPoly.degree_toPoly_lt R.M ps
  have hG0 : (GPoly.toPoly R.M ps).coeff 0 = 0 := by rw [coeff_toPoly_sem]; exact h0
  have htop' : ((GPoly.toPoly R.M ps).coeff (q.length + 1))′ = 0 := by
    rw [coeff_toPoly_sem]; rw [R.M.sem_zero, sub_zero] at htop; exact htop
  have hrec' : ∀ i, 1 ≤ i → i ≤ q.length → ((GPoly.toPoly R.M ps).coeff i)′ +
      ((i + 1 : ℕ) : K) * R.M.sem (logCoef P.O u) * (GPoly.toPoly R.M ps).coeff (i + 1) =
        (GPoly.toPoly R.M q).coeff i := fun i h1 h2 ↦ by
    rw [coeff_toPoly_sem, coeff_toPoly_sem, coeff_toPoly_sem]; exact hrec i h1 h2
  have heq := prim_poly_eq _ _ hw' _ _ q.length hA hG hG0 htop' hrec'
  have hpoly := prim_poly_iff (R.M.sem u) hu _ hw _ _ q.length hA hG hG0 htop' (hη ▸ hrec')
  rw [← hη] at hpoly
  set c₀ := P.O.add (q.getD 0 P.O.zero) (P.O.neg (P.O.mul (logCoef P.O u) (ps.getD 1 P.O.zero)))
  have hc₀ : R.M.sem c₀ = (GPoly.toPoly R.M q).coeff 0 -
      R.M.sem (logCoef P.O u) * (GPoly.toPoly R.M ps).coeff 1 := by
    simp only [c₀, R.M.sem_add, R.M.sem_neg, R.M.sem_mul, coeff_toPoly_sem, sub_eq_add_neg]
  have hspec₀ := R.integrate_spec c₀
  split at h
  · rename_i hint
    simp only [Option.some.injEq] at h
    subst h
    rw [hint] at hspec₀
    simp only [IntSpec] at hspec₀ ⊢
    rw [hdec, hpoly, ← hc₀]
    exact hspec₀
  rename_i g₀ logs₀ hint
  simp only [Option.some.injEq] at h
  subst h
  rw [hint] at hspec₀
  simp only [IntSpec] at hspec₀ ⊢
  have hθ : logDeriv (GFrac.sem R.M (liftC P.O P.O.one)) = algebraMap K (RatFunc K) 0 := by
    rw [sem_liftC, R.M.sem_one, map_one, logDeriv_one, map_zero]
  have H1 := normalPart_sound R.M _ A D (liftC P.O P.O.one) (R.M.sem (logCoef P.O u)) 0
    (by rw [hw', C_0, zero_mul, add_zero]) hθ hnp
  have H2 := holds_deriv (algebraMap K[X] (RatFunc K) (GPoly.toPoly R.M ps))
  have H3 := holds_map (L := RatFunc K) hspec₀
  have H := holds_add H1 (holds_add H2 H3)
  have hadd : ∀ a b, GFrac.sem R.M ((P.O.nmonomial (primW P.O u)).add a b) =
      GFrac.sem R.M a + GFrac.sem R.M b := (CField.nmonomial R.M (primW P.O u)).sem_add
  convert H using 1
  · rw [hc₀, ← heq]; ring
  · rw [hadd, hadd, sem_liftC]
    simp [GFrac.sem, R.M.sem_one]
  · simp only [List.map_append, List.nil_append, List.map_map]
    congr 1
    refine List.map_congr_left fun l _ ↦ ?_
    simp [liftLog, LogPoly.mapAlg, toPoly_map_liftC R.M (CField.nmonomial R.M (primW P.O u))
      (fun _ ↦ rfl)]

end VerifiedRisch
