import VerifiedRisch.KtDeg
import VerifiedRisch.KtFacts
import VerifiedRisch.DenKt

/-!
# The denominator `E` of `prdeKt` clears every solution

`kt_den`: over `K(t)` with no new constants, every solution `y` of
`y′ + (A₀/Q) y = G / H` (`A₀ / Q = a` normalized, `H` the common denominator of the `bᵢ`) is
`W / E` for a polynomial `W`, `E` being the denominator computed by `ktData`.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {P : RischOps α} {K : Type u} [Field K] [Differential K] [CharZero K]
  (R : RischField K P)

local notation "tp" => GPoly.toPoly R.M
local notation "φ" => algebraMap K[X] (RatFunc K)

lemma comDen_normFrac_spec (bs : List (GFrac α)) :
    tp (comDen P.O (bs.map (normFrac P.O))).1 ≠ 0 ∧
      (comDen P.O (bs.map (normFrac P.O))).2.length = bs.length ∧
      bs.map (GFrac.sem R.M) = (comDen P.O (bs.map (normFrac P.O))).2.map
        fun G ↦ φ (tp G) / φ (tp (comDen P.O (bs.map (normFrac P.O))).1) := by
  have hd : ∀ b ∈ bs.map (normFrac P.O), tp b.2 ≠ 0 := fun b hb ↦ by
    obtain ⟨b0, _, rfl⟩ := List.mem_map.mp hb
    exact (normFrac_spec R.M b0).2.1.ne_zero
  obtain ⟨h0, hl, hm⟩ := comDen_spec R.M _ hd
  refine ⟨h0, by rw [hl, List.length_map], ?_⟩
  rw [← hm, List.map_map]
  refine List.map_congr_left fun b _ ↦ ?_
  exact (normFrac_spec R.M b).1.symm

lemma toPoly_ktE (exp : Bool) (η : α) (a : GFrac α) (bs : List (GFrac α)) :
    tp (ktData P exp η a bs).2.2.2.2 =
      tp (comDen P.O (bs.map (normFrac P.O))).1 *
        tp (normFrac P.O a).2 ^ indBound P (normFrac P.O a).2 (normFrac P.O a).1
          (GPoly.derivT P.O (ktW P.O exp η) (normFrac P.O a).2) *
        (if exp then X ^ (max (GPoly.splitX P.O (comDen P.O (bs.map (normFrac P.O))).1).1
          (if P.O.isZero ((normFrac P.O a).2.headD P.O.zero) then 0 else
            expSpecBound (P.logDerivRel (P.O.neg (P.O.mul ((normFrac P.O a).1.headD P.O.zero)
              (P.O.inv ((normFrac P.O a).2.headD P.O.zero)))) [η]))) else 1) := by
  cases exp <;> simp [ktData, toPoly_gpow, R.M.sem_one]

/-- **The denominator.** -/
theorem kt_den (exp : Bool) (η : α)
    (hconst : letI := ratFuncOfDeriv (tp (ktW P.O exp η))
      ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)))
    (hη : R.ldrOk (R.M.sem η))
    (a : GFrac α) (bs : List (GFrac α)) (G : K[X]) (y : RatFunc K) :
    letI := ratFuncOfDeriv (tp (ktW P.O exp η))
    y′ + φ (tp (normFrac P.O a).1) / φ (tp (normFrac P.O a).2) * y =
        φ G / φ (tp (comDen P.O (bs.map (normFrac P.O))).1) →
      ∃ W : K[X], y = φ W / φ (tp (ktData P exp η a bs).2.2.2.2) := by
  intro h
  obtain ⟨-, hmon, hcop⟩ := normFrac_spec R.M a
  have hH := (comDen_normFrac_spec R bs).1
  rw [toPoly_ktE]
  set A0 := (normFrac P.O a).1
  set Q := (normFrac P.O a).2
  set H := (comDen P.O (bs.map (normFrac P.O))).1
  have hind : ∀ (p : K[X]) (e : ℕ), Irreducible p → p ∣ tp Q →
      p ∣ tp A0 - C (e : K) * implicitDeriv (tp (ktW P.O exp η)) (tp Q) →
      e ≤ indBound P Q A0 (GPoly.derivT P.O (ktW P.O exp η) Q) := fun p e hp hpq hpP ↦
    le_indBound R Q A0 _ hmon hcop e p hp hpq (by rwa [GPoly.toPoly_derivT])
  cases exp
  · rw [toPoly_ktW_false R.M] at hconst h hind
    obtain ⟨W, hW⟩ := den_prim (R.M.sem η) hconst (tp A0) (tp Q) G (tp H) hmon.ne_zero hH _
      hind y h
    exact ⟨W, by rw [hW, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), mul_one]⟩
  · rw [toPoly_ktW_true R.M] at hconst h hind
    simp only [ite_true]
    refine den_exp (R.M.sem η) hconst (tp A0) (tp Q) G (tp H) hmon.ne_zero hH hcop _ hind _ _
      (GPoly.toPoly_splitX R.M H) (GPoly.not_X_dvd_splitX R.M H hH) _ (le_max_left _ _) ?_ y h
    intro hXQ r hr e he
    have hQ0 : R.M.sem (Q.headD P.O.zero) ≠ 0 := by
      rw [List.headD_eq_getD, ← coeff_toPoly_sem]
      exact fun h0 ↦ hXQ (X_dvd_iff.mpr h0)
    have hz : P.O.isZero (Q.headD P.O.zero) = false := by
      rw [Bool.eq_false_iff]; exact fun h1 ↦ hQ0 ((R.M.isZero_iff _).mp h1)
    simp only [hz, Bool.false_eq_true, ite_false] at hr
    have hres := R.logDerivRel_spec (P.O.neg (P.O.mul (A0.headD P.O.zero)
      (P.O.inv (Q.headD P.O.zero)))) [η] fun w hw ↦ by
        rw [List.mem_singleton] at hw; subst hw; exact hη
    simp only [List.map_cons, List.map_nil, R.M.sem_neg, R.M.sem_mul, R.M.sem_inv] at hres
    have hr' := lt_of_le_of_lt (le_max_right _ _) hr
    rw [← expSpecBound_map R.M.sem] at hr'
    have := expSpecBound_spec (R.M.sem η) hconst _ _ hres r hr' e he
    rwa [coeff_toPoly_sem, coeff_toPoly_sem, ← List.headD_eq_getD, ← List.headD_eq_getD,
      div_eq_mul_inv]

end VerifiedRisch
