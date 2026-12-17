import VerifiedRisch.R2RbarTable

/-!
# The values at infinity that `resDeriv` computes (W4, part 5)

`sem_valInf_div`: `valInf p q a` is the value at infinity of `p t^a / q`, when that has no pole.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {E : Type*} [Field E] [Algebra K[X] E] [FaithfulSMul K[X] E]

local notation "tp" => GPoly.toPoly M

/-- **`valInf p q a` is the value at infinity of `p t^a / q`.** -/
lemma sem_valInf_div (p q : GPoly α) (a : ℤ) (hq : tp q ≠ 0)
    (hmem : algebraMap K[X] E (tp p) * tE K E ^ a / algebraMap K[X] E (tp q) ∈ infRing K E) :
    M.sem (valInf O p q a) =
      infVal K (algebraMap K[X] E (tp p) * tE K E ^ a / algebraMap K[X] E (tp q)) := by
  have htE : tE K E ≠ 0 := tE_ne_zero
  have hqE : algebraMap K[X] E (tp q) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hq
  by_cases hp : tp p = 0
  · have : degZ O p < 0 := by rw [degZ_of_eq M p hp]; omega
    simp only [valInf, this, ↓reduceIte, hp, map_zero, zero_mul, zero_div, M.sem_zero]
    simpa using (infVal_zMap (K := K) (E := E) 0).symm
  set D := (tp q).natDegree with hD
  have hden : algebraMap K[X] E (tp q) * tE K E ^ (-(D : ℤ)) ∈ infRing K E :=
    (poly_mul_mem_infRing_iff (tp q) D).2 (Or.inr le_rfl)
  have hdenv : infVal K (algebraMap K[X] E (tp q) * tE K E ^ (-(D : ℤ))) = (tp q).coeff D :=
    infVal_poly_mul le_rfl
  have hden0 : algebraMap K[X] E (tp q) * tE K E ^ (-(D : ℤ)) ≠ 0 :=
    mul_ne_zero hqE (zpow_ne_zero _ htE)
  have hnum : algebraMap K[X] E (tp p) * tE K E ^ (-(((D : ℤ) - a))) =
      algebraMap K[X] E (tp p) * tE K E ^ a / algebraMap K[X] E (tp q) *
        (algebraMap K[X] E (tp q) * tE K E ^ (-(D : ℤ))) := by
    rw [show -((D : ℤ) - a) = a + -(D : ℤ) by ring, zpow_add₀ htE]
    field_simp
  have hnum' : algebraMap K[X] E (tp p) * tE K E ^ (-(((D : ℤ) - a))) ∈ infRing K E := by
    rw [hnum]; exact mul_mem hmem hden
  have hdeg := ((poly_mul_mem_infRing_iff (E := E) (tp p) ((D : ℤ) - a)).1 hnum').resolve_left hp
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (D : ℤ) - a = N := ⟨((D : ℤ) - a).toNat, by omega⟩
  rw [hN] at hnum' hnum hdeg
  have hnd : (tp p).natDegree ≤ N := by exact_mod_cast hdeg
  have hval := infVal_mul hmem hden
  rw [← hnum, infVal_poly_mul hnd, hdenv] at hval
  have hlc : (tp q).coeff D ≠ 0 := by
    rw [hD, coeff_natDegree]; exact leadingCoeff_ne_zero.2 hq
  have hresult : infVal K (algebraMap K[X] E (tp p) * tE K E ^ a / algebraMap K[X] E (tp q)) =
      (tp p).coeff N / (tp q).coeff D := by
    rw [eq_div_iff hlc]; exact hval.symm
  rw [hresult]
  have hd : degZ O p = (tp p).natDegree := degZ_of_ne M p hp
  have hdq : degZ O q = D := degZ_of_ne M q hq
  have hd0 : ¬ degZ O p < 0 := by rw [hd]; omega
  simp only [valInf, hd0, ↓reduceIte]
  rw [hd, hdq]
  by_cases hdN : (tp p).natDegree = N
  · have : ((tp p).natDegree : ℤ) + a = D := by omega
    simp only [this, ↓reduceIte]
    rw [M.sem_mul, M.sem_inv, sem_lcP M p, sem_lcP M q, ← hdN, coeff_natDegree, hD,
      coeff_natDegree, div_eq_mul_inv]
  · have : ¬ (((tp p).natDegree : ℤ) + a = D) := by omega
    simp only [this, ↓reduceIte, M.sem_zero]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_div]

end VerifiedRisch.R2
