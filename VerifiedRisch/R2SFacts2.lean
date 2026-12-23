import VerifiedRisch.R2SFacts
import VerifiedRisch.R2SD0Glue

/-!
# `RamFacts` for `ramData` (milestone S5)

`ramFacts_spec`: for `E > 0` and `ramData … = some r`, `RamFacts` holds for `r.iota`, `r.C`,
`r.w1E` with `d` the matrix of `δ` on `R̄` (`resDeriv`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {F : Type*} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F]
  {L : Type*} [CommRing L] [IsReduced L] [IsArtinianRing L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [Algebra K L] [IsScalarTower K K[X] L] [Algebra F L] [IsScalarTower K[X] F L]
  [Algebra.IsSeparable F L] [FiniteDimensional F L]
  {θ : L} {k : ℕ} {fs : Row α}

local notation "tp" => GPoly.toPoly M

theorem ramFacts_spec {E : ℕ} (hE : 0 < E) (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    {o : Ord α} {e : List ℤ} (hnb : normBasis O (k + 1) fs = some (o, e)) (exp : Bool) (η : α)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (implicitDeriv (tp (ktW O exp η)) p))
    (hw : (tp (ktW O exp η)).natDegree ≤ 1) {r : RamData α}
    (hr : ramData O (k + 1) fs exp η o e E = some r) :
    RamFacts M (k + 1) E
      (fun i l ↦ M.sem (((resDeriv O (k + 1) fs (ktW O exp η) o e).getD i []).getD l O.zero))
      r.iota r.C r.w1E := by
  obtain ⟨hfsS, hnbS, hw1⟩ := ramData_some (O := O) (k + 1) fs exp η o e E hr
  obtain ⟨hio, hC⟩ := ramData_iota_C (O := O) (k + 1) fs exp η o e E hr
  rw [hio, hC]
  rw [hfsS] at hnbS ⊢
  have hsep := sPoly_separable M hE F S
  have hEK : (E : K) ≠ 0 := Nat.cast_ne_zero.2 hE.ne'
  have hX : algebraMap K[X] (RatFunc K) (X ^ (E - 1)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (pow_ne_zero _ X_ne_zero)
  cases exp
  · have hs : M.sem r.w1E = 0 := by rw [hw1]; simp [M.sem_zero]
    refine ramFacts_core hE S hsp hinv hnb false η hD hw
      (algebraMap K[X] (RatFunc K) (C (M.sem η / E)) /
        algebraMap K[X] (RatFunc K) (X ^ (E - 1))) hsep ?_ ?_ (w1 := r.w1E) ?_ hnbS
    · rw [tp_ramM, tp_ramW]
      simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp
    · rw [tp_ktW]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact emb_hg_prim hEK _
    · rw [hs]
      exact derivData_prim hE hsep _
  · have hs : M.sem r.w1E = M.sem η / E := by
      rw [hw1]; simp [M.sem_mul, M.sem_inv, M.sem_natCast, div_eq_mul_inv]
    refine ramFacts_core hE S hsp hinv hnb true η hD hw
      (algebraMap K[X] (RatFunc K) (C (M.sem η / E) * X)) hsep ?_ ?_ (w1 := r.w1E) ?_ hnbS
    · rw [tp_ramM, tp_ramW]
      simp only [↓reduceIte, map_one, one_mul]
    · rw [tp_ktW]
      simp only [↓reduceIte]
      exact emb_hg_exp hE hEK _
    · rw [hs]
      exact derivData_exp hsep _

end VerifiedRisch.R2
