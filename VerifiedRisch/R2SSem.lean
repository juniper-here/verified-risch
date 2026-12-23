import VerifiedRisch.R2InfXSpec
import VerifiedRisch.R2SResC
import VerifiedRisch.R2SFacts2
import VerifiedRisch.R2AbhPlug

/-!
# The semantics of the `s`-curve (milestone S6)

`ramSem_spec`: for `E > 0` and `ramData … = some r`, `RamSem` holds: the residue algebra `R̄ₛ`
with the level-`0` matrix of `D₀`, and the coordinate facts `RamFacts`.
-/

open Polynomial Differential

namespace VerifiedRisch.R2

open GPoly Ech Round2

universe u

variable {β : Type*} {K : Type u} [Field K] [Differential K] [CharZero K] (Pi : RischOps β)
  {O : COps (GFrac β)} {M : CField (GFrac β) K O}

local notation "tp" => GPoly.toPoly M

section Red

variable {L : Type u} [CommRing L] [IsReduced L] [IsArtinianRing L] [Differential L]
  [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ} {fs : Row (GFrac β)}
  {F : Type*} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]

/-- **`RamSem` holds** for every found ramified `E`. -/
theorem ramSem_spec {E : ℕ} (hE : 0 < E) (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    {o : Ord (GFrac β)} {e : List ℤ} (hnb : normBasis O (k + 1) fs = some (o, e)) (exp : Bool)
    (η : GFrac β)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (implicitDeriv (tp (ktW O exp η)) p))
    (hw : (tp (ktW O exp η)).natDegree ≤ 1) {r : RamData (GFrac β)}
    (hr : ramData O (k + 1) fs exp η o e E = some r) :
    RamSem (K := K) M (k + 1) E r
      (fun i l ↦ M.sem (((resDeriv O (k + 1) fs (ktW O exp η) o e).getD i []).getD l O.zero)) := by
  refine ⟨?_, ramFacts_spec hE S hsp hinv hnb exp η hD hw hr⟩
  obtain ⟨hfsS, hnbS, hw1⟩ := ramData_some (O := O) (k + 1) fs exp η o e E hr
  obtain ⟨hio, hC⟩ := ramData_iota_C (O := O) (k + 1) fs exp η o e E hr
  rw [hC]
  rw [hfsS] at hnbS ⊢
  have hsep := sPoly_separable M hE F S
  have hEK : (E : K) ≠ 0 := Nat.cast_ne_zero.2 hE.ne'
  cases exp
  · refine ramResAlg_core hE S hsp hinv hnb false η hD hw
      (algebraMap K[X] (RatFunc K) (C (M.sem η / E)) /
        algebraMap K[X] (RatFunc K) (X ^ (E - 1))) hsep ?_ ?_ ?_ ?_ hnbS
    · rw [tp_ramM, tp_ramW]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hX : algebraMap K[X] (RatFunc K) (X ^ (E - 1)) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2
          (pow_ne_zero _ X_ne_zero)
      field_simp
    · rw [tp_ktW]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact emb_hg_prim hEK _
    · rw [tp_ramW]; simp
    · rw [tp_ramW]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact prim_cmp hsep _
  · refine ramResAlg_core hE S hsp hinv hnb true η hD hw
      (algebraMap K[X] (RatFunc K) (C (M.sem η / E) * X)) hsep ?_ ?_ ?_ ?_ hnbS
    · rw [tp_ramM, tp_ramW]
      simp only [↓reduceIte, map_one, one_mul]
    · rw [tp_ktW]
      simp only [↓reduceIte]
      exact emb_hg_exp hE hEK _
    · rw [tp_ramW]
      simp only [↓reduceIte]
      exact (natDegree_mul_le).trans (by simp)
    · rw [tp_ramW]
      simp only [↓reduceIte, sub_self, map_zero]
      exact zero_mem (oInf K (SB K k E (rsem M fs)))

end Red

lemma pos_of_mem_eCands {n E : ℕ} (h : E ∈ eCands n) : 0 < E := by
  unfold eCands at h
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

section Field

variable {L : Type u} [Field L] [Differential L] [Algebra K[X] L]
  [FaithfulSMul K[X] L] [Algebra K L] [IsScalarTower K K[X] L]
  {θ : L} {k : ℕ} {fs : Row (GFrac β)}
  {F : Type*} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L] [FiniteDimensional F L]
  [NoZeroSMulDivisors K[X] L]

/-- **`xOracle_spec` without `hSsem` and `hab`**: the semantics of the `s`-curve (`ramSem_spec`)
and the Abhyankar property (`abhyankar`) are proved; only `hcurve` remains. -/
theorem xOracle_spec_s (expx : Bool) (ηx : β)
    (mkR : ℕ → Row β → Ord β → List ℤ → β → List (List β) → List (List β) × List (List β))
    (exp : Bool) (η : GFrac β) {o : Ord (GFrac β)} {e : List ℤ}
    (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    (hnb : normBasis O (k + 1) fs = some (o, e))
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
      algebraMap K[X] L (implicitDeriv (tp (ktW O exp η)) p))
    (hw : (tp (ktW O exp η)).natDegree ≤ 1)
    (hcurve : CurveSpec (K := K) Pi M (k + 1) expx ηx mkR) :
    OSpec M (k + 1) (xOracle (k + 1) Pi O exp η expx ηx mkR fs o e)
      (fun i l ↦ M.sem (((resDeriv O (k + 1) fs (ktW O exp η) o e).getD i []).getD l O.zero)) :=
  xOracle_spec Pi M expx ηx mkR exp η S hsp hinv hnb hD hw hcurve
    (fun hk ↦ abhyankar M F S hk o e exp η)
    fun _ hE _ hr _ ↦ ramSem_spec (pos_of_mem_eCands hE) S hsp hinv hnb exp η hD hw hr

end Field

end VerifiedRisch.R2
