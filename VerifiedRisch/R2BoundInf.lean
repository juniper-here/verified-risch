import VerifiedRisch.SeidInf3
import VerifiedRisch.Spec

/-!
# Infinity as a place over `z = 1/t`

`deriv_atInf_exp`: at an exponential level `t′ = η t`, `z = 1/t` is exponential again,
`z′ = −η z`, so the bound at the place over `t` applies at infinity. `val_le_one_of_intInf` and
`intInf_of_val`: integral at infinity is integral at every place over `z` (`AtZ`).
`logDerivRelSpec_neg`: a relation with `η` is one with `−η`.
-/

open Polynomial Differential IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch


variable {K : Type*} [Field K] [Differential K] [CharZero K]

lemma isLogDerivRel_neg {f η : K} {n : ℤ} {cs : List ℚ} {v : K}
    (h : IsLogDerivRel f [η] n cs v) : IsLogDerivRel f [-η] n (cs.map Neg.neg) v := by
  obtain ⟨hn, hl, hv, he⟩ := h
  refine ⟨hn, by simpa using hl, hv, ?_⟩
  rw [he]
  match cs, hl with
  | [c], _ => simp [combo]

/-- `n f = v′/v + c η` is `n f = v′/v + (−c)(−η)`. -/
lemma logDerivRelSpec_neg {f η : K} {res : Option (ℤ × List ℚ × K)}
    (h : LogDerivRelSpec f [η] res) :
    LogDerivRelSpec f [-η] (res.map fun x ↦ (x.1, x.2.1.map Neg.neg, x.2.2)) := by
  rcases res with _ | ⟨n, cs, v⟩
  · intro n cs v hr
    have := isLogDerivRel_neg hr
    simp only [neg_neg] at this
    exact h n _ v (by simpa using this)
  · exact isLogDerivRel_neg h


end VerifiedRisch

namespace VerifiedRisch.R2

section Deriv


variable {K : Type*} [Field K] [Differential K] {L : Type*} [Field L] [Algebra K[X] L]
  [Differential L] [FaithfulSMul K[X] L]

/-- **An exponential level seen from infinity**: `z = 1/t` has `z′ = −η z`. -/
lemma deriv_atInf_exp (η : K)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (C η * X) p))
    (p : K[X]) : (algebraMap K[X] (AtInf L) p)′ =
      algebraMap K[X] (AtInf L) (implicitDeriv (C (-η) * X) p) := by
  have hw : (C η * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h1 := zMap_deriv (C η * X) hD p
  have h2 := zInf_deriv (C η * X) hD hw
  simp only [coeff_C_mul, coeff_X_zero, coeff_X_one, mul_zero, mul_one, C_0, zero_mul,
    add_zero] at h2
  rw [algebraMap_atInf, algebraMap_atInf]
  show (zMap K L p)′ = zMap K L _
  rw [h1, h2]
  simp only [implicitDeriv, Derivation.coe_add, Pi.add_apply, Derivation.smul_apply,
    smul_eq_mul, map_add, map_mul, map_neg]
  rw [show (Derivation.restrictScalars ℤ derivative') p = derivative p from rfl]
  ring

end Deriv


variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [Field L]
  [Algebra K[X] L] [Differential L] [FaithfulSMul K[X] L]

local notation "BI" => integralClosure K[X] (AtInf L)
local notation "ιB" => algebraMap (integralClosure K[X] (AtInf L)) (AtInf L)

variable [IsDedekindDomain (integralClosure K[X] (AtInf L))]
  [IsFractionRing (integralClosure K[X] (AtInf L)) (AtInf L)]

/-- The places at infinity: those over `z = 1/t`. -/
def AtZ (v : HeightOneSpectrum BI) : Prop :=
  ∀ q : K[X], algebraMap K[X] BI q ∈ v.asIdeal ↔ X ∣ q

/-- **Integral at infinity is integral at every place over `z`.** -/
lemma val_le_one_of_intInf {x : L} (hx : IntInf K L x) (v : HeightOneSpectrum BI) (hv : AtZ v) :
    v.valuation (AtInf L) (toInf x) ≤ 1 := by
  obtain ⟨s, hs0, hsx⟩ := hx
  have hb : toInf (zMap K L s * x) ∈ BI := hsx
  have h1 : v.valuation (AtInf L) (ιB ⟨_, hb⟩) ≤ 1 := v.valuation_le_one (K := AtInf L) _
  have h2 : v.valuation (AtInf L) (algebraMap K[X] (AtInf L) s) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := AtInf L)).2 fun h ↦ hs0 (X_dvd_iff.1 ((hv s).1 h))
  have h3 : (ιB ⟨_, hb⟩ : AtInf L) = algebraMap K[X] (AtInf L) s * toInf x := rfl
  rwa [h3, Valuation.map_mul, h2, one_mul] at h1

/-- **Integral at every place over `z` is integral at infinity.** -/
lemma intInf_of_val [Module.Finite K[X] BI] {x : L}
    (hx : ∀ v : HeightOneSpectrum BI, AtZ v → v.valuation (AtInf L) (toInf x) ≤ 1) :
    IntInf K L x := by
  have hinj : Function.Injective (algebraMap K[X] BI) := fun p q h ↦
    zMap_injective (E := L) (congrArg ιB h)
  have hP : Ideal.span {(X : K[X])} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact X_ne_zero
  have : (Ideal.span {(X : K[X])}).IsPrime := (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  obtain ⟨s, hs, b, hb⟩ := Seid.exists_mul_mem_of_val (B := BI) (L := AtInf L) hinj
    (Ideal.span {X}) hP (toInf x) fun v hv ↦ hx v fun q ↦ by
      rw [← Ideal.mem_comap, hv, Ideal.mem_span_singleton]
  refine ⟨s, fun h ↦ hs (Ideal.mem_span_singleton.2 (X_dvd_iff.2 h)), ?_⟩
  have hb' : toInf (zMap K L s * x) = ιB b := hb
  rw [show zMap K L s * x = ιB b from hb']
  exact b.2

end VerifiedRisch.R2
