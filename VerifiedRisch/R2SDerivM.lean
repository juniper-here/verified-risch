import VerifiedRisch.R2ElDeriv
import VerifiedRisch.R2InfRam

/-!
# `elDerivM` differentiates (milestone S4b)

`elDerivM` computes `m a′` for a derivation `D` of `L`, given `m θ′` (`thp`) and `dP = m D` on
the coefficient polynomials (`hdP`). This is `elDeriv_spec` with the factor `m` (`mL`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Differential

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Differential L] (θ : L) (k : ℕ) (mL : L) (dP : GPoly α → GPoly α)
  (hdP : ∀ c : GPoly α, algebraMap K[X] L (toPoly M (dP c)) =
    mL * (algebraMap K[X] L (toPoly M c))′)

include hdP in
lemma toPoly_dP_zero {c : GPoly α} (hc : toPoly M c = 0) : toPoly M (dP c) = 0 := by
  have := hdP c
  rw [hc, map_zero] at this
  simp only [Derivation.map_zero, mul_zero] at this
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).1 this

include hdP in
lemma rsem_map_dP (r : Row α) (j : ℕ) :
    rsem M (r.map dP) j = toPoly M (dP (ent j r)) :=
  rsem_map M dP (toPoly_dP_zero M mL dP hdP (c := []) (by simp [toPoly_nil])) r j

include hdP in
lemma map_dP_supp (r : Row α) (hr : rsem M r ∈ supp (k + 1)) :
    rsem M (r.map dP) ∈ supp (k + 1) := fun j hj ↦ by
  rw [rsem_map_dP M mL dP hdP]
  exact toPoly_dP_zero M mL dP hdP (hr j hj)

include hdP in
/-- **The derivative of a numerator**, times `m`. -/
lemma ev_derivM (r : Row α) (hr : rsem M r ∈ supp (k + 1)) :
    mL * (ev M θ (k + 1) r)′ = ev M θ (k + 1) (r.map dP) +
      ev M θ (k + 1) (rowY O k r) * (mL * θ′) := by
  have hA : ∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M r j) * ((j : L) * θ ^ (j - 1)) =
      ∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M (rowY O k r) j) * θ ^ j := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ, rsem_rowY]
    simp only [show k < k + 1 by omega, ↓reduceIte]
    rw [hr (k + 1) le_rfl]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, map_zero, zero_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [rsem_rowY]
    simp only [show j < k + 1 by simp at hj; omega, ↓reduceIte]
    simp only [map_mul, map_natCast, Nat.add_sub_cancel]
    push_cast; ring
  have hB : ∀ j, algebraMap K[X] L (rsem M (r.map dP) j) =
      mL * (algebraMap K[X] L (rsem M r j))′ := fun j ↦ by
    rw [rsem_map_dP M mL dP hdP]; exact hdP _
  simp only [ev, map_sum, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    hB, Finset.sum_add_distrib, Finset.sum_mul]
  rw [← Finset.sum_mul, ← hA, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

variable (fs : Row α) (hfs : rsem M fs ∈ supp (k + 1))
  (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * θ ^ j)

include hdP hfs hθ in
/-- **`elDerivM` computes `m a′`**, given an element that denotes `m θ′`. -/
theorem elDerivM_spec (thp a : El α) (ht : ElOk M k thp) (hθ' : esem M θ k thp = mL * θ′)
    (ha : ElOk M k a) :
    ElOk M k (elDerivM O (k + 1) fs dP thp a) ∧
      esem M θ k (elDerivM O (k + 1) fs dP thp a) = mL * (esem M θ k a)′ := by
  obtain ⟨d1, d2⟩ := one_ok M θ k _ (map_dP_supp M k mL dP hdP a.2 ha.2)
  obtain ⟨y1, y2⟩ := one_ok M θ k _ (rowY_supp M k a.2)
  obtain ⟨m1, m2⟩ := elMul_spec M θ k fs hfs hθ _ _ y1 ht
  obtain ⟨n1, n2⟩ := elAdd_spec M θ k _ _ d1 m1
  set num := elAdd O ([O.one], a.2.map dP)
    (elMul O (k + 1) fs ([O.one], rowY O k a.2) thp) with hnumdef
  have hnum : esem M θ k num = mL * (ev M θ (k + 1) a.2)′ := by
    rw [n2, m2, d2, y2, hθ', ev_derivM M θ k mL dP hdP a.2 ha.2]
  have hP1 : ElOk M k (GPoly.mul O num.1 a.1, num.2) :=
    ⟨by simpa using mul_ne_zero n1.1 ha.1, n1.2⟩
  have hP2 : ElOk M k (GPoly.mul O a.1 a.1, rNeg O (rSmul O (dP a.1) a.2)) := by
    refine ⟨by simpa using mul_ne_zero ha.1 ha.1, ?_⟩
    show rsem M (rNeg O (rSmul O (dP a.1) a.2)) ∈ _
    rw [rsem_rNeg, rsem_rSmul]; exact neg_mem (Submodule.smul_mem _ _ ha.2)
  obtain ⟨r1, r2⟩ := elAdd_spec M θ k _ _ hP1 hP2
  refine ⟨r1, ?_⟩
  show esem M θ k (elAdd O (GPoly.mul O num.1 a.1, num.2)
    (GPoly.mul O a.1 a.1, rNeg O (rSmul O (dP a.1) a.2))) = _
  rw [r2]
  have hH := NzUnit.isUnit_algebraMap (K := K) (L := L) ha.1
  have hM1 := NzUnit.isUnit_algebraMap (K := K) (L := L) n1.1
  rw [esem, esem, esem, ev_rNeg, ev_rSmul, hdP]
  simp only [toPoly_mul, map_mul, Ring.mul_inverse_rev]
  rw [esem] at hnum
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_ringInverse hH]
  linear_combination (Ring.inverse (algebraMap K[X] L (toPoly M a.1))) * hnum

end VerifiedRisch.R2
