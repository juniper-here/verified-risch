import VerifiedRisch.R2ElSpec

/-!
# Derivatives of elements, proved (milestone 2)

`L` is a differential field and `K[t] → L` respects derivations, `t′ = w`
(`hD`: `(p)′ = implicitDeriv w p`). Then `ev_deriv`:
`(Σ cⱼ θʲ)′ = Σ cⱼ′ θʲ + (Σ (j+1) c_{j+1} θʲ) θ′`,
and `elDeriv_spec`: given an element denoting `θ′`, `elDeriv` differentiates.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Differential

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Differential L] (θ : L)
  (k : ℕ) (w : GPoly α)
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
    algebraMap K[X] L (Differential.implicitDeriv (toPoly M w) p))

variable (O) in
/-- The coefficients of `∂/∂θ`. -/
abbrev rowY (r : Row α) : Row α :=
  mkRow (k + 1) fun j ↦ GPoly.smul O (O.natCast (j + 1)) (ent (j + 1) r)

lemma rsem_rowY (r : Row α) (j : ℕ) :
    rsem M (rowY O k r) j = if j < k + 1 then ((j + 1 : ℕ) : K[X]) * rsem M r (j + 1) else 0 := by
  simp only [rsem]
  split_ifs with hj
  · rw [ent_mkRow _ _ hj, toPoly_smul, M.sem_natCast]; simp
  · rw [ent, List.getD_eq_default _ _ (by simp [mkRow]; omega)]; simp

lemma rowY_supp (r : Row α) : rsem M (rowY O k r) ∈ supp (k + 1) := fun j hj ↦ by
  rw [rsem_rowY]; simp; omega

lemma rsem_map_derivT (r : Row α) (j : ℕ) : rsem M (r.map (GPoly.derivT O w)) j =
    Differential.implicitDeriv (toPoly M w) (rsem M r j) := by
  rw [rsem_map M _ (by simp [toPoly_derivT]) r j, toPoly_derivT]; rfl

lemma map_derivT_supp (r : Row α) (hr : rsem M r ∈ supp (k + 1)) :
    rsem M (r.map (GPoly.derivT O w)) ∈ supp (k + 1) := fun j hj ↦ by
  rw [rsem_map_derivT, hr j hj]; simp

include hD in
/-- **The derivative of a numerator.** -/
lemma ev_deriv (r : Row α) (hr : rsem M r ∈ supp (k + 1)) :
    (ev M θ (k + 1) r)′ = ev M θ (k + 1) (r.map (GPoly.derivT O w)) +
      ev M θ (k + 1) (rowY O k r) * θ′ := by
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
  simp only [ev, map_sum, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    hD, rsem_map_derivT, Finset.sum_add_distrib, Finset.sum_mul]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [← Finset.sum_mul, ← hA, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

omit [FaithfulSMul K[X] L] [NzUnit K L] in
/-- The derivative of the inverse of a unit. -/
lemma deriv_ringInverse {R : Type*} [CommRing R] [Differential R] {u : R} (hu : IsUnit u) :
    (Ring.inverse u)′ = -(Ring.inverse u ^ 2 * u′) := by
  have h1 := Ring.mul_inverse_cancel u hu
  have h2 : Ring.inverse u * u′ + u * (Ring.inverse u)′ = 0 := by
    have := congrArg Differential.deriv h1
    simp only [Derivation.leibniz, smul_eq_mul, map_one] at this
    rw [add_comm]; simpa using this
  linear_combination (Ring.inverse u) * h2 - ((Ring.inverse u)′) * h1

lemma one_ok (r : Row α) (hr : rsem M r ∈ supp (k + 1)) :
    ElOk M k (([O.one], r) : El α) ∧ esem M θ k (([O.one], r) : El α) = ev M θ (k + 1) r := by
  have h1 : toPoly M [O.one] = 1 := by simp [M.sem_one]
  exact ⟨⟨by rw [h1]; exact one_ne_zero, hr⟩, by rw [esem, h1, map_one, Ring.inverse_one, mul_one]⟩

variable (fs : Row α) (hfs : rsem M fs ∈ supp (k + 1))
  (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * θ ^ j)

include hD hfs hθ in
/-- **`elDeriv` differentiates**, given an element that denotes `θ′`. -/
theorem elDeriv_spec (thp a : El α) (ht : ElOk M k thp) (hθ' : esem M θ k thp = θ′)
    (ha : ElOk M k a) :
    ElOk M k (elDeriv O (k + 1) fs w thp a) ∧
      esem M θ k (elDeriv O (k + 1) fs w thp a) = (esem M θ k a)′ := by
  obtain ⟨d1, d2⟩ := one_ok M θ k _ (map_derivT_supp M k w a.2 ha.2)
  obtain ⟨y1, y2⟩ := one_ok M θ k _ (rowY_supp M k a.2)
  obtain ⟨m1, m2⟩ := elMul_spec M θ k fs hfs hθ _ _ y1 ht
  obtain ⟨n1, n2⟩ := elAdd_spec M θ k _ _ d1 m1
  set num := elAdd O ([O.one], a.2.map (GPoly.derivT O w))
    (elMul O (k + 1) fs ([O.one], rowY O k a.2) thp) with hnumdef
  have hnum : esem M θ k num = (ev M θ (k + 1) a.2)′ := by
    rw [n2, m2, d2, y2, hθ', ev_deriv M θ k w hD a.2 ha.2]
  have hP1 : ElOk M k (GPoly.mul O num.1 a.1, num.2) :=
    ⟨by simpa using mul_ne_zero n1.1 ha.1, n1.2⟩
  have hP2 : ElOk M k (GPoly.mul O a.1 a.1, rNeg O (rSmul O (GPoly.derivT O w a.1) a.2)) := by
    refine ⟨by simpa using mul_ne_zero ha.1 ha.1, ?_⟩
    show rsem M (rNeg O (rSmul O (GPoly.derivT O w a.1) a.2)) ∈ _
    rw [rsem_rNeg, rsem_rSmul]; exact neg_mem (Submodule.smul_mem _ _ ha.2)
  obtain ⟨r1, r2⟩ := elAdd_spec M θ k _ _ hP1 hP2
  refine ⟨r1, ?_⟩
  show esem M θ k (elAdd O (GPoly.mul O num.1 a.1, num.2)
    (GPoly.mul O a.1 a.1, rNeg O (rSmul O (GPoly.derivT O w a.1) a.2))) = _
  rw [r2]
  have hH := NzUnit.isUnit_algebraMap (K := K) (L := L) ha.1
  have hM1 := NzUnit.isUnit_algebraMap (K := K) (L := L) n1.1
  have hDH : algebraMap K[X] L (toPoly M (GPoly.derivT O w a.1)) =
      (algebraMap K[X] L (toPoly M a.1))′ := by rw [toPoly_derivT, hD]
  rw [esem, esem, esem, ev_rNeg, ev_rSmul, hDH]
  simp only [toPoly_mul, map_mul, Ring.mul_inverse_rev]
  rw [esem] at hnum
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_ringInverse hH, ← hnum]
  ring
