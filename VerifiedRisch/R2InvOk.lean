import VerifiedRisch.R2CheckSpec
import VerifiedRisch.R2ToW
import VerifiedRisch.R2NormSemP

/-!
# The inverse check passes for a unit (milestone H4)

`invOk_of_isUnit`: if `a` is an element of `K(t)[θ]` whose value is a unit of `L`, the checked
inverse `elInv a` is an inverse and `invOk` holds. The determinant of the matrix of the
multiplication by `a` (rows `θⁱ a`) is not zero as `a` is a unit and the powers of `θ` are
independent; `elInv` is a row of the adjugate over that determinant.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
  {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  {θ : L} {k : ℕ} {fs : Row α}

lemma rsem_eRow (i j : ℕ) :
    rsem M (eRow O (k + 1) i) j = if j < k + 1 ∧ j = i then 1 else 0 := by
  rw [eRow, rsem_mkRow]
  by_cases hj : j < k + 1
  · by_cases hji : j = i
    · simp [hji, M.sem_one]
    · simp [hj, hji]
  · simp [hj]

lemma horner_eRow (i : ℕ) (hi : i < k + 1) : horner M θ (eRow O (k + 1) i) = θ ^ i := by
  have hs : rsem M (eRow O (k + 1) i) ∈ supp (k + 1) := fun j hj ↦ by
    rw [rsem_eRow]; simp; omega
  rw [horner_eq_ev M θ _ hs, ev_eq_evF]
  simp only [rsem_eRow]
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hj; simp [hj]
  · simp [hi]

section Mult

variable (S : Setup M θ k fs) (c : Row α) (hc : rsem M c ∈ supp (k + 1))
  (hu : IsUnit (ev M θ (k + 1) c))

/-- The rows `θⁱ c(θ)` of the multiplication by `c(θ)`, as `elInv` builds them. -/
abbrev mulRows (O : COps α) (n : ℕ) (fs : Row α) (c : Row α) : List (Row α) :=
  (List.range n).map fun i ↦ pmul O n fs (eRow O n i) c

include S hc in
lemma mulRows_spec (i : ℕ) (hi : i < k + 1) :
    rsem M ((mulRows O (k + 1) fs c).getD i []) ∈ supp (k + 1) ∧
      ev M θ (k + 1) ((mulRows O (k + 1) fs c).getD i []) = θ ^ i * ev M θ (k + 1) c := by
  rw [getD_map_range _ _ _ hi]
  obtain ⟨h1, h2⟩ := pmul_spec M k fs S.hfs S.hθ (eRow O (k + 1) i) c hc
  exact ⟨h1, by rw [h2, horner_eRow M i hi]⟩

include S hc hu in
lemma det_mulRows_ne_zero :
    (matOf M (k + 1) (mulRows O (k + 1) fs c)).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hsum : ∀ l : Fin (k + 1), ∑ i : Fin (k + 1),
      v i * rsem M ((mulRows O (k + 1) fs c).getD i []) l = 0 := fun l ↦ by
    have := congrFun hv l
    simpa [Matrix.vecMul, dotProduct, matOf] using this
  have hev : ∑ i : Fin (k + 1), algebraMap K[X] L (v i) * ev M θ (k + 1)
      ((mulRows O (k + 1) fs c).getD i []) = 0 := by
    have e1 : ∀ i : Fin (k + 1), ev M θ (k + 1) ((mulRows O (k + 1) fs c).getD i []) =
        ∑ l ∈ Finset.range (k + 1), algebraMap K[X] L
          (rsem M ((mulRows O (k + 1) fs c).getD i []) l) * θ ^ l := fun i ↦ rfl
    simp only [e1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have h := hsum ⟨l, Finset.mem_range.1 hl⟩
    calc _ = algebraMap K[X] L (∑ i : Fin (k + 1),
          v i * rsem M ((mulRows O (k + 1) fs c).getD i []) l) * θ ^ l := by
          rw [map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; ring
      _ = 0 := by rw [h, map_zero, zero_mul]
  have h2 : (∑ i : Fin (k + 1), algebraMap K[X] L (v i) * θ ^ (i : ℕ)) *
      ev M θ (k + 1) c = 0 := by
    rw [← hev, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(mulRows_spec M S c hc i i.2).2]; ring
  have h3 := hu.mul_left_eq_zero.1 h2
  exact hv0 (funext (Fintype.linearIndependent_iff.1 S.hli v (by
    simpa [Algebra.smul_def] using h3)))

lemma elInv_snd (a : El α) :
    (elInv O (k + 1) fs a).2 =
      rSmul O a.1 ((adjL O (k + 1) (mulRows O (k + 1) fs a.2)).getD 0 []) := by
  rw [elInv, adjL, getD_map_range _ _ _ (by omega : 0 < k + 1)]
  show rSmul O a.1 _ = rSmul O a.1 _
  congr 1
  refine congrArg (mkRow (k + 1)) (funext fun j ↦ ?_)
  have h : ∀ l : Row α, l.eraseIdx 0 = l.drop 1 := fun l ↦ by cases l <;> simp
  simp only [Nat.zero_add, h]

include S hc hu in
lemma ev_adj_mul :
    ev M θ (k + 1) ((adjL O (k + 1) (mulRows O (k + 1) fs c)).getD 0 []) * ev M θ (k + 1) c =
      algebraMap K[X] L (matOf M (k + 1) (mulRows O (k + 1) fs c)).det := by
  classical
  set Mr := mulRows O (k + 1) fs c
  set A := matOf M (k + 1) Mr
  have h1 : ∀ (l : ℕ) (hl : l < k + 1), rsem M ((adjL O (k + 1) Mr).getD 0 []) l =
      A.adjugate 0 ⟨l, hl⟩ := fun l hl ↦ rsem_adjL M k Mr 0 ⟨l, hl⟩
  have e1 : ∀ j : Fin (k + 1), ev M θ (k + 1) (Mr.getD j []) =
      ∑ l ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M (Mr.getD j []) l) * θ ^ l :=
    fun j ↦ rfl
  have hs : ev M θ (k + 1) ((adjL O (k + 1) Mr).getD 0 []) * ev M θ (k + 1) c =
      ∑ j : Fin (k + 1), algebraMap K[X] L (A.adjugate 0 j) * ev M θ (k + 1) (Mr.getD j []) := by
    rw [ev_eq_evF, Finset.sum_mul, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := (mulRows_spec M S c hc j j.2).2
    rw [this, ← h1 j j.2]
    ring
  rw [hs]
  simp only [e1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_range]
  have key : ∀ y : Fin (k + 1), ∑ x : Fin (k + 1), algebraMap K[X] L (A.adjugate 0 x) *
      (algebraMap K[X] L (rsem M (Mr.getD ↑x []) y) * θ ^ (y : ℕ)) =
      algebraMap K[X] L ((A.adjugate * A) 0 y) * θ ^ (y : ℕ) := fun y ↦ by
    simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, A, matOf, Matrix.of_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  simp only [key, Matrix.adjugate_mul]
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · simp
  · intro y _ hy
    simp [Matrix.smul_apply, Matrix.one_apply, Ne.symm hy]
  · simp

end Mult

/-- A zero value with independent powers of `θ` has zero coordinates, so `elIsZero` holds. -/
lemma elIsZero_of_esem (S : Setup M θ k fs) (q : El α) (hq : ElOk M k q) (h : esem M θ k q = 0) :
    elIsZero O q = true := by
  have hu := NzUnit.isUnit_algebraMap (K := K) (L := L) hq.1
  have h1 : ev M θ (k + 1) q.2 = 0 := by
    have := congrArg (· * algebraMap K[X] L (toPoly M q.1)) h
    simpa [esem, mul_assoc, Ring.inverse_mul_cancel _ hu] using this
  have h2 : rsem M q.2 = 0 := S.evF_eq_zero hq.2 h1
  simp only [elIsZero, List.all_eq_true]
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
  rw [GPoly.isZero_iff M]
  have := congrFun h2 j
  simpa [rsem, ent, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using this

/-- **The inverse check passes for a unit.** -/
theorem invOk_of_isUnit (S : Setup M θ k fs) (a : El α) (ha : ElOk M k a)
    (hu : IsUnit (ev M θ (k + 1) a.2)) : invOk O (k + 1) fs a = true := by
  set Mr := mulRows O (k + 1) fs a.2
  have hdet := det_mulRows_ne_zero M S a.2 ha.2 hu
  have hd : toPoly M (elInv O (k + 1) fs a).1 ≠ 0 := by
    show toPoly M (detL O (k + 1) Mr) ≠ 0
    rw [toPoly_detL]; exact hdet
  have hv : ElOk M k (elInv O (k + 1) fs a) := by
    refine ⟨hd, ?_⟩
    show rsem M (elInv O (k + 1) fs a).2 ∈ _
    rw [elInv_snd, rsem_rSmul]
    refine Submodule.smul_mem _ _ ?_
    rw [adjL, getD_map_range _ _ _ (by omega : 0 < k + 1)]
    exact mkRow_supp M k _
  have hprod : esem M θ k a * esem M θ k (elInv O (k + 1) fs a) = 1 := by
    have h1 := ev_adj_mul M S a.2 ha.2 hu
    have hdu := NzUnit.isUnit_algebraMap (K := K) (L := L) hd
    have hau := NzUnit.isUnit_algebraMap (K := K) (L := L) ha.1
    have hdd : toPoly M (elInv O (k + 1) fs a).1 = (matOf M (k + 1) Mr).det := by
      show toPoly M (detL O (k + 1) Mr) = _
      rw [toPoly_detL]
    rw [esem, esem, elInv_snd, ev_rSmul, hdd]
    rw [hdd] at hdu
    have e1 := Ring.mul_inverse_cancel _ hdu
    have e2 := Ring.mul_inverse_cancel _ hau
    linear_combination (Ring.inverse (algebraMap K[X] L (matOf M (k + 1) Mr).det) *
      (algebraMap K[X] L (toPoly M a.1) * Ring.inverse (algebraMap K[X] L (toPoly M a.1)))) * h1 +
      (Ring.inverse (algebraMap K[X] L (matOf M (k + 1) Mr).det) *
        algebraMap K[X] L (matOf M (k + 1) Mr).det) * e2 + e1
  obtain ⟨m1, m2⟩ := elMul_spec M θ k fs S.hfs S.hθ _ _ ha hv
  obtain ⟨p1, p2⟩ := elPoly_spec M θ k (O := O) [O.one]
  obtain ⟨g1, g2⟩ := elNeg_spec M θ k _ p1
  obtain ⟨s1, s2⟩ := elAdd_spec M θ k _ _ m1 g1
  simp only [invOk, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨?_, elIsZero_of_esem M S _ s1 ?_⟩
  · by_contra hz
    exact hd ((GPoly.isZero_iff M _).1 (by simpa using hz))
  · rw [s2, m2, g2, p2, hprod]
    simp [M.sem_one]

end VerifiedRisch.R2
