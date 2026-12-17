import VerifiedRisch.R2Deriv
import VerifiedRisch.R2Pow
import VerifiedRisch.R2IdealSpec

/-!
# Elements `(1/h) Σ cⱼ θʲ` and their arithmetic, proved (milestone 2)

`esem a = (Σ_{j ≤ k} cⱼ θʲ) / h` in a field `L` holding a root `θ` of the monic
`F = θ^(k+1) + f_k θ^k + ⋯ + f₀` (`f_j ∈ K[t]`). `ElOk a`: the denominator is not zero and the
numerator is reduced (no `θʲ` with `j > k`). Then `elNorm` keeps the value (`elNorm_spec`), and
`elMul`, `elAdd`, `elNeg`, `elPoly` compute what their names say; `elIsZero` is a sound zero test.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

/-- The gcd that `elNorm` folds divides the start and every entry. -/
lemma foldl_gcd_dvd (l : Row α) (g : GPoly α) :
    toPoly M (l.foldl (fun g p ↦ GPoly.gcd O g p) g) ∣ toPoly M g ∧
      ∀ p ∈ l, toPoly M (l.foldl (fun g p ↦ GPoly.gcd O g p) g) ∣ toPoly M p := by
  induction l generalizing g with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (GPoly.gcd O g p)
    have hg := GPoly.egcd_dvd M g p
    rw [← GPoly.toPoly_gcd] at hg
    refine ⟨h1.trans hg.1, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h1.trans hg.2
    · exact h2 q hq

lemma dvd_rsem {g : K[X]} {r : Row α} (h : ∀ p ∈ r, g ∣ toPoly M p) (j : ℕ) : g ∣ rsem M r j := by
  simp only [rsem, ent]
  rcases lt_or_ge j r.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]; exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ hj]; simp

lemma rsem_map (φ : GPoly α → GPoly α) (h0 : toPoly M (φ []) = 0) (r : Row α) (j : ℕ) :
    rsem M (r.map φ) j = toPoly M (φ (ent j r)) := by
  simp only [rsem, ent]
  rcases lt_or_ge j r.length with hj | hj
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ hj, h0]; simp

variable {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L] (θ : L)
  (k : ℕ)

omit [FaithfulSMul K[X] L] [NzUnit K L] in
/-- Cross-multiplying quotients by units. -/
lemma mul_inverse_eq_iff {R : Type*} [CommRing R] {a b u v : R} (hu : IsUnit u) (hv : IsUnit v) :
    a * Ring.inverse u = b * Ring.inverse v ↔ a * v = b * u := by
  have hu1 := Ring.mul_inverse_cancel u hu
  have hv1 := Ring.mul_inverse_cancel v hv
  constructor
  · intro h
    linear_combination (u * v) * h - (a * v) * hu1 + (b * u) * hv1
  · intro h
    linear_combination (Ring.inverse u * Ring.inverse v) * h - (a * Ring.inverse u) * hv1 +
      (b * Ring.inverse v) * hu1

/-- **The element an `El` denotes**: `(Σ_{j ≤ k} cⱼ θʲ) / h`. -/
noncomputable def esem (a : El α) : L :=
  ev M θ (k + 1) a.2 * Ring.inverse (algebraMap K[X] L (toPoly M a.1))

omit [FaithfulSMul K[X] L] [NzUnit K L] in
/-- Over a field `esem` is the quotient. -/
lemma esem_eq_div {L : Type*} [Field L] [Algebra K[X] L] (θ : L) (k : ℕ) (a : El α) :
    esem M θ k a = ev M θ (k + 1) a.2 / algebraMap K[X] L (toPoly M a.1) := by
  rw [esem, Ring.inverse_eq_inv', div_eq_mul_inv]

/-- A nonzero denominator and a reduced numerator. -/
def ElOk (a : El α) : Prop := toPoly M a.1 ≠ 0 ∧ rsem M a.2 ∈ supp (k + 1)

lemma alg_ne_zero {p : K[X]} (hp : p ≠ 0) : algebraMap K[X] L p ≠ 0 :=
  (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).mpr hp

/-- Multiplying every coordinate by `c` multiplies the value by `c`. -/
lemma ev_mul_of (n : ℕ) {r s : Row α} {c d : K[X]} (h : ∀ j, rsem M r j * c = d * rsem M s j) :
    ev M θ n r * algebraMap K[X] L c = algebraMap K[X] L d * ev M θ n s := by
  simp only [ev, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show algebraMap K[X] L (rsem M r j) * θ ^ j * algebraMap K[X] L c =
    algebraMap K[X] L (rsem M r j * c) * θ ^ j by rw [map_mul]; ring, h j, map_mul]
  ring

/-- **`elNorm` keeps the value.** -/
theorem elNorm_spec (a : El α) (ha : ElOk M k a) :
    ElOk M k (elNorm O a) ∧ esem M θ k (elNorm O a) = esem M θ k a := by
  obtain ⟨hh, hs⟩ := ha
  obtain ⟨hg1, hg2⟩ := foldl_gcd_dvd M a.2 a.1
  set g := a.2.foldl (fun g p ↦ GPoly.gcd O g p) a.1 with hg
  have hg0 : toPoly M g ≠ 0 := fun h0 ↦ hh (by simpa [h0] using hg1)
  have hdiv := div_mul_of_dvd M a.1 g hg0 hg1
  set h := GPoly.trim O (GPoly.div O a.1 g) with hhdef
  have hh0 : toPoly M h ≠ 0 := by
    rw [hhdef, toPoly_trim]; intro h0; exact hh (by rw [hdiv]; simp [GPoly.div] at h0 ⊢; simp [h0])
  have htt : GPoly.trim O h = h := by rw [hhdef, trim_trim]
  have htr : GPoly.trim O h ≠ [] := fun h0 ↦ hh0 ((trim_eq_nil_iff M h).mp h0)
  have hne : h ≠ [] := by rwa [htt] at htr
  have hlead := (natDegree_toPoly_of_trim_ne_nil M htr).2.2
  rw [htt] at hlead
  have hl : h.getLastD O.one = lead O h := by
    rw [lead, List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
      List.getLast?_eq_some_getLast hne]
    rfl
  set l := O.inv (h.getLastD O.one) with hldef
  have hl0 : M.sem l ≠ 0 := by rw [hldef, M.sem_inv, hl]; exact inv_ne_zero hlead
  set φ : GPoly α → GPoly α := fun p ↦ GPoly.trim O (GPoly.smul O l (GPoly.div O p g)) with hφ
  have hφ1 : ∀ p, toPoly M g ∣ toPoly M p →
      toPoly M (φ p) * toPoly M g = C (M.sem l) * toPoly M p := by
    intro p hp
    rw [hφ]; simp only [toPoly_trim, toPoly_smul]
    rw [div_mul_of_dvd M p g hg0 hp]; simp [GPoly.div]; ring
  have hφ0 : toPoly M (φ []) = 0 := by
    have := hφ1 [] (by simp)
    simpa [hg0] using this
  have hE : ∀ j, rsem M ((elNorm O a).2) j * toPoly M g = C (M.sem l) * rsem M a.2 j := by
    intro j
    have : (elNorm O a).2 = a.2.map φ := rfl
    rw [this, rsem_map M φ hφ0]
    exact hφ1 _ (dvd_rsem M hg2 j)
  have hD : toPoly M (elNorm O a).1 = C (M.sem l) * toPoly M h := by
    show toPoly M (GPoly.smul O l h) = _; simp
  have hCl : (C (M.sem l) : K[X]) ≠ 0 := by simpa using hl0
  refine ⟨⟨by rw [hD]; exact mul_ne_zero hCl hh0, fun j hj ↦ ?_⟩, ?_⟩
  · have := hE j
    rw [hs j hj, mul_zero, mul_eq_zero] at this
    exact this.resolve_right hg0
  · have hG := alg_ne_zero (L := L) hg0
    have hnum := ev_mul_of M θ (k + 1) hE
    have hA : toPoly M a.1 = toPoly M h * toPoly M g := by
      rw [hdiv, hhdef, toPoly_trim]; rfl
    have hden0 := alg_ne_zero (L := L) (by rw [hD]; exact mul_ne_zero hCl hh0 :
      toPoly M (elNorm O a).1 ≠ 0)
    have hCl' := alg_ne_zero (L := L) hCl
    have hU1 : IsUnit (algebraMap K[X] L (toPoly M (elNorm O a).1)) :=
      NzUnit.isUnit_algebraMap (by rw [hD]; exact mul_ne_zero hCl hh0)
    rw [esem, esem, mul_inverse_eq_iff hU1 (NzUnit.isUnit_algebraMap hh), hD, hA, map_mul, map_mul]
    linear_combination (algebraMap K[X] L (toPoly M h)) * hnum

lemma ev_map_trim (n : ℕ) (r : Row α) : ev M θ n (r.map (GPoly.trim O)) = ev M θ n r := by
  simp only [ev, rsem_map_trim]

/-- `elNeg` negates. -/
theorem elNeg_spec (a : El α) (ha : ElOk M k a) :
    ElOk M k (elNeg O a) ∧ esem M θ k (elNeg O a) = -esem M θ k a := by
  refine ⟨⟨ha.1, ?_⟩, ?_⟩
  · show rsem M (rNeg O a.2) ∈ _; rw [rsem_rNeg]; exact neg_mem ha.2
  · simp only [esem, elNeg, ev_rNeg, neg_mul]

/-- `elAdd` adds. -/
theorem elAdd_spec (a b : El α) (ha : ElOk M k a) (hb : ElOk M k b) :
    ElOk M k (elAdd O a b) ∧ esem M θ k (elAdd O a b) = esem M θ k a + esem M θ k b := by
  have hok : ElOk M k (GPoly.mul O a.1 b.1,
      (rAdd O (rSmul O b.1 a.2) (rSmul O a.1 b.2)).map (GPoly.trim O)) := by
    refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
    show rsem M ((rAdd O (rSmul O b.1 a.2) (rSmul O a.1 b.2)).map (GPoly.trim O)) ∈ _
    rw [rsem_map_trim, rsem_rAdd, rsem_rSmul, rsem_rSmul]
    exact add_mem (Submodule.smul_mem _ _ ha.2) (Submodule.smul_mem _ _ hb.2)
  obtain ⟨n1, n2⟩ := elNorm_spec M θ k _ hok
  refine ⟨n1, ?_⟩
  rw [elAdd, n2, esem, esem, esem, ev_map_trim, ev_rAdd, ev_rSmul, ev_rSmul]
  have hA := NzUnit.isUnit_algebraMap (K := K) (L := L) ha.1
  have hB := NzUnit.isUnit_algebraMap (K := K) (L := L) hb.1
  simp only [toPoly_mul, map_mul, Ring.mul_inverse_rev]
  have hA1 := Ring.mul_inverse_cancel _ hA
  have hB1 := Ring.mul_inverse_cancel _ hB
  linear_combination (ev M θ (k + 1) a.2 * Ring.inverse (algebraMap K[X] L (toPoly M a.1))) * hB1 +
    (ev M θ (k + 1) b.2 * Ring.inverse (algebraMap K[X] L (toPoly M b.1))) * hA1

/-- `elPoly p` is `p`. -/
theorem elPoly_spec (p : GPoly α) :
    ElOk M k (elPoly O (k + 1) p) ∧
      esem M θ k (elPoly O (k + 1) p) = algebraMap K[X] L (toPoly M p) := by
  have hr : ∀ j, rsem M (elPoly O (k + 1) p).2 j = if j = 0 then toPoly M p else 0 := by
    intro j
    simp only [elPoly, rsem]
    rcases lt_or_ge j (k + 1) with hj | hj
    · rw [ent_mkRow _ _ hj]; split_ifs <;> simp
    · rw [ent, List.getD_eq_default _ _ (by simp [mkRow]; omega)]
      simp; omega
  have h1 : toPoly M (elPoly O (k + 1) p).1 = 1 := by simp [elPoly, M.sem_one]
  refine ⟨⟨by rw [h1]; exact one_ne_zero, fun j hj ↦ by rw [hr]; simp; omega⟩, ?_⟩
  rw [esem, h1, map_one, Ring.inverse_one, mul_one, ev, Finset.sum_eq_single 0]
  · simp [hr]
  · intro j _ hj; simp [hr, hj]
  · simp

/-- `elIsZero` is a sound zero test. -/
theorem elIsZero_spec (a : El α) (h : elIsZero O a = true) : esem M θ k a = 0 := by
  have hz : ∀ j, rsem M a.2 j = 0 := by
    intro j
    simp only [rsem, ent]
    rcases lt_or_ge j a.2.length with hj | hj
    · rw [List.getD_eq_getElem _ _ hj]
      exact (GPoly.isZero_iff M _).mp (List.all_eq_true.mp h _ (List.getElem_mem hj))
    · rw [List.getD_eq_default _ _ hj]; simp
  simp [esem, ev, hz]

variable (fs : Row α) (hfs : rsem M fs ∈ supp (k + 1))
  (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * θ ^ j)
include hfs hθ

/-- `elMul` multiplies. -/
theorem elMul_spec (a b : El α) (ha : ElOk M k a) (hb : ElOk M k b) :
    ElOk M k (elMul O (k + 1) fs a b) ∧
      esem M θ k (elMul O (k + 1) fs a b) = esem M θ k a * esem M θ k b := by
  obtain ⟨h1, h2⟩ := pmul_spec M k fs hfs hθ a.2 b.2 hb.2
  have hok : ElOk M k (GPoly.mul O a.1 b.1, pmul O (k + 1) fs a.2 b.2) :=
    ⟨by simpa using mul_ne_zero ha.1 hb.1, h1⟩
  obtain ⟨n1, n2⟩ := elNorm_spec M θ k _ hok
  refine ⟨n1, ?_⟩
  rw [elMul, n2, esem, esem, esem, h2, horner_eq_ev M θ a.2 ha.2]
  simp only [toPoly_mul, map_mul, Ring.mul_inverse_rev]
  ring

end VerifiedRisch.R2
