import VerifiedRisch.R2StepSpec

/-!
# Round 2: the next order (milestone 2, step 4b)

`step_eq_some_spec`: when `step` does not stop, the order `(p d, ech (U · N))` it returns is
good and spans exactly the multiplier ring of the radical of `pŌ`, so Round 2 may go on from it.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [CommRing L] [Algebra K[X] L] [NzUnit K L] {θ : L} {k : ℕ}
variable {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

include G in
lemma comb_supp (c : ℕ → K[X]) : comb M (k + 1) o.2 c ∈ supp (k + 1) := by
  rw [comb_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (rsem_getD_supp G i)

include G in
lemma coe_elt_eq (c : ℕ → K[X]) :
    (elt S G Ob hO c : L) = Ring.inverse (algebraMap K[X] L (toPoly M o.1)) * evF θ k (comb M (k +
        1) o.2 c) := by
  have hd' := algebraMap_isUnit (L := L) G.d0
  rw [coe_elt, comb_apply, ← d_mul_sum_wv o G.d0 c, ← mul_assoc, Ring.inverse_mul_cancel _ hd',
      one_mul]

lemma evF_single (i : ℕ) (hi : i < k + 1) (a : K[X]) :
    evF θ k (fun j ↦ if j = i then a else 0) = algebraMap K[X] L a * θ ^ i := by
  simp [evF, apply_ite (algebraMap K[X] L), ite_mul, hi]

variable (p : K[X]) [IsReduced (K[X] ⧸ Ideal.span {p})] [Algebra ℚ (K[X] ⧸ Ideal.span {p})]
  (hp : p ≠ 0) (pc : GPoly α) (hpc : toPoly M pc = p)
include S G hO hp hpc

/-- **The next order.** -/
theorem step_eq_some_spec (hθ : θ ∈ Ob) {o' : Ord α} (h : step O (k + 1) fs pc o = some o') :
    Good M k o' ∧ ∀ x, x ∈ mult Ob p ↔ x ∈ ordOf M θ k o' := by
  obtain rfl := step_eq_some h
  set U := uRows O (k + 1) fs pc o
  set o' : Ord α := (GPoly.mul O pc o.1, ech O (k + 1) (U.map fun c ↦ lcomb O c o.2))
  have hrow : ∀ c, rsem M (lcomb O c o.2) = comb M (k + 1) o.2 (rsem M c) := fun c ↦ by
    rw [rsem_eq_sum_getD, comb_apply, G.length]
  have hspan : spanR M o'.2 = (spanR M U).map (comb M (k + 1) o.2) := by
    rw [spanR_ech M _ _ fun r hr ↦ ?_, spanR_map_lcomb, G.length]
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hr
    rw [hrow]; exact comb_supp G _
  have hd : toPoly M o'.1 = p * toPoly M o.1 := by simp [o', hpc]
  have hd0 : toPoly M o'.1 ≠ 0 := by rw [hd]; exact mul_ne_zero hp G.d0
  have hmem : ∀ x, x ∈ mult Ob p ↔
      ∃ v ∈ spanR M o'.2, x = Ring.inverse (algebraMap K[X] L (toPoly M o'.1)) * evF θ k v := by
    intro x
    rw [mem_mult_iff S G Ob hO p hp pc hpc, hspan]
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
      rw [coe_elt_eq S G Ob hO, hd, map_mul, Ring.mul_inverse_rev]
      ring
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨c, hc, ?_⟩
      rw [coe_elt_eq S G Ob hO, hd, map_mul, Ring.mul_inverse_rev]
      ring
  have hS : spanR M o'.2 ≤ supp (k + 1) := by
    rw [hspan]; rintro _ ⟨c, -, rfl⟩; exact comb_supp G c
  have G' : Good M k o' := by
    refine ⟨hd0, fun r hr ↦ hS (mem_spanR M _ hr), (isEch_ech M (k + 1) _).isTri M hS ?_⟩
    intro i _ hi
    have hθi : θ ^ i ∈ mult Ob p := le_mult Ob p (Ob.pow_mem hθ i)
    obtain ⟨v, hv, e⟩ := (hmem _).1 hθi
    set a := toPoly M o'.1
    have ha' := algebraMap_isUnit (L := L) hd0
    have hv' : v = fun j ↦ if j = i then a else 0 := by
      rw [← sub_eq_zero]
      apply S.evF_eq_zero (sub_mem (hS hv) fun j hj ↦ by simp [show j ≠ i by omega])
      rw [evF_sub, evF_single i hi, e, ← mul_assoc, Ring.mul_inverse_cancel _ ha', one_mul,
          sub_self]
    refine ⟨v, hv, fun j hj ↦ by simp [hv', show j ≠ i by omega], by simpa [hv'] using hd0⟩
  refine ⟨G', fun x ↦ ?_⟩
  rw [hmem, mem_ordOf_iff_spanR hd0 G'.length]

end VerifiedRisch.R2
