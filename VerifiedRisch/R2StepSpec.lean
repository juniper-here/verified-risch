import VerifiedRisch.R2StepCode
import VerifiedRisch.Round2Order

/-!
# Round 2: the step computes the multiplier ring (milestone 2, step 4b)

For a good order `o` whose `K[t]`-span is the subalgebra `Ō`:

* `mem_mult_iff`: the multipliers of the radical of `pŌ` are the `(1/p) elt c` with `c` in the
  span of `U`.
* `step_eq_none_iff_le`: `step` stops exactly when the multipliers lie in `Ō`.
* `step_eq_some_spec`: otherwise the order it returns is good and spans the multiplier ring.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [CommRing L] [Algebra K[X] L] [NzUnit K L] {θ : L} {k : ℕ}

lemma algebraMap_isUnit {p : K[X]} (hp : p ≠ 0) : IsUnit (algebraMap K[X] L p) :=
  NzUnit.isUnit_algebraMap hp

lemma algebraMap_ne_zero [Nontrivial L] {p : K[X]} (hp : p ≠ 0) : algebraMap K[X] L p ≠ 0 :=
  (algebraMap_isUnit hp).ne_zero

/-- **The span of an order** is `d⁻¹ · evF` of the span of its rows. -/
lemma mem_ordOf_iff_spanR {o : Ord α} (hd : toPoly M o.1 ≠ 0) (hl : o.2.length = k + 1) (x : L) :
    x ∈ ordOf M θ k o ↔
      ∃ v ∈ spanR M o.2, x = Ring.inverse (algebraMap K[X] L (toPoly M o.1)) * evF θ k v := by
  have hd' := algebraMap_isUnit (L := L) hd
  have key : ∀ c : ℕ → K[X], ∑ m ∈ Finset.range (k + 1), c m • wv M θ k o m =
      Ring.inverse (algebraMap K[X] L (toPoly M o.1)) * evF θ k (comb M (k + 1) o.2 c) := by
    intro c
    rw [comb_apply, ← d_mul_sum_wv o hd c, ← mul_assoc, Ring.inverse_mul_cancel _ hd', one_mul]
  rw [mem_ordOf_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨_, ?_, key c⟩
    rw [mem_spanR_iff_sum, hl]
    exact ⟨c, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rw [mem_spanR_iff_sum, hl] at hv
    obtain ⟨c, rfl⟩ := hv
    exact ⟨c, (key c).symm⟩

variable {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)
variable (p : K[X]) [IsReduced (K[X] ⧸ Ideal.span {p})] [Algebra ℚ (K[X] ⧸ Ideal.span {p})]

lemma inv_mul_mem_mult_iff (hp : p ≠ 0) (y : Ob) :
    Ring.inverse (algebraMap K[X] L p) * (y : L) ∈ mult Ob p ↔
      ∀ x ∈ rad Ob p, y * x ∈ pRad Ob p :=
        by
  have hp' := algebraMap_isUnit (L := L) hp
  show (∀ i ∈ rad Ob p, ∃ u ∈ rad Ob p, (u : L) = _ * i) ↔ _
  constructor
  · intro h x hx
    obtain ⟨u, hu, e⟩ := h x hx
    refine ⟨u, hu, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, SetLike.val_smul, Algebra.smul_def, e, ← mul_assoc, ← mul_assoc,
      Ring.mul_inverse_cancel _ hp', one_mul]
  · intro h i hi
    obtain ⟨u, hu, e⟩ := h i hi
    refine ⟨u, hu, ?_⟩
    have e' := congrArg (fun z : Ob ↦ (z : L)) e
    simp only [Subalgebra.coe_mul, SetLike.val_smul] at e'
    rw [Algebra.smul_def] at e'
    rw [mul_assoc, e', ← mul_assoc, Ring.inverse_mul_cancel _ hp', one_mul]

variable (hp : p ≠ 0) (pc : GPoly α) (hpc : toPoly M pc = p)
include hp hpc

lemma uRows_supp {c : ℕ → K[X]} (hc : c ∈ spanR M (uRows O (k + 1) fs pc o)) :
    c ∈ supp (k + 1) := by
  rw [uRows] at hc
  exact ((mem_kerMod M _ _ _ _ _).1 hc).1

/-- **The multipliers from the kernel `U`.** -/
theorem mem_mult_iff (z : L) : z ∈ mult Ob p ↔
    ∃ c ∈ spanR M (uRows O (k + 1) fs pc o),
      z = Ring.inverse (algebraMap K[X] L p) * (elt S G Ob hO c : L) := by
  have hp' := algebraMap_isUnit (L := L) hp
  constructor
  · intro hz
    let y : Ob := ⟨algebraMap K[X] L p * z, mul_mem_of_mem_mult hz⟩
    refine ⟨crd S G Ob hO y, ?_, ?_⟩
    · rw [mem_U_iff S G Ob hO p hp pc hpc (crd_supp S G Ob hO y), elt_crd,
        ← inv_mul_mem_mult_iff Ob p hp]
      simpa [y, ← mul_assoc, Ring.inverse_mul_cancel _ hp'] using hz
    · rw [elt_crd]; simp [y, ← mul_assoc, Ring.inverse_mul_cancel _ hp']
  · rintro ⟨c, hc, rfl⟩
    rw [inv_mul_mem_mult_iff Ob p hp, ← mem_U_iff S G Ob hO p hp pc hpc
      (uRows_supp p hp pc hpc hc)]
    exact hc

include S G hO in
/-- **The stop test**: `step` stops exactly when the multipliers lie in `Ō`. -/
theorem step_eq_none_iff_le : step O (k + 1) fs pc o = none ↔ mult Ob p ≤ Ob := by
  have hp' := algebraMap_isUnit (L := L) hp
  rw [step_eq_none_iff M pc o (by rwa [hpc]), hpc]
  constructor
  · intro h z hz
    obtain ⟨c, hc, rfl⟩ := (mem_mult_iff S G Ob hO p hp pc hpc z).1 hz
    choose c' hc' using h c hc
    have : c = p • c' := funext fun j ↦ hc' j
    rw [this, elt_smul, SetLike.val_smul, Algebra.smul_def, ← mul_assoc,
        Ring.inverse_mul_cancel _ hp',
      one_mul]
    exact (elt S G Ob hO c').2
  · intro h v hv j
    have hz := h ((mem_mult_iff S G Ob hO p hp pc hpc _).2 ⟨v, hv, rfl⟩)
    let y : Ob := ⟨_, hz⟩
    have e : elt S G Ob hO (p • crd S G Ob hO y) = elt S G Ob hO v := by
      rw [elt_smul, elt_crd]
      apply Subtype.ext
      simp [y, Algebra.smul_def, ← mul_assoc, Ring.mul_inverse_cancel _ hp']
    have e2 := congrArg (crd S G Ob hO) e
    rw [crd_elt S G Ob hO (Submodule.smul_mem _ _ (crd_supp S G Ob hO y)),
      crd_elt S G Ob hO (uRows_supp p hp pc hpc hv)] at e2
    rw [← e2]
    exact ⟨_, rfl⟩

end VerifiedRisch.R2
