import VerifiedRisch.R2Zmap

/-!
# Functions without a pole at infinity (milestone 2, step 4e)

`infRing`: the `f = a(z)/b(z)` with `b(0) ≠ 0` (`z = 1/t`) form a subring. `IntInf` is closed
under sums and under products with elements of `infRing`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {E : Type*} [Field E] [Algebra K[X] E] [FaithfulSMul K[X] E]

lemma coeff_zero_mul_ne {a b : K[X]} (ha : a.coeff 0 ≠ 0) (hb : b.coeff 0 ≠ 0) :
    (a * b).coeff 0 ≠ 0 := by
  rw [mul_coeff_zero]; exact mul_ne_zero ha hb

lemma ne_zero_of_coeff {b : K[X]} (hb : b.coeff 0 ≠ 0) : b ≠ 0 := fun h ↦ hb (by simp [h])

variable (K E) in
/-- The functions without a pole at infinity. -/
def infRing : Subring E where
  carrier := {f | InfInt K E f}
  mul_mem' {f g} := by
    rintro ⟨a, b, hb, hf⟩ ⟨c, d, hd, hg⟩
    refine ⟨a * c, b * d, coeff_zero_mul_ne hb hd, ?_⟩
    rw [map_mul, map_mul, ← hf, ← hg]; ring
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' {f g} := by
    rintro ⟨a, b, hb, hf⟩ ⟨c, d, hd, hg⟩
    refine ⟨a * d + c * b, b * d, coeff_zero_mul_ne hb hd, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← hf, ← hg]; ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' {f} := by
    rintro ⟨a, b, hb, hf⟩
    exact ⟨-a, b, hb, by rw [map_neg, ← hf]; ring⟩

lemma mem_infRing {f : E} : f ∈ infRing K E ↔ InfInt K E f := Iff.rfl

lemma zMap_mem_infRing (a : K[X]) : zMap K E a ∈ infRing K E := ⟨a, 1, by simp, by simp⟩

lemma inv_zMap_mem_infRing {b : K[X]} (hb : b.coeff 0 ≠ 0) : (zMap K E b)⁻¹ ∈ infRing K E :=
  ⟨1, b, hb, by rw [map_one, inv_mul_cancel₀ (zMap_ne_zero (ne_zero_of_coeff hb))]⟩

/-- Multiplying by a unit of `infRing` changes nothing. -/
lemma mul_unit_mem_iff {f g : E} (hg0 : g ≠ 0) (hg : g ∈ infRing K E) (hg' : g⁻¹ ∈ infRing K E) :
    f * g ∈ infRing K E ↔ f ∈ infRing K E := by
  constructor
  · intro h
    simpa [mul_assoc, mul_inv_cancel₀ hg0] using (infRing K E).mul_mem h hg'
  · exact fun h ↦ (infRing K E).mul_mem h hg

end VerifiedRisch.R2
