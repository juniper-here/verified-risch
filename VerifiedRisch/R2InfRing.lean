import VerifiedRisch.R2Zmap

/-!
# Functions without a pole at infinity (milestone 2, step 4e)

`infRing`: the `f = a(z)/b(z)` with `b(0) ≠ 0` (`z = 1/t`) form a subring. `IntInf` is closed
under sums and under products with elements of `infRing`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {E : Type*} [CommRing E] [Algebra K[X] E] [FaithfulSMul K[X] E]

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

lemma inv_zMap_mem_infRing {E : Type*} [Field E] [Algebra K[X] E] [FaithfulSMul K[X] E]
    {b : K[X]} (hb : b.coeff 0 ≠ 0) : (zMap K E b)⁻¹ ∈ infRing K E :=
  ⟨1, b, hb, by rw [map_one, inv_mul_cancel₀ (zMap_ne_zero (ne_zero_of_coeff hb))]⟩

/-- Multiplying by a unit of `infRing` changes nothing. -/
lemma mul_unit_mem_iff {E : Type*} [Field E] [Algebra K[X] E] [FaithfulSMul K[X] E] {f g : E}
    (hg0 : g ≠ 0) (hg : g ∈ infRing K E) (hg' : g⁻¹ ∈ infRing K E) :
    f * g ∈ infRing K E ↔ f ∈ infRing K E := by
  constructor
  · intro h
    simpa [mul_assoc, mul_inv_cancel₀ hg0] using (infRing K E).mul_mem h hg'
  · exact fun h ↦ (infRing K E).mul_mem h hg

/-! ### Closure of `IntInf` -/

lemma intInf_of_isIntegral {x : E} (h : IsIntegral K[X] (toInf x)) : IntInf K E x :=
  ⟨1, by simp, by rw [map_one, one_mul]; exact h⟩

lemma intInf_zero : IntInf K E 0 := intInf_of_isIntegral (x := (0 : E)) isIntegral_zero

lemma intInf_add {x y : E} (hx : IntInf K E x) (hy : IntInf K E y) : IntInf K E (x + y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨s', hs', hy⟩ := hy
  refine ⟨s * s', coeff_zero_mul_ne hs hs', ?_⟩
  have h1 : IsIntegral K[X] (toInf (zMap K E s * x)) := hx
  have h2 : IsIntegral K[X] (toInf (zMap K E s' * y)) := hy
  have h := ((isIntegral_algebraMap (x := s')).mul h1).add ((isIntegral_algebraMap (x := s)).mul h2)
  have e : algebraMap K[X] (AtInf E) s' * toInf (zMap K E s * x) +
      algebraMap K[X] (AtInf E) s * toInf (zMap K E s' * y) = toInf (zMap K E (s * s') * (x + y)) := by
    show zMap K E s' * (zMap K E s * x) + zMap K E s * (zMap K E s' * y) = zMap K E (s * s') * (x + y)
    rw [map_mul]; ring
  rw [e] at h
  exact h

lemma intInf_mul {f x : E} (hf : f ∈ infRing K E) (hx : IntInf K E x) : IntInf K E (f * x) := by
  obtain ⟨a, b, hb, hf⟩ := hf
  obtain ⟨s, hs, hx⟩ := hx
  refine ⟨b * s, coeff_zero_mul_ne hb hs, ?_⟩
  have h1 : IsIntegral K[X] (toInf (zMap K E s * x)) := hx
  have h := (isIntegral_algebraMap (x := a)).mul h1
  have e : algebraMap K[X] (AtInf E) a * toInf (zMap K E s * x) = toInf (zMap K E (b * s) * (f * x)) := by
    show zMap K E a * (zMap K E s * x) = zMap K E (b * s) * (f * x)
    rw [map_mul, ← hf]; ring
  rw [e] at h
  exact h

lemma intInf_sum {ι : Type*} (s : Finset ι) (x : ι → E) (h : ∀ i ∈ s, IntInf K E (x i)) :
    IntInf K E (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intInf_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact intInf_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end VerifiedRisch.R2
