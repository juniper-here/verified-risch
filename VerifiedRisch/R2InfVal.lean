import VerifiedRisch.R2InfDeg

/-!
# The value at infinity (W4, part 1)

`infVal f` is `a(0)/b(0)` for `f = a(1/t)/b(1/t)` with `b(0) ≠ 0`. It is a ring hom on `infRing`
(`infEv`) whose kernel is `(1/t) · infRing` (`infVal_eq_zero_iff`). `infVal_poly_mul`: the value
of `p t^a` is the coefficient of `t^(-a)` in `p`.
-/

open Polynomial

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {E : Type*} [Field E] [Algebra K[X] E] [FaithfulSMul K[X] E]

lemma cross_eq {f : E} {a b a' b' : K[X]} (h : f * zMap K E b = zMap K E a)
    (h' : f * zMap K E b' = zMap K E a') : a * b' = a' * b := by
  apply zMap_injective (K := K) (E := E)
  rw [map_mul, map_mul, ← h, ← h']; ring

lemma coeff_cross {f : E} {a b a' b' : K[X]} (hb : b.coeff 0 ≠ 0) (hb' : b'.coeff 0 ≠ 0)
    (h : f * zMap K E b = zMap K E a) (h' : f * zMap K E b' = zMap K E a') :
    a.coeff 0 / b.coeff 0 = a'.coeff 0 / b'.coeff 0 := by
  rw [div_eq_div_iff hb hb']
  have := congrArg (fun p ↦ p.coeff 0) (cross_eq h h')
  simpa only [mul_coeff_zero] using this

variable (K) in
open Classical in
/-- The value at infinity of a function without a pole there (`0` otherwise). -/
noncomputable def infVal (f : E) : K :=
  if h : InfInt K E f then
    (Classical.choose h).coeff 0 / (Classical.choose (Classical.choose_spec h)).coeff 0
  else 0

lemma infVal_eq {f : E} {a b : K[X]} (hb : b.coeff 0 ≠ 0) (h : f * zMap K E b = zMap K E a) :
    infVal K f = a.coeff 0 / b.coeff 0 := by
  have hf : InfInt K E f := ⟨a, b, hb, h⟩
  rw [infVal]
  simp only [hf, ↓reduceDIte]
  obtain ⟨hb', h'⟩ := Classical.choose_spec (Classical.choose_spec hf)
  exact coeff_cross hb' hb h' h

lemma infVal_zMap (a : K[X]) : infVal K (zMap K E a) = a.coeff 0 := by
  rw [infVal_eq (a := a) (b := 1) (by simp) (by simp)]; simp

lemma infVal_one : infVal K (1 : E) = 1 := by
  simpa using infVal_zMap (K := K) (E := E) 1

lemma infVal_mul {f g : E} (hf : f ∈ infRing K E) (hg : g ∈ infRing K E) :
    infVal K (f * g) = infVal K f * infVal K g := by
  obtain ⟨a, b, hb, h⟩ := hf
  obtain ⟨c, d, hd, h'⟩ := hg
  rw [infVal_eq hb h, infVal_eq hd h', infVal_eq (a := a * c) (b := b * d)
    (coeff_zero_mul_ne hb hd) (by rw [map_mul, map_mul, ← h, ← h']; ring)]
  simp only [mul_coeff_zero]
  field_simp

lemma infVal_add {f g : E} (hf : f ∈ infRing K E) (hg : g ∈ infRing K E) :
    infVal K (f + g) = infVal K f + infVal K g := by
  obtain ⟨a, b, hb, h⟩ := hf
  obtain ⟨c, d, hd, h'⟩ := hg
  rw [infVal_eq hb h, infVal_eq hd h', infVal_eq (a := a * d + c * b) (b := b * d)
    (coeff_zero_mul_ne hb hd) (by rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring)]
  simp only [mul_coeff_zero, coeff_add]
  field_simp

lemma infVal_neg {f : E} (hf : f ∈ infRing K E) : infVal K (-f) = -infVal K f := by
  obtain ⟨a, b, hb, h⟩ := hf
  rw [infVal_eq hb h, infVal_eq (a := -a) (b := b) hb (by rw [map_neg, ← h]; ring)]
  simp [neg_div]

variable (K E) in
/-- The value at infinity as a ring hom. -/
noncomputable def infEv : infRing K E →+* K where
  toFun f := infVal K f.1
  map_one' := infVal_one
  map_mul' f g := infVal_mul f.2 g.2
  map_zero' := by simpa using infVal_zMap (K := K) (E := E) 0
  map_add' f g := infVal_add f.2 g.2

lemma infVal_algebraMap_C (c : K) : infVal K (algebraMap K[X] E (C c)) = c := by
  rw [← zMap_C, infVal_zMap]; simp

/-- **The kernel of the value at infinity is `(1/t) · infRing`.** -/
lemma infVal_eq_zero_iff {f : E} (hf : f ∈ infRing K E) :
    infVal K f = 0 ↔ ∃ g ∈ infRing K E, f = (tE K E)⁻¹ * g := by
  obtain ⟨a, b, hb, h⟩ := hf
  constructor
  · intro h0
    rw [infVal_eq hb h, div_eq_zero_iff] at h0
    have ha : a.coeff 0 = 0 := h0.resolve_right hb
    obtain ⟨a', rfl⟩ := X_dvd_iff.2 ha
    refine ⟨zMap K E a' * (zMap K E b)⁻¹, ⟨a', b, hb, ?_⟩, ?_⟩
    · rw [mul_assoc, inv_mul_cancel₀ (zMap_ne_zero (ne_zero_of_coeff hb)), mul_one]
    · have hb0 := zMap_ne_zero (K := K) (E := E) (ne_zero_of_coeff hb)
      rw [map_mul, zMap_X, Ring.inverse_eq_inv'] at h
      field_simp
      linear_combination h
  · rintro ⟨g, hg, rfl⟩
    rw [← Ring.inverse_eq_inv', ← zMap_X, infVal_mul (zMap_mem_infRing X) hg, infVal_zMap]
    simp

/-- **The value at infinity of `p t^(-N)`** is the coefficient of `t^N` in `p`. -/
lemma infVal_poly_mul {p : K[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    infVal K (algebraMap K[X] E p * tE K E ^ (-(N : ℤ))) = p.coeff N := by
  have h := reflect_zMap (E := E) N (reflect N p)
    (natDegree_reflect_le.trans (max_le le_rfl hp))
  rw [reflect_reflect] at h
  rw [zpow_neg, zpow_natCast, ← inv_pow, ← Ring.inverse_eq_inv', h, infVal_zMap,
    coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]

lemma const_mem_infRing (c : K) : algebraMap K[X] E (C c) ∈ infRing K E := by
  rw [← zMap_C]; exact zMap_mem_infRing _

/-- **`f = f(∞) + (1/t) g`.** -/
lemma exists_const_add {f : E} (hf : f ∈ infRing K E) :
    ∃ g ∈ infRing K E, f = algebraMap K[X] E (C (infVal K f)) + (tE K E)⁻¹ * g := by
  have hc := const_mem_infRing (K := K) (E := E) (infVal K f)
  have hd : f + -algebraMap K[X] E (C (infVal K f)) ∈ infRing K E :=
    add_mem hf (neg_mem hc)
  obtain ⟨g, hg, h⟩ := (infVal_eq_zero_iff hd).1 (by
    rw [infVal_add hf (neg_mem hc), infVal_neg hc, infVal_algebraMap_C]; ring)
  exact ⟨g, hg, by linear_combination h⟩

end VerifiedRisch.R2
