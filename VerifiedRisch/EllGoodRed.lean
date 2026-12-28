import VerifiedRisch.EllRelKernel

/-!
# Non-singular reduction at the finite places of `K(X)`, by one gcd

On `y² = x³ + A x + B` over `K(X)` (`A, B ∈ K[X]`), write the `x`-coordinate of a point in lowest
terms, `x = u / w`. RTB's `ExH.Sing (Vp p) …` says that the point reduces to a singular point at the
place `p`. With `F = u³ + A u w² + B w³` and `F' = 3u² + A w²` (the numerators of `f(x)` and `f′(x)`):

* `sing_iff`: the point is singular at `p` iff `p ∤ w`, `p ∣ F` and `p ∣ F'`;
* **`finite_good_iff`**: the point is non-singular at **every** finite place iff `F` and `F'` are
  coprime. No factorisation is needed: one gcd decides it.

The place at infinity is a separate file.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace VerifiedRisch.EllGoodRed

set_option linter.unusedSectionVars false

open FFHeight ExH

variable {K : Type*} [Field K] [CharZero K]

local notation "ι" => algebraMap K[X] (RatFunc K)

/-- The numerator of `f(u/w)`, times `w³`. -/
noncomputable def numF (A B u w : K[X]) : K[X] := u ^ 3 + A * u * w ^ 2 + B * w ^ 3

/-- The numerator of `f′(u/w)`, times `w²`. -/
noncomputable def numF' (A u w : K[X]) : K[X] := 3 * u ^ 2 + A * w ^ 2

lemma hinj : Function.Injective (algebraMap K[X] (RatFunc K)) :=
  IsFractionRing.injective K[X] (RatFunc K)

lemma ι_ne' {q : K[X]} (hq : q ≠ 0) : ι q ≠ 0 := (map_ne_zero_iff _ hinj).mpr hq

lemma f_eq (A B u w : K[X]) (hw : w ≠ 0) :
    (ι u / ι w) ^ 3 + ι A * (ι u / ι w) + ι B = ι (numF A B u w) / ι w ^ 3 := by
  have := ι_ne' hw
  simp only [numF, map_add, map_mul, map_pow]
  field_simp

lemma f'_eq (A u w : K[X]) (hw : w ≠ 0) :
    3 * (ι u / ι w) ^ 2 + ι A = ι (numF' A u w) / ι w ^ 2 := by
  have := ι_ne' hw
  simp only [numF', map_add, map_mul, map_pow, map_ofNat]
  field_simp

lemma vp_v (p : K[X]) (hp : Irreducible p) (f : RatFunc K) : (Vp p hp).v f = ordP p f := rfl

lemma mult_zero_iff {p q : K[X]} (hp : Irreducible p) (hq : q ≠ 0) : multiplicity p q = 0 ↔ ¬p ∣ q :=
  multiplicity_eq_zero (finMult hp hq)

/-- Integrality of `u / w` at `p`, for coprime `u, w`. -/
lemma dv0_iff {u w : K[X]} (hw : w ≠ 0) (hcop : IsCoprime u w) {p : K[X]} (hp : Irreducible p) :
    Dv (Vp p hp) 0 (ι u / ι w) ↔ ¬p ∣ w := by
  by_cases hu : u = 0
  · subst hu
    simp only [map_zero, zero_div, dv_zero, true_iff]
    intro hpw
    exact hp.not_isUnit (isUnit_of_dvd_unit hpw (isCoprime_zero_left.mp hcop))
  have hx : ι u / ι w ≠ 0 := div_ne_zero (ι_ne' hu) (ι_ne' hw)
  unfold Dv
  rw [vp_v, ordP_div hp hu hw]
  simp only [hx, false_or]
  constructor
  · intro h hpw
    have hpu : ¬p ∣ u := fun hpu ↦ hp.not_isUnit (hcop.isUnit_of_dvd' hpu hpw)
    rw [(mult_zero_iff hp hu).mpr hpu] at h
    have : multiplicity p w ≠ 0 := fun h0 ↦ ((mult_zero_iff hp hw).mp h0) hpw
    push_cast at h
    omega
  · intro hpw
    rw [(mult_zero_iff hp hw).mpr hpw]
    simp

/-- Divisibility by `p` of `G / w^k` at a place `p ∤ w`. -/
lemma dv1_iff {w : K[X]} (hw : w ≠ 0) {p : K[X]} (hp : Irreducible p) (hpw : ¬p ∣ w) (G : K[X])
    (k : ℕ) : Dv (Vp p hp) 1 (ι G / ι w ^ k) ↔ p ∣ G := by
  by_cases hG : G = 0
  · subst hG; simp [dv_zero]
  have hwk : w ^ k ≠ 0 := pow_ne_zero _ hw
  have hpwk : ¬p ∣ w ^ k := fun h ↦ hpw (hp.prime.dvd_of_dvd_pow h)
  have hx : ι G / ι (w ^ k) ≠ 0 := div_ne_zero (ι_ne' hG) (ι_ne' hwk)
  rw [show ι G / ι w ^ k = ι G / ι (w ^ k) by rw [map_pow]]
  unfold Dv
  rw [vp_v, ordP_div hp hG hwk, (mult_zero_iff hp hwk).mpr hpwk]
  simp only [hx, false_or, Nat.cast_zero, sub_zero]
  constructor
  · intro h
    by_contra hpG
    rw [(mult_zero_iff hp hG).mpr hpG] at h
    simp at h
  · intro hpG
    have : multiplicity p G ≠ 0 := fun h0 ↦ ((mult_zero_iff hp hG).mp h0) hpG
    omega

variable (A B : K[X])

/-- **Singular reduction at `p`** in terms of the numerators. -/
theorem sing_iff {u w : K[X]} (hw : w ≠ 0) (hcop : IsCoprime u w) (y : RatFunc K)
    (h : (shortF (ι A) (ι B)).toAffine.Nonsingular (ι u / ι w) y) {p : K[X]} (hp : Irreducible p) :
    Sing (Vp p hp) (ι A) (ι B) (.some (ι u / ι w) y h) ↔
      ¬p ∣ w ∧ p ∣ numF A B u w ∧ p ∣ numF' A u w := by
  show Dv _ 0 _ ∧ Dv _ 1 _ ∧ Dv _ 1 _ ↔ _
  rw [dv0_iff hw hcop hp, f_eq A B u w hw, f'_eq A u w hw]
  constructor
  · rintro ⟨hpw, h1, h2⟩
    exact ⟨hpw, (dv1_iff hw hp hpw _ 3).mp h1, (dv1_iff hw hp hpw _ 2).mp h2⟩
  · rintro ⟨hpw, h1, h2⟩
    exact ⟨hpw, (dv1_iff hw hp hpw _ 3).mpr h1, (dv1_iff hw hp hpw _ 2).mpr h2⟩

/-- The two numerators are not both zero at a point of the curve. -/
lemma num_ne_zero {u w : K[X]} (hw : w ≠ 0) (y : RatFunc K)
    (h : (shortF (ι A) (ι B)).toAffine.Nonsingular (ι u / ι w) y) :
    ¬(numF A B u w = 0 ∧ numF' A u w = 0) := by
  rintro ⟨h1, h2⟩
  rw [ns_short] at h
  obtain ⟨he, hn⟩ := h
  have e1 := f_eq A B u w hw
  have e2 := f'_eq A u w hw
  rw [h1, map_zero, zero_div] at e1
  rw [h2, map_zero, zero_div] at e2
  rw [e1] at he
  have hy : y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp he
  rcases hn with hn | hn
  · exact hn e2.symm
  · exact hn (by rw [hy, neg_zero])

/-- **Non-singular reduction at every finite place iff the numerators are coprime.** -/
theorem finite_good_iff {u w : K[X]} (hw : w ≠ 0) (hcop : IsCoprime u w) (y : RatFunc K)
    (h : (shortF (ι A) (ι B)).toAffine.Nonsingular (ι u / ι w) y) :
    (∀ (p : K[X]) (hp : Irreducible p), ¬Sing (Vp p hp) (ι A) (ι B) (.some (ι u / ι w) y h)) ↔
      IsCoprime (numF A B u w) (numF' A u w) := by
  constructor
  · intro hall
    refine isCoprime_of_irreducible_dvd (num_ne_zero A B hw y h) fun p hp h1 h2 ↦ ?_
    apply hall p hp
    rw [sing_iff A B hw hcop y h hp]
    refine ⟨fun hpw ↦ ?_, h1, h2⟩
    -- `p ∣ w` and `p ∣ F` give `p ∣ u³`, against coprimality.
    have hu3 : p ∣ u ^ 3 := by
      have e : u ^ 3 = numF A B u w - w * (A * u * w + B * w ^ 2) := by simp only [numF]; ring
      rw [e]; exact dvd_sub h1 (dvd_mul_of_dvd_left hpw _)
    exact hp.not_isUnit (hcop.isUnit_of_dvd' (hp.prime.dvd_of_dvd_pow hu3) hpw)
  · intro hc p hp hs
    rw [sing_iff A B hw hcop y h hp] at hs
    exact hp.not_isUnit (hc.isUnit_of_dvd' hs.2.1 hs.2.2)

/-! ### The place at infinity -/

/-- Valuation at infinity of a quotient of polynomials. -/
lemma vinf_div {G Q : K[X]} (hG : G ≠ 0) (hQ : Q ≠ 0) :
    (Vinf (K := K)).v (ι G / ι Q) = (Q.natDegree : ℤ) - G.natDegree := by
  rw [LVal.div _ (ι_ne' hG) (ι_ne' hQ), vinf_poly, vinf_poly]; ring

/-- `Dv k` at infinity of `G / Q`, as a degree inequality. -/
lemma dvinf_iff {G Q : K[X]} (hQ : Q ≠ 0) (k : ℤ) :
    Dv (Vinf (K := K)) k (ι G / ι Q) ↔ G = 0 ∨ (G.natDegree : ℤ) + k ≤ Q.natDegree := by
  by_cases hG : G = 0
  · subst hG; simp [dv_zero]
  have hx : ι G / ι Q ≠ 0 := div_ne_zero (ι_ne' hG) (ι_ne' hQ)
  unfold Dv
  rw [vinf_div hG hQ]
  simp only [hx, hG, false_or]
  constructor <;> intro h <;> omega

lemma uInf_eq (n : ℕ) : (uInf n : RatFunc K) = (ι (X ^ n))⁻¹ := by
  simp [uInf, map_pow, inv_pow]

/-- **Singular reduction at infinity** (on the model scaled by `X⁻ⁿ`), as three degree conditions. -/
theorem sing_inf_iff (n : ℕ) {u w : K[X]} (hw : w ≠ 0) (y : RatFunc K)
    (h : (shortF (uInf n ^ 4 * ι A) (uInf n ^ 6 * ι B)).toAffine.Nonsingular
      (uInf n ^ 2 * (ι u / ι w)) y) :
    Sing Vinf (uInf n ^ 4 * ι A) (uInf n ^ 6 * ι B) (.some (uInf n ^ 2 * (ι u / ι w)) y h) ↔
      (u = 0 ∨ (u.natDegree : ℤ) ≤ w.natDegree + 2 * n) ∧
      (numF A B u w = 0 ∨ ((numF A B u w).natDegree : ℤ) + 1 ≤ 3 * w.natDegree + 6 * n) ∧
      (numF' A u w = 0 ∨ ((numF' A u w).natDegree : ℤ) + 1 ≤ 2 * w.natDegree + 4 * n) := by
  have hXn : ∀ k : ℕ, (X ^ k : K[X]) ≠ 0 := fun k ↦ pow_ne_zero _ X_ne_zero
  have hw' := ι_ne' hw
  have hX' : ∀ k : ℕ, ι (X ^ k : K[X]) ≠ 0 := fun k ↦ ι_ne' (hXn k)
  have e0 : uInf n ^ 2 * (ι u / ι w) = ι u / ι (w * X ^ (2 * n)) := by
    rw [uInf_eq, map_mul, map_pow, map_pow]; field_simp; ring
  have e1 : (uInf n ^ 2 * (ι u / ι w)) ^ 3 + uInf n ^ 4 * ι A * (uInf n ^ 2 * (ι u / ι w)) +
      uInf n ^ 6 * ι B = ι (numF A B u w) / ι (w ^ 3 * X ^ (6 * n)) := by
    rw [uInf_eq]
    simp only [numF, map_add, map_mul, map_pow]
    field_simp; ring
  have e2 : 3 * (uInf n ^ 2 * (ι u / ι w)) ^ 2 + uInf n ^ 4 * ι A =
      ι (numF' A u w) / ι (w ^ 2 * X ^ (4 * n)) := by
    rw [uInf_eq]
    simp only [numF', map_add, map_mul, map_pow, map_ofNat]
    field_simp; ring
  show Dv _ 0 _ ∧ Dv _ 1 _ ∧ Dv _ 1 _ ↔ _
  rw [e1, e2, e0, dvinf_iff (mul_ne_zero hw (hXn _)), dvinf_iff (mul_ne_zero (pow_ne_zero _ hw) (hXn _)),
    dvinf_iff (mul_ne_zero (pow_ne_zero _ hw) (hXn _))]
  simp only [natDegree_mul hw (hXn _), natDegree_mul (pow_ne_zero _ hw) (hXn _), natDegree_pow,
    natDegree_X, mul_one]
  push_cast
  constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨h1.imp id (by omega), h2.imp id (by omega), h3.imp id (by omega)⟩

end VerifiedRisch.EllGoodRed
