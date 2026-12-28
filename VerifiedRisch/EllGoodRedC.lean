import VerifiedRisch.EllGoodRed
import RischTragerBronstein.Mixed.EllCompute2

/-!
# An executable test for non-singular reduction at every place of `K(X)`

`goodC Ac Bc n o` decides, for an executable point `o` of `y² = x³ + A x + B` over `K(X)`, whether
the point has non-singular reduction at every finite place and at infinity (on the model scaled by
`X⁻ⁿ`, `n = nInf A B`): one gcd for the finite places (`EllGoodRed.finite_good_iff`) and three degree
comparisons at infinity (`EllGoodRed.sing_inf_iff`). **`goodC_spec`**: the test is exactly membership
in RTB's subgroup `ExH.E0g A B`, on which the weighted height quadruples exactly under doubling.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace VerifiedRisch.EllGoodRed

set_option linter.unusedSectionVars false

open FFHeight ExH

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

local notation "ι" => algebraMap K[X] (RatFunc K)

/-- Executable `numF`. -/
def numFC (Ac Bc u w : CPoly K) : CPoly K :=
  CPoly.add (CPoly.add (CPoly.mul u (CPoly.mul u u)) (CPoly.mul (CPoly.mul Ac u) (CPoly.mul w w)))
    (CPoly.mul Bc (CPoly.mul w (CPoly.mul w w)))

/-- Executable `numF'`. -/
def numF'C (Ac u w : CPoly K) : CPoly K :=
  CPoly.add (CPoly.smul 3 (CPoly.mul u u)) (CPoly.mul Ac (CPoly.mul w w))

lemma toPoly_numFC (Ac Bc u w : CPoly K) :
    CPoly.toPoly (numFC Ac Bc u w) =
      numF (CPoly.toPoly Ac) (CPoly.toPoly Bc) (CPoly.toPoly u) (CPoly.toPoly w) := by
  simp [numFC, numF]; ring

lemma toPoly_numF'C (Ac u w : CPoly K) :
    CPoly.toPoly (numF'C Ac u w) = numF' (CPoly.toPoly Ac) (CPoly.toPoly u) (CPoly.toPoly w) := by
  simp only [numF'C, numF', CPoly.toPoly_add, CPoly.toPoly_smul, CPoly.toPoly_mul]
  rw [show (C (3 : K) : K[X]) = 3 from map_ofNat C 3]; ring

/-- Executable coprimality: the gcd is a non-zero constant. -/
def coprimeC (F G : CPoly K) : Bool :=
  !CPoly.isZero (CPoly.gcd F G) && cdeg (CPoly.gcd F G) == 0

lemma coprimeC_iff (F G : CPoly K) :
    coprimeC F G = true ↔ IsCoprime (CPoly.toPoly F) (CPoly.toPoly G) := by
  set g := CPoly.toPoly (CPoly.gcd F G) with hg
  have hdvd := CPoly.egcd_dvd F G
  rw [← CPoly.toPoly_gcd] at hdvd
  have hmax : ∀ h : K[X], h ∣ CPoly.toPoly F → h ∣ CPoly.toPoly G → h ∣ g := fun h h1 h2 ↦ by
    rw [hg, CPoly.toPoly_gcd]; exact CPoly.dvd_egcd F G h1 h2
  have hunit : IsUnit g ↔ IsCoprime (CPoly.toPoly F) (CPoly.toPoly G) := by
    constructor
    · intro hu
      exact IsRelPrime.isCoprime fun h h1 h2 ↦ isUnit_of_dvd_unit (hmax h h1 h2) hu
    · intro hc; exact hc.isUnit_of_dvd' hdvd.1 hdvd.2
  rw [← hunit, Polynomial.isUnit_iff_degree_eq_zero]
  simp only [coprimeC, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq,
    cdeg_spec]
  rw [← hg]
  constructor
  · rintro ⟨h1, h2⟩
    have hne : g ≠ 0 := by
      intro h0; rw [← CPoly.isZero_iff] at h0; rw [h0] at h1; exact absurd h1 (by decide)
    rw [degree_eq_natDegree hne, h2]; rfl
  · intro hd
    have hne : g ≠ 0 := by intro h0; rw [h0, degree_zero] at hd; exact absurd hd (by decide)
    refine ⟨?_, natDegree_eq_of_degree_eq_some hd⟩
    cases h : CPoly.isZero (CPoly.gcd F G)
    · rfl
    · exact absurd ((CPoly.isZero_iff _).mp h) hne

/-- `p = 0 ∨ deg p + k ≤ m`, executable. -/
def degLeC (p : CPoly K) (k m : ℤ) : Bool := CPoly.isZero p || decide ((cdeg p : ℤ) + k ≤ m)

lemma degLeC_iff (p : CPoly K) (k m : ℤ) :
    degLeC p k m = true ↔ CPoly.toPoly p = 0 ∨ ((CPoly.toPoly p).natDegree : ℤ) + k ≤ m := by
  simp [degLeC, CPoly.isZero_iff, cdeg_spec]

/-- **The executable test for non-singular reduction everywhere.** -/
def goodC (Ac Bc : CPoly K) (n : ℕ) : PtC K → Bool
  | none => true
  | some (fx, _) =>
    let u := (reduce fx.1 fx.2).1
    let w := (reduce fx.1 fx.2).2
    let dw : ℤ := cdeg w
    coprimeC (numFC Ac Bc u w) (numF'C Ac u w) &&
      !(degLeC u 0 (dw + 2 * n) && degLeC (numFC Ac Bc u w) 1 (3 * dw + 6 * n) &&
        degLeC (numF'C Ac u w) 1 (2 * dw + 4 * n))

/-- **`goodC` decides membership in `E0g`.** -/
theorem goodC_spec (Ac Bc : CPoly K) (A B : K[X]) (hA : CPoly.toPoly Ac = A)
    (hB : CPoly.toPoly Bc = B) (o : PtC K) (P : (shortW A B).toAffine.Point) (hR : FFHeight.Rel A B o P) :
    goodC Ac Bc (nInf A B) o = true ↔
      (show (shortF (ι A) (ι B)).toAffine.Point from P) ∈ E0g A B := by
  rcases o with _ | ⟨fx, fy⟩ <;> rcases P with _ | ⟨x, y, h⟩ <;> simp only [FFHeight.Rel] at hR
  · simp only [goodC, true_iff]; exact (E0g A B).zero_mem
  obtain ⟨ox, -, vx, -⟩ := hR
  set u := (reduce fx.1 fx.2).1 with hu
  set w := (reduce fx.1 fx.2).2 with hw
  have hw0 : CPoly.toPoly w ≠ 0 := reduce_ne_zero _ _ ox
  have hcop : IsCoprime (CPoly.toPoly u) (CPoly.toPoly w) := reduce_coprime _ _ ox
  have hx : x = ι (CPoly.toPoly u) / ι (CPoly.toPoly w) := by
    rw [← vx, Fr.val, ← reduce_div _ _ ox]
  subst hx
  rw [mem_E0g_iff]
  dsimp only
  have hfin := finite_good_iff A B hw0 hcop y h
  have hinf := sing_inf_iff A B (nInf A B) hw0 (uInf (nInf A B) ^ 3 * y)
    (ns_scale (ι A) (ι B) (uInf (nInf A B)) _ y (uInf_ne _) h)
  have hscale : scaleHom (ι A) (ι B) (uInf (nInf A B)) (uInf_ne _)
      (.some (ι (CPoly.toPoly u) / ι (CPoly.toPoly w)) y h) =
      .some (uInf (nInf A B) ^ 2 * (ι (CPoly.toPoly u) / ι (CPoly.toPoly w)))
        (uInf (nInf A B) ^ 3 * y) (ns_scale (ι A) (ι B) (uInf (nInf A B)) _ y (uInf_ne _) h) := rfl
  refine Iff.trans ?_ (and_congr hfin (not_congr (hscale ▸ hinf))).symm
  simp only [goodC, ← hu, ← hw, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.eq_false_iff, ne_eq, degLeC_iff, coprimeC_iff, toPoly_numFC,
    toPoly_numF'C, hA, hB, cdeg_spec, add_zero]

  rw [and_assoc]

end VerifiedRisch.EllGoodRed
