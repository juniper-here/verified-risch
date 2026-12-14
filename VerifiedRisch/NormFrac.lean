import RischTragerBronstein.Computable.GBezout
import RischTragerBronstein.Computable.GEuclidDegree
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# A fraction of polynomial codes in lowest terms, with a monic denominator

`normFrac O (p, d)` divides by the executable gcd and by the leading coefficient of what is left
of `d`. `normFrac_spec`: the value is unchanged (`a/0 = 0` included), the new denominator is monic
and prime to the new numerator.
-/

open Polynomial

namespace VerifiedRisch

variable {α : Type*} (O : COps α)

/-- Lowest terms with a monic denominator. -/
def normFrac (q : GPoly α × GPoly α) : GPoly α × GPoly α :=
  if GPoly.isZero O q.1 || GPoly.isZero O q.2 then ([], [O.one]) else
    let g := (GPoly.egcd O q.1 q.2).1
    let a := (GPoly.divMod O q.1 g).1
    let d := (GPoly.divMod O q.2 g).1
    let c := O.inv (GPoly.lead O (GPoly.trim O d))
    (GPoly.smul O c a, GPoly.smul O c d)

variable {O} {K : Type*} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M
local notation "φ" => algebraMap K[X] (RatFunc K)

/-- **`normFrac` is correct.** -/
theorem normFrac_spec (q : GPoly α × GPoly α) :
    φ (tp (normFrac O q).1) / φ (tp (normFrac O q).2) = φ (tp q.1) / φ (tp q.2) ∧
      (tp (normFrac O q).2).Monic ∧ IsCoprime (tp (normFrac O q).1) (tp (normFrac O q).2) := by
  have inj : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  unfold normFrac
  split_ifs with h0
  · simp only [GPoly.toPoly_nil, GPoly.toPoly_cons, M.sem_one, map_one, mul_zero, add_zero,
      map_zero, zero_div]
    refine ⟨?_, monic_one, isCoprime_zero_left.mpr isUnit_one⟩
    rcases Bool.or_eq_true _ _ ▸ h0 with h | h
    · rw [(GPoly.isZero_iff M _).mp h, map_zero, zero_div]
    · rw [(GPoly.isZero_iff M _).mp h, map_zero, div_zero]
  simp only [Bool.or_eq_true, not_or] at h0
  have hp : tp q.1 ≠ 0 := fun h ↦ h0.1 ((GPoly.isZero_iff M _).mpr h)
  have hd : tp q.2 ≠ 0 := fun h ↦ h0.2 ((GPoly.isZero_iff M _).mpr h)
  dsimp only
  set g := (GPoly.egcd O q.1 q.2).1
  obtain ⟨hgp, hgd⟩ := GPoly.egcd_dvd M q.1 q.2
  have hg : tp g ≠ 0 := fun h ↦ hp (zero_dvd_iff.mp (h ▸ hgp))
  have ea := GPoly.div_mul_of_dvd M q.1 g hg hgp
  have ed := GPoly.div_mul_of_dvd M q.2 g hg hgd
  set a := (GPoly.divMod O q.1 g).1
  set d := (GPoly.divMod O q.2 g).1
  have hd0 : tp d ≠ 0 := by rintro h; rw [h, zero_mul] at ed; exact hd ed
  have hlc := GPoly.leadingCoeff_toPoly M hd0
  set c := O.inv (GPoly.lead O (GPoly.trim O d))
  have hc : M.sem c = (tp d).leadingCoeff⁻¹ := by rw [M.sem_inv, hlc]
  have hc0 : M.sem c ≠ 0 := by rw [hc]; exact inv_ne_zero (leadingCoeff_ne_zero.mpr hd0)
  simp only [GPoly.toPoly_smul]
  refine ⟨?_, ?_, ?_⟩
  · have hC : φ (C (M.sem c)) ≠ 0 := (map_ne_zero_iff _ inj).mpr (C_ne_zero.mpr hc0)
    have hg' : φ (tp g) ≠ 0 := (map_ne_zero_iff _ inj).mpr hg
    have hd' : φ (tp d) ≠ 0 := (map_ne_zero_iff _ inj).mpr hd0
    rw [ea, ed]
    simp only [map_mul]
    field_simp
  · rw [hc]; exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀
      (leadingCoeff_ne_zero.mpr hd0))
  · have hcu : IsUnit (C (M.sem c)) := isUnit_C.mpr (Ne.isUnit hc0)
    rw [isCoprime_mul_unit_left hcu]
    refine isCoprime_of_dvd _ _ (fun h ↦ hd0 h.2) fun z hz _ hza hzd ↦ hz ?_
    have h1 : z * tp g ∣ tp q.1 := by rw [ea]; exact mul_dvd_mul_right hza _
    have h2 : z * tp g ∣ tp q.2 := by rw [ed]; exact mul_dvd_mul_right hzd _
    have h3 : z * tp g ∣ 1 * tp g := by rw [one_mul]; exact GPoly.dvd_egcd M q.1 q.2 h1 h2
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right hg).mp h3)

end VerifiedRisch
