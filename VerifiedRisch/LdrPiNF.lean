import VerifiedRisch.LdrPiRoot
import RischTragerBronstein.Algebraic.NumField
import RischTragerBronstein.Computable.RDEPoly

/-!
# The normalized trace on a computable number field

For `c` in `ℚ[z]/(M)` (`M` irreducible, codes as in `NFC`), `trNF M c` is computed from the remainder
of `c·M′` modulo `M`: its coefficient of `z^{n−1}`, divided by `lc(M)` and `n = deg M`. It equals the
normalized trace `π` (`piQf`) of the image of `c` under any embedding into an algebraically closed
field (`piQf_aeval_nf`).
-/

open Polynomial CPoly

namespace VerifiedRisch

/-- **The normalized trace over `ℚ`, computed.** -/
def trNF (M c : CPoly ℚ) : ℚ :=
  (NFC.norm M (CPoly.mul c (CPoly.deriv M))).getD ((trim M).length - 1 - 1) 0 /
    lead (trim M) / ((trim M).length - 1 : ℕ)

lemma trNF_eq (M c : CPoly ℚ) [Fact (Irreducible (toPoly M))] :
    trNF M c = trPoly (toPoly M) (toPoly c) := by
  set P := toPoly M
  have hP0 : P ≠ 0 := (Fact.out : Irreducible P).ne_zero
  have hne : trim M ≠ [] := fun h ↦ hP0 ((trim_eq_nil_iff M).1 h)
  obtain ⟨hdeg, hco, -⟩ := natDegree_toPoly_of_trim_ne_nil hne
  have hlc : P.leadingCoeff = lead (trim M) := by
    rw [leadingCoeff, hdeg]; exact hco
  have hmon : (P * C P.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hP0
  have hlc0 : P.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hP0)
  set N := toPoly (NFC.norm M (CPoly.mul c (CPoly.deriv M)))
  have hN : P ∣ N - toPoly c * derivative P := by
    have := NFC.norm_dvd M (CPoly.mul c (CPoly.deriv M))
    simpa using this
  have hNd : N.degree < P.degree := NFC.norm_degree M _
  have hmod : (toPoly c * derivative (P * C P.leadingCoeff⁻¹)) %ₘ (P * C P.leadingCoeff⁻¹)
      = C P.leadingCoeff⁻¹ * N := by
    rw [modByMonic_eq_of_dvd_sub hmon (p₂ := C P.leadingCoeff⁻¹ * N), (modByMonic_eq_self_iff
      hmon).2]
    · rw [degree_C_mul hlc0, degree_mul_C hlc0]; exact hNd
    · obtain ⟨q, hq⟩ := hN
      refine ⟨-q, ?_⟩
      rw [derivative_mul, derivative_C, mul_zero, add_zero]
      linear_combination (-C P.leadingCoeff⁻¹) * hq
  rw [trNF, trPoly, hmod, coeff_C_mul, hdeg, ← hlc, ← coeff_toPoly]
  ring

/-- **`π` of an element of a number field `ℚ[z]/(M)`, at any root.** -/
theorem piQf_aeval_nf (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] {A : Type*} [Field A]
    [CharZero A] [IsAlgClosed A] (δ : A) (hδ : aeval δ (toPoly M) = 0) (c : CPoly ℚ) :
    piQf (aeval δ (toPoly c)) = trNF M c := by
  rw [trNF_eq, piQf_aeval Fact.out δ hδ]

end VerifiedRisch
