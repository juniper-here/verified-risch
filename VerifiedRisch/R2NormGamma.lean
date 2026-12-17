import VerifiedRisch.R2NormCodeB
import VerifiedRisch.R2InfRing

/-!
# A basis normal at infinity: the order of `γ` at infinity (milestone 2, step 4e)

`zval_spec`: `zval` is the order of vanishing at `0`. `gamma_eq`: `γ = d∞(1/t) t^E / D(t)` is
`t^(E - a - deg D)` times a unit at infinity (`a` the order of `d∞` at `0`).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

/-- **`zval` is the order of vanishing at `0`.** -/
lemma zval_spec (d : GPoly α) (hd : toPoly M d ≠ 0) :
    ∃ q : K[X], toPoly M d = X ^ zval O d * q ∧ q.coeff 0 ≠ 0 := by
  induction d with
  | nil => simp at hd
  | cons a d ih =>
    cases ha : O.isZero a
    · refine ⟨toPoly M (a :: d), by simp [zval, ha], ?_⟩
      rw [toPoly_cons, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
      intro h0
      rw [(M.isZero_iff _).2 h0] at ha
      exact absurd ha (by decide)
    · have h0 : M.sem a = 0 := (M.isZero_iff _).1 ha
      have hd' : toPoly M d ≠ 0 := by
        intro h; apply hd; rw [toPoly_cons, h0, h, C_0, mul_zero, add_zero]
      obtain ⟨q, hq, hq0⟩ := ih hd'
      have hz : zval O (a :: d) = zval O d + 1 := by simp [zval, ha]
      refine ⟨q, ?_, hq0⟩
      rw [hz, toPoly_cons, h0, C_0, zero_add, hq, pow_succ]
      ring

variable {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]

/-- **`γ = t^(E - a - deg D) u`**, `u` a unit at infinity. -/
lemma gamma_eq (E a : ℕ) (q D : K[X]) (hD : D ≠ 0) :
    zMap K F (X ^ a * q) * tE K F ^ E / algebraMap K[X] F D =
      tE K F ^ ((E : ℤ) - a - D.natDegree) * (zMap K F q * (zMap K F (reflect D.natDegree D))⁻¹) := by
  have ht : tE K F ≠ 0 := tE_ne_zero
  have hr : zMap K F (reflect D.natDegree D) ≠ 0 :=
    zMap_ne_zero (fun h ↦ hD (by simpa using congrArg (reflect D.natDegree) h))
  rw [← zMap_reflect D.natDegree D le_rfl, map_mul, map_pow, zMap_X, Ring.inverse_eq_inv',
      zpow_sub₀ ht, zpow_sub₀ ht,
    zpow_natCast, zpow_natCast, zpow_natCast, inv_pow]
  field_simp

lemma unit_coeff_zero (D : K[X]) (hD : D ≠ 0) : (reflect D.natDegree D).coeff 0 ≠ 0 := by
  rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]; exact leadingCoeff_ne_zero.2 hD

/-- `u = q(z) / D̃(z)` is a unit at infinity. -/
lemma unit_mem (q D : K[X]) (hq : q.coeff 0 ≠ 0) (hD : D ≠ 0) :
    zMap K F q * (zMap K F (reflect D.natDegree D))⁻¹ ≠ 0 ∧
      zMap K F q * (zMap K F (reflect D.natDegree D))⁻¹ ∈ infRing K F ∧
      (zMap K F q * (zMap K F (reflect D.natDegree D))⁻¹)⁻¹ ∈ infRing K F := by
  have hr := unit_coeff_zero D hD
  refine ⟨mul_ne_zero (zMap_ne_zero (ne_zero_of_coeff hq))
    (inv_ne_zero (zMap_ne_zero (ne_zero_of_coeff hr))), Subring.mul_mem _ (zMap_mem_infRing _)
      (inv_zMap_mem_infRing hr), ?_⟩
  rw [mul_inv, inv_inv, mul_comm]
  exact Subring.mul_mem _ (zMap_mem_infRing _) (inv_zMap_mem_infRing hq)

end VerifiedRisch.R2
