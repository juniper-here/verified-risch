import Mathlib
import VerifiedRisch.LdrBasic

/-!
# The residue annihilator

Pure algebra behind the residue step of the log-derivative test over `K(t)`. If every
irreducible factor `p` of `R` divides `r - c_p` for a rational `c_p`, then a monic rational
polynomial `F` of degree at most `deg R` has `R ∣ F(r)` (`exists_ratAnnihilator`). Conversely
any polynomial `P` with `p ∣ P(r)` vanishes at `c_p` (`eval_eq_zero_of_dvd_comp`), so the
`c_p` are among the rational roots of any such `P`.
-/

namespace VerifiedRisch

open Polynomial Differential

variable {K : Type*} [Field K]

/-- **A rational annihilator of `r` modulo `R`** of degree at most `deg R`. -/
theorem exists_ratAnnihilator [CharZero K] {r R : K[X]} (hR : R ≠ 0)
    (h : ∀ p : K[X], Irreducible p → p ∣ R → ∃ c : ℚ, p ∣ r - C (c : K)) :
    ∃ F : ℚ[X], F.Monic ∧ F.natDegree ≤ R.natDegree ∧
      R ∣ (F.map (algebraMap ℚ K)).comp r := by
  induction R using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hR
  | unit u hu => exact ⟨1, monic_one, by simp, hu.dvd⟩
  | mul a i ha hi ih =>
    obtain ⟨c, hc⟩ := h i hi (dvd_mul_right i a)
    obtain ⟨F, hFm, hFd, hFdvd⟩ :=
      ih ha fun p hp hpa ↦ h p hp (dvd_mul_of_dvd_right hpa i)
    refine ⟨(X - C c) * F, (monic_X_sub_C c).mul hFm, ?_, ?_⟩
    · rw [(monic_X_sub_C c).natDegree_mul hFm, natDegree_X_sub_C,
        natDegree_mul hi.ne_zero ha]
      have := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
      omega
    · rw [Polynomial.map_mul, mul_comp, Polynomial.map_sub, map_X, map_C, sub_comp, X_comp,
        C_comp, eq_ratCast]
      exact mul_dvd_mul hc hFdvd

/-- **A constant annihilator of `r` modulo `R`** of degree at most `deg R`, when every factor of
`R` divides `r - c` for a constant `c`. -/
theorem exists_constAnnihilator [Differential K] {r R : K[X]} (hR : R ≠ 0)
    (h : ∀ p : K[X], Irreducible p → p ∣ R → ∃ c : K, c′ = 0 ∧ p ∣ r - C c) :
    ∃ F : K[X], F.Monic ∧ F.natDegree ≤ R.natDegree ∧ (∀ j, (F.coeff j)′ = 0) ∧
      R ∣ F.comp r := by
  induction R using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hR
  | unit u hu =>
    refine ⟨1, monic_one, by simp, fun j ↦ ?_, hu.dvd⟩
    rw [coeff_one]; split_ifs <;> simp
  | mul a i ha hi ih =>
    obtain ⟨c, hc0, hc⟩ := h i hi (dvd_mul_right i a)
    obtain ⟨F, hFm, hFd, hFc, hFdvd⟩ :=
      ih ha fun p hp hpa ↦ h p hp (dvd_mul_of_dvd_right hpa i)
    refine ⟨(X - C c) * F, (monic_X_sub_C c).mul hFm, ?_, fun j ↦ ?_, ?_⟩
    · rw [(monic_X_sub_C c).natDegree_mul hFm, natDegree_X_sub_C,
        natDegree_mul hi.ne_zero ha]
      have := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
      omega
    · rw [sub_mul, coeff_sub, coeff_C_mul, map_sub, deriv_mul_eq_zero hc0 (hFc j), sub_zero]
      cases j with
      | zero => rw [coeff_X_mul_zero, map_zero]
      | succ j => rw [coeff_X_mul]; exact hFc j
    · rw [mul_comp, sub_comp, X_comp, C_comp]
      exact mul_dvd_mul hc hFdvd

/-- `P(r) - P(c)` is divisible by `r - c`. -/
theorem sub_dvd_comp_sub (P r : K[X]) (c : K) : r - C c ∣ P.comp r - C (P.eval c) := by
  have h := sub_dvd_eval_sub r (C c) (P.map C)
  rwa [eval_map, eval_map, ← comp, ← comp, comp_C] at h

/-- **Every residue is a root.** If `p` is not a unit, `p ∣ r - c` and `p ∣ P(r)`, then
`P(c) = 0`. -/
theorem eval_eq_zero_of_dvd_comp {p r P : K[X]} {c : K} (hp : ¬IsUnit p) (hc : p ∣ r - C c)
    (hP : p ∣ P.comp r) : P.eval c = 0 := by
  by_contra h0
  have h1 : p ∣ C (P.eval c) := by
    have := (dvd_sub hP (hc.trans (sub_dvd_comp_sub P r c)))
    rwa [sub_sub_cancel] at this
  exact hp (isUnit_of_dvd_unit h1 (isUnit_C.mpr (Ne.isUnit h0)))

end VerifiedRisch
