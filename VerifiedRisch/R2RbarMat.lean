import VerifiedRisch.R2RbarDeriv

/-!
# The matrix of `δ` on `R̄` (W4, part 7)

With `E bᵢ′ = Σⱼ Mᵢⱼ bⱼ`, `w̃ᵢ′ = Σⱼ Dᵢⱼ w̃ⱼ` where `Dᵢⱼ = Mᵢⱼ t^(eᵢ−eⱼ)/E + [i = j] eᵢ w/t`; `Dᵢⱼ`
has no pole at infinity (`Dm_mem`) and `δ w̄ᵢ = Σⱼ Dᵢⱼ(∞) w̄ⱼ` (`rbarDeriv_basis_repr`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K]
  {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F] [IsFractionRing K[X] F]
  {L : Type*} [Field L] [Differential L] [Algebra K[X] L] [FaithfulSMul K[X] L] [Algebra F L]
  [IsScalarTower K[X] F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
  [Algebra K L] [IsScalarTower K K[X] L] {n : ℕ} (N : ND K F L n)
  (w : K[X]) (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
  (hw : w.natDegree ≤ 1) (E : K[X]) (hE : E ≠ 0) (Mx : Fin n → Fin n → K[X])
  (hEq : ∀ i, algebraMap K[X] L E * (N.b i)′ = ∑ j, algebraMap K[X] L (Mx i j) * N.b j)

namespace ND

/-- The coordinates of `w̃ᵢ′` in `w̃`. -/
noncomputable def Dm (i j : Fin n) : F :=
  algebraMap K[X] F (Mx i j) * tE K F ^ (N.e i - N.e j) / algebraMap K[X] F E +
    if j = i then (N.e i : F) * (algebraMap K[X] F w / tE K F) else 0

include hD hE hEq in
lemma wt_deriv (i : Fin n) :
    (N.wt i)′ = ∑ j, algebraMap F L (N.Dm w E Mx i j) * N.wt j := by
  classical
  have htL : tE K L ≠ 0 := tE_ne_zero
  have hEL : algebraMap K[X] L E ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hE
  have hmap : ∀ p, algebraMap F L (algebraMap K[X] F p) = algebraMap K[X] L p := fun p ↦
    (IsScalarTower.algebraMap_apply K[X] F L p).symm
  have hbi : (N.b i)′ = (algebraMap K[X] L E)⁻¹ * ∑ j, algebraMap K[X] L (Mx i j) * N.b j := by
    rw [← hEq, inv_mul_cancel_left₀ hEL]
  have hsplit : ∑ j, algebraMap F L (N.Dm w E Mx i j) * N.wt j =
      ∑ j, algebraMap F L (algebraMap K[X] F (Mx i j) * tE K F ^ (N.e i - N.e j) /
        algebraMap K[X] F E) * N.wt j +
        algebraMap F L ((N.e i : F) * (algebraMap K[X] F w / tE K F)) * N.wt i := by
    simp only [Dm, map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  rw [hsplit]
  simp only [wt, map_mul, map_div₀, map_zpow₀, tE_tower, hmap, map_intCast]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_zpow htL, tE_deriv w hD, hbi,
    Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (by ring)
  have : tE K L ^ (N.e i - N.e j) * tE K L ^ N.e j = tE K L ^ N.e i := by
    rw [← zpow_add₀ htL]; congr 1; ring
  rw [← this]; field_simp

include hD hw hE hEq in
lemma Dm_mem (i j : Fin n) : N.Dm w E Mx i j ∈ infRing K F := by
  obtain ⟨c, hc, hcx⟩ := N.coords (x := (N.wt i)′)
    (intInf_deriv F w hD hw _ (N.wt_mem i))
  have := congrFun (N.coords_unique (hcx.symm.trans (N.wt_deriv w hD E hE Mx hEq i))) j
  rw [← this]; exact hc j

include hD hw hE hEq in
/-- **The matrix of `δ` on `R̄`**: `δ w̄ᵢ = Σⱼ Dᵢⱼ(∞) w̄ⱼ`. -/
theorem rbarDeriv_basis_repr (i j : Fin n) :
    N.rbarBasis.repr (rbarDeriv F w hD hw (N.rbarBasis i)) j = infVal K (N.Dm w E Mx i j) := by
  rw [N.rbarBasis_apply, rbarDeriv_mk F w hD hw]
  exact N.repr_mk (y := oDeriv F w hD hw ⟨N.wt i, N.wt_mem i⟩)
    (fun j ↦ N.Dm_mem w hD hw E hE Mx hEq i j) (N.wt_deriv w hD E hE Mx hEq i) j

end ND

end VerifiedRisch.R2
