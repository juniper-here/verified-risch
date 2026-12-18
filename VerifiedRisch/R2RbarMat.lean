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
  {L : Type*} [CommRing L] [IsReduced L] [IsArtinianRing L] [Differential L] [Algebra K[X] L]
  [FaithfulSMul K[X] L] [NzUnit K L] [Algebra F L]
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

include hD in
/-- `(t^e)′ = e t^e (w/t)` in `L`, `t^e` taken in `F`. -/
lemma deriv_algTE (e : ℤ) : (algebraMap F L (tE K F ^ e))′ =
    (e : L) * algebraMap F L (tE K F ^ e) *
      (algebraMap K[X] L w * algebraMap F L (tE K F)⁻¹) := by
  have htF : tE K F ≠ 0 := tE_ne_zero
  have hti : algebraMap F L (tE K F) * algebraMap F L (tE K F)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ htF, map_one]
  have hT : (algebraMap F L (tE K F))′ = algebraMap K[X] L w := by
    rw [tE_tower, tE_deriv w hD]
  have hI : (algebraMap F L (tE K F)⁻¹)′ =
      -(algebraMap K[X] L w * algebraMap F L (tE K F)⁻¹ * algebraMap F L (tE K F)⁻¹) := by
    have := congrArg Differential.deriv hti
    rw [Derivation.leibniz, hT, smul_eq_mul, smul_eq_mul] at this
    simp only [Derivation.map_one_eq_zero] at this
    linear_combination (algebraMap F L (tE K F)⁻¹) * this -
      (algebraMap F L (tE K F)⁻¹)′ * hti
  induction e using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one₀ htF, map_mul, Derivation.leibniz, ih, hT, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination (-(algebraMap F L (tE K F ^ (i : ℤ)) * algebraMap K[X] L w)) * hti
  | pred i ih =>
    rw [zpow_sub_one₀ htF, map_mul, Derivation.leibniz, ih, hI,
      smul_eq_mul, smul_eq_mul]
    push_cast
    ring

include hD hE hEq in
lemma wt_deriv (i : Fin n) :
    (N.wt i)′ = ∑ j, algebraMap F L (N.Dm w E Mx i j) * N.wt j := by
  classical
  have hmap : ∀ p, algebraMap F L (algebraMap K[X] F p) = algebraMap K[X] L p := fun p ↦
    (IsScalarTower.algebraMap_apply K[X] F L p).symm
  have hEF : algebraMap K[X] F E ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hE
  have huE : algebraMap F L (algebraMap K[X] F E)⁻¹ * algebraMap K[X] L E = 1 := by
    rw [← hmap, ← map_mul, inv_mul_cancel₀ hEF, map_one]
  have hbi : (N.b i)′ = algebraMap F L (algebraMap K[X] F E)⁻¹ *
      ∑ j, algebraMap K[X] L (Mx i j) * N.b j := by
    rw [← hEq, ← mul_assoc, huE, one_mul]
  have hsplit : ∑ j, algebraMap F L (N.Dm w E Mx i j) * N.wt j =
      ∑ j, algebraMap F L (algebraMap K[X] F (Mx i j) * tE K F ^ (N.e i - N.e j) /
        algebraMap K[X] F E) * N.wt j +
        algebraMap F L ((N.e i : F) * (algebraMap K[X] F w / tE K F)) * N.wt i := by
    simp only [Dm, map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  rw [hsplit]
  simp only [wt, Derivation.leibniz, smul_eq_mul, deriv_algTE w hD, hbi]
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [map_mul, map_intCast, hmap, div_eq_mul_inv]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (by ring)
  have : algebraMap F L (tE K F ^ (N.e i - N.e j)) * algebraMap F L (tE K F ^ N.e j) =
      algebraMap F L (tE K F ^ N.e i) := by
    rw [← map_mul, ← zpow_add₀ tE_ne_zero]; congr 2; ring
  rw [← this]; ring

include hD hw hE hEq in
lemma Dm_mem (i j : Fin n) : N.Dm w E Mx i j ∈ infRing K F := by
  obtain ⟨c, hc, hcx⟩ := N.coords (x := (N.wt i)′)
    (intInf_deriv_red F w hD hw (N.wt_mem i))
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
