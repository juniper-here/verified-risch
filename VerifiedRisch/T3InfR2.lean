import VerifiedRisch.T3Bridge
import VerifiedRisch.T3BasisInf
import VerifiedRisch.R2PrincComplete
import VerifiedRisch.R2InfDeg

/-!
# Round 2's basis meets RTB's conditions at infinity (milestone 2, T3a)

For a basis `wᵢ` of the functions with no finite pole that is normal at infinity with
exponents `eᵢ` (`normBasis_spec`):

* every `eᵢ ≤ 0` (`Setup.es_nonpos`): otherwise `wᵢ` and `t wᵢ` have no pole anywhere, so both
  are algebraic over `K`, and so is `t`;
* with `δᵢ = −eᵢ`, RTB's pole bounds (`Setup.poleBd_rowB`) and independence of leading terms
  (`Setup.indepInf_rowB`) hold along every split fibre above infinity.
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  (fs : Row α) (S : Setup M θ k fs)
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]

/-- `y wᵢ` is integral at infinity when `y t^(-eᵢ)` has no pole there. -/
lemma intInf_wv_basis (o : Ord α) (es : List ℤ)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F) (i : Fin (k + 1)) (y : F)
    (hy : y * tE K F ^ (-es.getD i 0) ∈ infRing K F) :
    IntInf K L (algebraMap F L y * wv M θ k o i) := by
  classical
  have h := (hnorm (Pi.single i y)).2 fun j ↦ by
    by_cases hj : j = i
    · subst hj; rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, zero_mul]; exact zero_mem _
  rwa [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero,
    zero_mul]) (by simp), Pi.single_eq_same] at h

/-- No pole anywhere ⇒ algebraic over `K`. -/
lemma Setup.isIntegral_K_of_intInf (v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
    (hfin : IsIntegral K[X] (v : L)) (hinf : IntInf K L (v : L)) : IsIntegral K (v : L) :=
  S.isIntegral_of_reg v hfin fun β ↦ S.ord_nonneg_of_intInf fs β v hinf

include S in
/-- **The exponents of a normal basis are `≤ 0`.** -/
theorem Setup.es_nonpos (o : Ord α) (es : List ℤ)
    (hO : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
    (hli : LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i)) (i : Fin (k + 1)) :
    es.getD i 0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hint : ∀ c : K[X], IsIntegral K[X] (algebraMap K[X] L c * wv M θ k o i) := fun c ↦ by
    rw [← hO, ← Algebra.smul_def]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
  have hreg : ∀ n : ℕ, n ≤ 1 → IsIntegral K (algebraMap K[X] L (X ^ n) * wv M θ k o i) := by
    intro n hn
    have hinf := intInf_wv_basis F o es hnorm i (tE K F ^ n) (by
      rw [← zpow_natCast, ← zpow_add₀ tE_ne_zero, tE_zpow_mem_infRing_iff]; omega)
    rw [map_pow, tE_tower, tE, ← map_pow] at hinf
    exact S.isIntegral_K_of_intInf fs ⟨_, mul_mem (S.alg_mem fs _) (S.wv_mem fs o i)⟩
      (hint _) hinf
  have h0 := hreg 0 (by omega)
  have h1 := hreg 1 le_rfl
  rw [pow_zero, map_one, one_mul] at h0
  rw [pow_one] at h1
  have hw0 : wv M θ k o i ≠ 0 := hli.ne_zero i
  apply S.not_isIntegral_t
  have hinv : IsIntegral K (wv M θ k o i)⁻¹ :=
    isAlgebraic_iff_isIntegral.1 (IsAlgebraic.inv_iff.2 h0.isAlgebraic)
  have := h1.mul hinv
  rwa [mul_assoc, mul_inv_cancel₀ hw0, mul_one] at this

include S in
/-- **RTB's pole bounds above infinity**, with `δᵢ = −eᵢ`. -/
theorem Setup.poleBd_rowB (o : Ord α) (es : List ℤ)
    (hO : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
    (hli : LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i))
    (τ : (S.curve fs).InfSys) :
    CurveData.PoleBd τ (fun j ↦ rowB M k (o.2.getD j [])) (toPoly M o.1)
      (fun j ↦ (-(es.getD j 0)).toNat) := by
  have hn : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  refine (S.curve fs).poleBd_of_allBranches K τ _ _ _ fun β j ↦ ?_
  have hj : (j : ℕ) < k + 1 := hn ▸ j.2
  have he := S.es_nonpos fs F o es hO hnorm hli ⟨j, hj⟩
  have hw := intInf_wv_basis F o es hnorm ⟨j, hj⟩ (tE K F ^ es.getD j 0) (by
    rw [← zpow_add₀ tE_ne_zero, add_neg_cancel, zpow_zero]; exact one_mem _)
  rw [map_zpow₀, tE_tower] at hw
  have := S.wvF_lowerBd fs β o (es.getD j 0) j hw
  rw [show S.wvF fs o j = (S.curve fs).fnWQ (rowB M k (o.2.getD j [])) (toPoly M o.1) from
    Subtype.ext (S.coe_fnWQ_rowB fs o j).symm] at this
  convert this using 1
  simp only at he
  rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]
  ring

include S in
/-- **RTB's independence of leading terms above infinity**, with `δᵢ = −eᵢ`. -/
theorem Setup.indepInf_rowB (o : Ord α) (es : List ℤ)
    (hO : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
    (hli : LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i))
    (τ : (S.curve fs).InfSys) :
    CurveData.IndepInf τ (fun j ↦ rowB M k (o.2.getD j [])) (toPoly M o.1)
      (fun j ↦ (-(es.getD j 0)).toNat) := by
  have hn : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  refine (S.curve fs).indepInf_of_allBranches (AlgebraicClosure K) τ _ _ _ fun c hc ↦ ?_
  have hv := S.intInf_of_regInf (AlgebraicClosure K) _ hc
  set δ : Fin (k + 1) → ℕ := fun i ↦ (-(es.getD i 0)).toNat with hδ
  set y : Fin (k + 1) → F := fun i ↦ algebraMap K[X] F (Polynomial.C (c (finCongr hn.symm i))) *
    tE K F * (tE K F ^ δ i)⁻¹ with hy
  have hcoe : ∀ P : K[X], (((S.curve fs).polyF P : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) : L) =
      algebraMap K[X] L P := fun P ↦ ((S.curve fs).coe_polyF P).trans (aeval_t P)
  rw [IntermediateField.coe_mul, IntermediateField.coe_sum, Finset.mul_sum] at hv
  have hsum : ∑ i, algebraMap F L (y i) * wv M θ k o i = ∑ j : Fin (S.curve fs).F.natDegree,
      ((S.curve fs).polyF X : L) * ((((S.curve fs).polyF (Polynomial.C (c j)) *
        ((S.curve fs).polyF X)⁻¹ ^ (-(es.getD j 0)).toNat *
          (S.curve fs).fnWQ (rowB M k (o.2.getD j [])) (toPoly M o.1) :
            K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) : L)) := by
    refine Fintype.sum_equiv (finCongr hn.symm) _ _ fun i ↦ ?_
    simp only [IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_inv,
      hcoe, S.coe_fnWQ_rowB, hy, map_mul, map_inv₀, map_pow, tE_tower,
      ← IsScalarTower.algebraMap_apply]
    simp only [tE, finCongr_apply, Fin.val_cast, hδ, inv_pow]
    ring
  rw [← hsum] at hv
  have h := (hnorm y).1 hv
  funext j
  have hj := h (finCongr hn j)
  have he := S.es_nonpos fs F o es hO hnorm hli (finCongr hn j)
  have hyj : y (finCongr hn j) * tE K F ^ (-es.getD (finCongr hn j) 0) =
      algebraMap K[X] F (Polynomial.C (c j)) * tE K F := by
    rw [hy]
    simp only
    rw [show -es.getD (finCongr hn j) 0 = ((δ (finCongr hn j) : ℕ) : ℤ) by
      rw [hδ]; simp only; rw [Int.toNat_of_nonneg (by omega)], zpow_natCast, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ tE_ne_zero), mul_one]
    rfl
  rw [hyj] at hj
  by_contra hcj
  apply tE_pow_not_mem (K := K) (E := F) one_pos
  have hinv : algebraMap K[X] F (Polynomial.C (c j)⁻¹) ∈ infRing K F := by
    rw [← zMap_C]; exact zMap_mem_infRing _
  have := mul_mem hinv hj
  rwa [← mul_assoc, ← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hcj, Polynomial.C_1,
    map_one, one_mul, ← pow_one (tE K F)] at this

end VerifiedRisch.R2
