import VerifiedRisch.T3InfR2
import VerifiedRisch.T3NormGen

/-!
# Round 2's basis in RTB's normal shape (milestone 2, T3a)

Given a split fibre above infinity (`τ`), the constants of the function field are `K`, so:

* a basis function with exponent `eᵢ = 0` has no pole anywhere and is a nonzero constant
  (`Setup.fnWQ_rowB_const`);
* exactly one exponent is `0` (`Setup.exists_es_zero`, `Setup.es_zero_unique`): `1` is a
  combination `∑ pᵢ wᵢ` with `deg pᵢ ≤ eᵢ ≤ 0`, and two constants would be dependent.

So the normalization of `T3NormGen` applies, and the normalized basis meets RTB's local
conditions everywhere with `δ₀ = 0` and `δⱼ ≥ 1` otherwise (`Setup.normB_conds`).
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
variable (o : Ord α) (es : List ℤ) (hO : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x)
  (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
  (hli : LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i))

include S hO hnorm hli in
/-- **Some exponent is `0`.** -/
theorem Setup.exists_es_zero : ∃ i : Fin (k + 1), es.getD i 0 = 0 := by
  have h1 : (1 : L) ∈ ordOf M θ k o := (hO 1).2 isIntegral_one
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).1 h1
  have hi := (hnorm fun i ↦ algebraMap K[X] F (c i)).1 (by
    convert intInf_of_isIntegral (K := K) (x := (1 : L)) isIntegral_one using 1
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def])
  by_contra hne
  push Not at hne
  apply one_ne_zero (α := L)
  rw [← hc]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have he := S.es_nonpos fs F o es hO hnorm hli i
  rcases (poly_mul_mem_infRing_iff (c i) (es.getD i 0)).1 (hi i) with hp | hp
  · rw [hp, zero_smul]
  · exact absurd (by omega) (hne i)

include hO hnorm in
/-- **A basis function with exponent `0` is a nonzero constant.** -/
theorem Setup.fnWQ_rowB_const (τ : (S.curve fs).InfSys) (i : Fin (k + 1))
    (hi : es.getD i 0 = 0) (hw : wv M θ k o i ≠ 0) : ∃ a : K, a ≠ 0 ∧
      (S.curve fs).fnWQ (rowB M k (o.2.getD i [])) (toPoly M o.1) =
        (S.curve fs).polyF (Polynomial.C a) := by
  set u := (S.curve fs).fnWQ (rowB M k (o.2.getD i [])) (toPoly M o.1)
  have hu : (u : L) = wv M θ k o i := S.coe_fnWQ_rowB fs o i
  have hfin : IsIntegral K[X] (u : L) := hu ▸ (hO _).1 (Submodule.subset_span ⟨i, rfl⟩)
  have hinf : IntInf K L (u : L) := by
    have h1 : (1 : F) * tE K F ^ (-es.getD i 0) ∈ infRing K F := by
      rw [hi, neg_zero, zpow_zero, one_mul]; exact one_mem _
    have := intInf_wv_basis F o es hnorm i 1 h1
    rwa [map_one, one_mul, ← hu] at this
  have h := τ.eq_const_of_isIntegral u (S.isIntegral_K_of_intInf fs u hfin hinf)
  refine ⟨_, fun ha ↦ hw ?_, h⟩
  rw [ha, Polynomial.C_0, CurveData.polyF_zero] at h
  rw [← hu, h, ZeroMemClass.coe_zero]

include hO hnorm hli in
/-- **Only one exponent is `0`.** -/
theorem Setup.es_zero_unique (τ : (S.curve fs).InfSys) (i j : Fin (k + 1))
    (hi : es.getD i 0 = 0) (hj : es.getD j 0 = 0) : i = j := by
  by_contra hij
  have hcoe : ∀ l, ((S.curve fs).fnWQ (rowB M k (o.2.getD l [])) (toPoly M o.1) : L) =
    wv M θ k o l := fun l ↦ S.coe_fnWQ_rowB fs o l
  obtain ⟨a, ha, hai⟩ := S.fnWQ_rowB_const fs F o es hO hnorm τ i hi (hli.ne_zero i)
  obtain ⟨b, hb, hbj⟩ := S.fnWQ_rowB_const fs F o es hO hnorm τ j hj (hli.ne_zero j)
  have hC : ∀ c : K, algebraMap K[X] L (Polynomial.C c) = algebraMap K L c := fun c ↦
    (IsScalarTower.algebraMap_apply K K[X] L c).symm
  have hwi : wv M θ k o i = algebraMap K L a := by
    rw [← hcoe, hai, CurveData.coe_polyF, aeval_C]
  have hwj : wv M θ k o j = algebraMap K L b := by
    rw [← hcoe, hbj, CurveData.coe_polyF, aeval_C]
  have h := Fintype.linearIndependent_iff.1 hli
    (Pi.single i (Polynomial.C b) + Pi.single j (-Polynomial.C a)) (by
      simp only [Algebra.smul_def, Pi.add_apply, Pi.single_apply, map_add, add_mul,
        Finset.sum_add_distrib, apply_ite (algebraMap K[X] L), map_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_neg, hC, hwi, hwj, ← map_mul,
        neg_mul]
      rw [mul_comm b a, add_neg_cancel]) i
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero] at h
  exact hb (Polynomial.C_eq_zero.1 h)

/-- Round 2's numerators `rowB N_j`, indexed by the curve's degree. -/
noncomputable def Setup.rB (o : Ord α) : Fin (S.curve fs).F.natDegree → K[X][X] :=
  fun j ↦ rowB M k (o.2.getD j [])

/-- RTB's pole orders at infinity, `δⱼ = −eⱼ`. -/
def Setup.rδ (es : List ℤ) : Fin (S.curve fs).F.natDegree → ℕ := fun j ↦ (-(es.getD j 0)).toNat

include hO hnorm hli in
/-- **The normalized Round 2 basis meets RTB's local conditions everywhere**, with `B₀ = D`,
`D` monic, `δ₀ = 0` and `δⱼ ≥ 1` otherwise. `i₀` is the index with exponent `0`. -/
theorem Setup.normB_conds (hD : toPoly M o.1 ≠ 0) (τ : (S.curve fs).InfSys)
    (i₀ : Fin (S.curve fs).F.natDegree) (hi₀ : es.getD i₀ 0 = 0) :
    (∀ σ : (S.curve fs).LocSys,
      CurveData.RegAt σ (CurveData.normB (S.rB fs o) (toPoly M o.1) i₀)
        (CurveData.normD (toPoly M o.1)) ∧
      CurveData.IndepAt σ (CurveData.normB (S.rB fs o) (toPoly M o.1) i₀)
        (CurveData.normD (toPoly M o.1))) ∧
    (∀ τ' : (S.curve fs).InfSys,
      CurveData.PoleBd τ' (CurveData.normB (S.rB fs o) (toPoly M o.1) i₀)
        (CurveData.normD (toPoly M o.1)) (CurveData.normδ i₀ (S.rδ fs es)) ∧
      CurveData.IndepInf τ' (CurveData.normB (S.rB fs o) (toPoly M o.1) i₀)
        (CurveData.normD (toPoly M o.1)) (CurveData.normδ i₀ (S.rδ fs es))) ∧
    (CurveData.normD (toPoly M o.1)).Monic ∧
    CurveData.normB (S.rB fs o) (toPoly M o.1) i₀ (S.curve fs).idx0 =
      Polynomial.C (CurveData.normD (toPoly M o.1)) ∧
    CurveData.normδ i₀ (S.rδ fs es) (S.curve fs).idx0 = 0 ∧
    ∀ j, j ≠ (S.curve fs).idx0 → 1 ≤ CurveData.normδ i₀ (S.rδ fs es) j := by
  have hn : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  obtain ⟨a, ha, hai⟩ := S.fnWQ_rowB_const fs F o es hO hnorm τ (finCongr hn i₀) hi₀
    (hli.ne_zero _)
  have hfn := CurveData.fnWQ_normB (S.rB fs o) (toPoly M o.1) i₀ hD a ha hai
  have hpos : ∀ j, j ≠ i₀ → 1 ≤ S.rδ fs es j := fun j hj ↦ by
    have he := S.es_nonpos fs F o es hO hnorm hli (finCongr hn j)
    have hne : es.getD j 0 ≠ 0 := fun h0 ↦ hj ((finCongr hn).injective
      (S.es_zero_unique fs F o es hO hnorm hli τ _ _ h0 hi₀))
    simp only [Setup.rδ]
    simp only [finCongr_apply, Fin.val_cast] at he
    omega
  refine ⟨fun σ ↦ ?_, fun τ' ↦ ?_, CurveData.normD_monic _ hD, CurveData.normB_idx0 _ _ _, ?_,
    CurveData.one_le_normδ i₀ _ hpos⟩
  · have h := S.regAt_indepAt fs o hO hli σ
    exact ⟨CurveData.regAt_reindex _ _ hfn σ h.1,
      CurveData.indepAt_reindex _ _ hfn (CurveData.normc_ne_zero ha) σ h.2⟩
  · exact ⟨CurveData.poleBd_reindex _ _ hfn τ' (fun _ ↦ rfl)
      (S.poleBd_rowB fs F o es hO hnorm hli τ'),
      CurveData.indepInf_reindex _ _ hfn (CurveData.normc_ne_zero ha) τ' (fun _ ↦ rfl)
        (S.indepInf_rowB fs F o es hO hnorm hli τ')⟩
  · rw [CurveData.normδ_idx0]
    simp only [Setup.rδ, hi₀, neg_zero, Int.toNat_zero]

end VerifiedRisch.R2
