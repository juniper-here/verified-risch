import VerifiedRisch.T3NormRed
import VerifiedRisch.R2LogHaltDisc

/-!
# The cover polynomial of the reduced normalized basis (N7b, step 5)

For a representation `(Dk, Bk)` of Round 2's basis with no common root of `Dk` and the `Bk l`
(`l ≠ i₀`, the index of the constant function), the roots of `normD Dk` are roots of the curve's
discriminant, and the roots of the coefficient determinant are roots of `normD Dk`. So RTB's cover
polynomial `disc · D · det` has all its roots among those of `disc`.
-/

open Polynomial Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech

variable {α K : Type*} [Field K] [CharZero K] [DecidableEq K] [Differential K] {O : COps α}
  {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  (fs : Row α) (S : Setup M θ k fs)
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]
variable (o : Ord α) (es : List ℤ) (hO : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x)
  (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
  (hli : LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i))
variable (Dk : K[X]) (Bk : Fin (S.curve fs).F.natDegree → K[X][X])
  (hfnk : ∀ j, (S.curve fs).fnWQ (Bk j) Dk =
    (S.curve fs).fnWQ (S.rB fs o j) (toPoly M o.1))

include S in
lemma Setup.isIntegral_theta : IsIntegral K[X] θ := by
  refine ⟨curveF M k fs, curveF_monic fs, ?_⟩
  have h := (S.curve fs).root
  change eval θ (Polynomial.map (aeval (algebraMap K[X] L X)).toRingHom (curveF M k fs)) = 0 at h
  rw [map_aeval_t] at h
  exact h

include hO hnorm hli hfnk in
/-- **The cover of the normalized reduced basis.** -/
theorem Setup.cover_red (hDk : Dk ≠ 0)
    (hdegk : ∀ j, (Bk j).natDegree < (S.curve fs).F.natDegree) (τ : (S.curve fs).InfSys)
    (i₀ : Fin (S.curve fs).F.natDegree) (hi₀ : es.getD i₀ 0 = 0)
    (hcop : ∀ z : K, Dk.IsRoot z → ∃ l : Fin (S.curve fs).F.natDegree, l ≠ i₀ ∧
      ∃ i, ((Bk l).coeff i).eval z ≠ 0) :
    (∀ z, (CurveData.normD Dk).IsRoot z → (S.curve fs).discR.IsRoot z) ∧
    ∀ z, (CurveData.coeffMat (CurveData.normB Bk Dk i₀)).det.IsRoot z →
      (CurveData.normD Dk).IsRoot z := by
  have hn : (S.curve fs).F.natDegree = k + 1 := curveF_natDegree fs
  obtain ⟨a, ha, hai⟩ := S.fnWQ_rowB_const fs F o es hO hnorm τ (finCongr hn i₀) hi₀
    (hli.ne_zero _)
  have hfn0 := CurveData.fnWQ_normB Bk Dk i₀ hDk a ha ((hfnk i₀).trans hai)
  have hfn : ∀ j, (S.curve fs).fnWQ (CurveData.normB Bk Dk i₀ j) (CurveData.normD Dk) =
      (S.curve fs).polyF (Polynomial.C (CurveData.normc a j)) *
        (S.curve fs).fnWQ (S.rB fs o (Equiv.swap (S.curve fs).idx0 i₀ j)) (toPoly M o.1) :=
    fun j ↦ by rw [hfn0 j, hfnk]
  set e := Equiv.swap (S.curve fs).idx0 i₀ with he
  set D' := CurveData.normD Dk with hD'def
  have hD' : D' ≠ 0 := CurveData.normD_ne_zero _ hDk
  have hxD : aeval (S.curve fs).x D' ≠ 0 := CurveData.aeval_x_ne_zero₀ (S := S.curve fs) hD'
  have hx : ∀ p : K[X], aeval (S.curve fs).x p = algebraMap K[X] L p := fun p ↦ by
    rw [Setup.curve_x, aeval_t]
  have hev : ∀ j, (S.curve fs).evXY (CurveData.normB Bk Dk i₀ j) =
      algebraMap K[X] L (Polynomial.C (CurveData.normc a j)) * wv M θ k o (e j) *
        aeval (S.curve fs).x D' := fun j ↦ by
    have h1 := congrArg Subtype.val (hfn j)
    rw [CurveData.coe_fnWQ, IntermediateField.coe_mul, CurveData.coe_polyF, aeval_C,
      show ((S.curve fs).fnWQ (S.rB fs o (e j)) (toPoly M o.1) : L) = wv M θ k o (e j) from
        S.coe_fnWQ_rowB fs o _, IsScalarTower.algebraMap_apply K K[X] L] at h1
    have h2 := congrArg (· * aeval (S.curve fs).x D') h1
    simp only [mul_assoc, inv_mul_cancel₀ hxD, mul_one] at h2
    rw [h2, Polynomial.algebraMap_eq, mul_assoc]
  have hdegn := CurveData.natDegree_normB (S := S.curve fs) (B := Bk) Dk i₀ hdegk
  constructor
  · intro z hz
    have hz' : Dk.IsRoot z := by
      have : (Dk * Polynomial.C Dk.leadingCoeff⁻¹).IsRoot z := hz
      rw [IsRoot, eval_mul, eval_C] at this
      exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero (leadingCoeff_ne_zero.2 hDk))
    refine CurveData.root_of_den_root (S := S.curve fs) (CurveData.normB Bk Dk i₀) D' hD' hdegn
      (fun j ↦ ?_) (fun z hz ↦ ?_) hz
    · -- integrality of the normalized function
      have hint : IsIntegral K[X] (((S.curve fs).fnWQ (CurveData.normB Bk Dk i₀ j) D' :
          K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯) : L) := by
        rw [CurveData.coe_fnWQ, hev, mul_assoc, mul_inv_cancel₀ hxD, mul_one]
        refine IsIntegral.mul isIntegral_algebraMap ((hO _).1 (Submodule.subset_span
          ⟨⟨e j, hn ▸ (e j).2⟩, rfl⟩))
      obtain ⟨Mp, hMp, hMpz⟩ := hint
      refine ⟨Mp, hMp, ?_⟩
      change eval _ (Polynomial.map (aeval (algebraMap K[X] L X)).toRingHom Mp) = 0
      rw [map_aeval_t]
      exact hMpz
    · have hzD : Dk.IsRoot z := by
        have : (Dk * Polynomial.C Dk.leadingCoeff⁻¹).IsRoot z := hz
        rw [IsRoot, eval_mul, eval_C] at this
        exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero (leadingCoeff_ne_zero.2 hDk))
      obtain ⟨l, hl, i, hne⟩ := hcop z hzD
      refine ⟨e l, i, ?_⟩
      have hel : e l ≠ (S.curve fs).idx0 := fun h ↦ hl (by
        have := congrArg e h
        rw [he, Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact this)
      show eval z ((CurveData.normB Bk Dk i₀ (e l)).coeff i) ≠ 0
      unfold CurveData.normB
      simp only [hel, if_false]
      have hee : e (e l) = l := Equiv.swap_apply_self _ _ _
      rw [hee, coeff_mul_C, eval_mul, eval_C]
      exact mul_ne_zero hne (inv_ne_zero (leadingCoeff_ne_zero.2 hDk))
  · intro z hz
    -- the powers of `θ` are combinations of the normalized functions
    have hθi : ∀ i : Fin (S.curve fs).F.natDegree, ∃ c : Fin (k + 1) → K[X],
        θ ^ (i : ℕ) = ∑ r, algebraMap K[X] L (c r) * wv M θ k o r := fun i ↦ by
      have hint : IsIntegral K[X] (θ ^ (i : ℕ)) := (S.isIntegral_theta fs).pow _
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).1 ((hO _).2 hint)
      exact ⟨c, by rw [← hc]; simp only [Algebra.smul_def]⟩
    choose cc hcc using hθi
    set m : Matrix (Fin (S.curve fs).F.natDegree) (Fin (S.curve fs).F.natDegree) K[X] :=
      Matrix.of fun i j ↦ cc i (finCongr hn (e j)) * Polynomial.C (CurveData.normc a j)⁻¹ with hm
    have hdet := CurveData.det_mul_det (S := S.curve fs) (CurveData.normB Bk Dk i₀) D' hdegn m
      (fun i ↦ by
        rw [Setup.curve_y, hcc i]
        simp only [hev, hm, Matrix.of_apply, map_mul, hx]
        rw [Finset.mul_sum]
        have h1 : ∀ j, algebraMap K[X] L (cc i (finCongr hn (e j))) *
            algebraMap K[X] L (Polynomial.C (CurveData.normc a j)⁻¹) *
            (algebraMap K[X] L (Polynomial.C (CurveData.normc a j)) * wv M θ k o (e j) *
              algebraMap K[X] L D') = algebraMap K[X] L D' *
            (algebraMap K[X] L (cc i (finCongr hn (e j))) * wv M θ k o (e j)) := fun j ↦ by
          have : algebraMap K[X] L (Polynomial.C (CurveData.normc a j)⁻¹) *
              algebraMap K[X] L (Polynomial.C (CurveData.normc a j)) = 1 := by
            rw [← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ (CurveData.normc_ne_zero ha j)]
            simp
          calc _ = (algebraMap K[X] L (Polynomial.C (CurveData.normc a j)⁻¹) *
              algebraMap K[X] L (Polynomial.C (CurveData.normc a j))) *
              (algebraMap K[X] L (cc i (finCongr hn (e j))) * wv M θ k o (e j)) *
              algebraMap K[X] L D' := by ring
            _ = _ := by rw [this]; ring
        rw [Finset.sum_congr rfl fun j _ ↦ h1 j]
        calc ∑ r : Fin (k + 1), algebraMap K[X] L D' *
              (algebraMap K[X] L (cc i r) * wv M θ k o (r : ℕ))
            = ∑ j : Fin (S.curve fs).F.natDegree, algebraMap K[X] L D' *
                (algebraMap K[X] L (cc i (finCongr hn j)) * wv M θ k o (j : ℕ)) :=
              (Fintype.sum_equiv (finCongr hn) _ _ fun _ ↦ rfl).symm
          _ = ∑ j : Fin (S.curve fs).F.natDegree, algebraMap K[X] L D' *
                (algebraMap K[X] L (cc i (finCongr hn (e j))) *
                  wv M θ k o ((e j : Fin (S.curve fs).F.natDegree) : ℕ)) :=
              (Equiv.sum_comp e fun j ↦ algebraMap K[X] L D' *
                (algebraMap K[X] L (cc i (finCongr hn j)) * wv M θ k o (j : ℕ))).symm)
    have := congrArg (fun p : K[X] ↦ p.eval z) hdet
    simp only [eval_mul, eval_pow] at this
    have hz0 : ((CurveData.coeffMat (CurveData.normB Bk Dk i₀)).det).eval z = 0 := hz
    rw [hz0, mul_zero] at this
    exact pow_eq_zero_iff (by
      have := Nat.pos_of_ne_zero (S.curve fs).natDegree_F_ne_zero; omega) |>.1 this.symm

end VerifiedRisch.R2
