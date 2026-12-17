import VerifiedRisch.R2RedInf
import VerifiedRisch.R2InfMBound

/-!
# Seidenberg's bound on the derivation matrix for a reduced `L` (milestone H4)

`mat_deg_bound_red` and `derivMat_degBound_red`: `mat_deg_bound` and `derivMat_degBound` with `L`
reduced. The derivative of `t^e` (`e : ℤ`, an element of `F`) is computed in every factor field,
the rest is linear algebra in `L`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {L : Type*} [CommRing L] [IsReduced L]
  [Algebra K[X] L] [Differential L] [IsArtinianRing L] [FaithfulSMul K[X] L] [NzUnit K L]
  (F : Type*) [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F] [IsFractionRing K[X] F]
  [Algebra F L] [IsScalarTower K[X] F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]

include F in
/-- The derivative of `t^e` in `L`, for `t′ = w`. -/
lemma deriv_tE_zpow (w : K[X])
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p)) (e : ℤ) :
    (algebraMap F L (tE K F ^ e))′ =
      algebraMap F L ((e : F) * tE K F ^ e * (algebraMap K[X] F w / tE K F)) := by
  refine eq_of_forall_mk _ _ fun I ↦ ?_
  have := Fac.faithfulSMul I F K[X]
  have h0 : tE K (Fac L I) ≠ 0 := tE_ne_zero
  have e1 : ∀ x : F, Fac.mk I (algebraMap F L x) = algebraMap F (Fac L I) x := fun _ ↦ rfl
  change Fac.mk I _ = Fac.mk I _
  rw [← Fac.deriv_mk, e1, e1]
  have htd : (tE K (Fac L I))′ = algebraMap K[X] (Fac L I) w := by
    rw [tE, hD_fac w hD I, implicitDeriv_X]
  simp only [map_mul, map_div₀, map_zpow₀, map_intCast, tE_tower, ← IsScalarTower.algebraMap_apply]
  rw [deriv_zpow h0, htd]

include F in
/-- **Seidenberg's bound on the derivation matrix, for a reduced `L`.** -/
theorem mat_deg_bound_red (w : K[X])
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p))
    (hw : w.natDegree ≤ 1) {n : ℕ} (wv : Fin n → L) (es : Fin n → ℤ)
    (hnorm : ∀ y : Fin n → F, IntInf K L (∑ i, algebraMap F L (y i) * wv i) ↔
      ∀ i, y i * tE K F ^ (-es i) ∈ infRing K F)
    (E : K[X]) (hE : E ≠ 0) (Mx : Fin n → Fin n → K[X])
    (hEq : ∀ i, algebraMap K[X] L E * (wv i)′ = ∑ j, algebraMap K[X] L (Mx i j) * wv j)
    (i j : Fin n) : Mx i j = 0 ∨ ((Mx i j).natDegree : ℤ) ≤ E.natDegree + es j - es i := by
  classical
  set tF := tE K F
  have htF : tF ≠ 0 := tE_ne_zero
  set aF := algebraMap K[X] F
  have hEF : aF E ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hE
  have hmap : ∀ p, algebraMap F L (aF p) = algebraMap K[X] L p := fun p ↦
    (IsScalarTower.algebraMap_apply K[X] F L p).symm
  have hEu : IsUnit (algebraMap K[X] L E) := NzUnit.isUnit_algebraMap hE
  set e := es i
  have hx : IntInf K L (algebraMap F L (tF ^ e) * wv i) := by
    have := (hnorm (Pi.single i (tF ^ e))).2 fun j ↦ by
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same, ← zpow_add₀ htF, add_neg_cancel, zpow_zero]
        exact one_mem _
      · rw [Pi.single_eq_of_ne hj, zero_mul]; exact zero_mem _
    rwa [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul])
      (by simp), Pi.single_eq_same] at this
  have hx' := intInf_deriv_red F w hD hw hx
  set c : Fin n → F := fun j ↦ aF (Mx i j) * tF ^ e / aF E +
    (Pi.single i ((e : F) * tF ^ e * (aF w / tF)) : Fin n → F) j
  have hwv : (wv i)′ = Ring.inverse (algebraMap K[X] L E) *
      ∑ j, algebraMap K[X] L (Mx i j) * wv j := by
    rw [← hEq, ← mul_assoc, Ring.inverse_mul_cancel _ hEu, one_mul]
  have hdiv : ∀ x : K[X], algebraMap F L (aF x * tF ^ e / aF E) =
      algebraMap K[X] L x * algebraMap F L (tF ^ e) * Ring.inverse (algebraMap K[X] L E) := by
    intro x
    rw [div_eq_mul_inv, map_mul, map_mul, hmap, algebraMap_inv_tower F hE]
  have hcx : (algebraMap F L (tF ^ e) * wv i)′ = ∑ j, algebraMap F L (c j) * wv j := by
    have hsplit : ∑ j, algebraMap F L (c j) * wv j =
        ∑ j, algebraMap F L (aF (Mx i j) * tF ^ e / aF E) * wv j +
          algebraMap F L ((e : F) * tF ^ e * (aF w / tF)) * wv i := by
      simp only [c, map_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul])
        (by simp), Pi.single_eq_same]
    rw [hsplit, Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_tE_zpow F w hD, hwv]
    simp only [hdiv]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  have hc := (hnorm c).1 (hcx ▸ hx') j
  have hwt : aF w * tF ^ (-(1 : ℤ)) ∈ infRing K F :=
    (poly_mul_mem_infRing_iff w 1).2 (Or.inr (by exact_mod_cast hw))
  have hmain : aF (Mx i j) * tF ^ (e - es j) / aF E ∈ infRing K F := by
    by_cases hj : j = i
    · subst hj
      have h : c j * tF ^ (-es j) - (e : F) * (aF w * tF ^ (-(1 : ℤ))) =
          aF (Mx j j) * tF ^ (e - es j) / aF E := by
        simp only [c, Pi.single_eq_same, e, sub_self, zpow_zero, zpow_neg, zpow_one]
        have hte : tF ^ es j ≠ 0 := zpow_ne_zero _ htF
        field_simp
        ring
      rw [← h]; exact sub_mem hc (mul_mem (intCast_mem _ _) hwt)
    · have h : c j * tF ^ (-es j) = aF (Mx i j) * tF ^ (e - es j) / aF E := by
        simp only [c, Pi.single_eq_of_ne hj, add_zero]
        rw [sub_eq_add_neg, zpow_add₀ htF]; ring
      rw [← h]; exact hc
  have hE' := (poly_mul_mem_infRing_iff (E := F) E E.natDegree).2 (Or.inr le_rfl)
  have hm := mul_mem hmain hE'
  have heq : aF (Mx i j) * tF ^ (e - es j) / aF E * (aF E * tF ^ (-(E.natDegree : ℤ))) =
      aF (Mx i j) * tF ^ (-((E.natDegree : ℤ) + es j - es i)) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hEF, mul_assoc,
      ← zpow_add₀ htF]
    congr 2; ring
  rw [heq] at hm
  exact (poly_mul_mem_infRing_iff (E := F) _ _).1 hm

section Glue

open GPoly Ech Round2

variable {α : Type*} {O : COps α} {M : CField α K O} {θ : L} {k : ℕ} {fs : Row α}

include F in
/-- **Seidenberg's bound for the computed basis and derivation matrix**, for a reduced `L`. -/
theorem derivMat_degBound_red (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true) (w : GPoly α)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv (toPoly M w) p))
    (hw : (toPoly M w).natDegree ≤ 1) :
    ∃ o es, normBasis O (k + 1) fs = some (o, es) ∧ ∀ i < k + 1, ∀ j < k + 1,
      DegLe (toPoly M (mat (derivMat O (k + 1) fs w o).2 i j))
        ((toPoly M (derivMat O (k + 1) fs w o).1).natDegree + es.getD j 0 - es.getD i 0) := by
  obtain ⟨o, es, hN, hd, -, ⟨hl, hs⟩, -, hli, hnorm⟩ := normBasis_spec F S hsp
  obtain ⟨hE, hEq⟩ := derivMat_spec M θ k w fs S.hfs S.hθ hD hinv hl hs hd
    (det_ne_zero_of_li M hl hs hd hli)
  refine ⟨o, es, hN, fun i hi j hj ↦ ?_⟩
  have h := mat_deg_bound_red F (toPoly M w) hD hw (fun i : Fin (k + 1) ↦ wv M θ k o i)
    (fun i ↦ es.getD i 0) hnorm _ hE
    (fun i j ↦ rsem M ((derivMat O (k + 1) fs w o).2.getD i []) j)
    (fun i ↦ by rw [hEq i i.2, Finset.sum_range]) ⟨i, hi⟩ ⟨j, hj⟩
  intro l hl'
  show (rsem M ((derivMat O (k + 1) fs w o).2.getD i []) j).coeff l = 0
  rcases h with h0 | hdeg
  · exact (congrArg (fun p ↦ p.coeff l) h0).trans (coeff_zero l)
  · exact coeff_eq_zero_of_natDegree_lt (by simp only at hdeg; omega)

end Glue

end VerifiedRisch.R2
