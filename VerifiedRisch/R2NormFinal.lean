import VerifiedRisch.R2NormRel
import VerifiedRisch.R2NormDet
import VerifiedRisch.R2NormGamma
import VerifiedRisch.R2InfNormal
import VerifiedRisch.R2Unimod

/-!
# A basis normal at infinity (milestone 2, step 4e)

`normBasis_spec`: `normBasis` always returns an order `o` and exponents `e_i` such that

* the `w_i` of `o` are a basis of the integral closure of `K[t]` in `L`, and
* `Σ y_i w_i` (`y_i ∈ K(t)`) is integral at infinity exactly when every `y_i t^(-e_i)` has no
  pole at infinity: the basis is *normal at infinity*.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] {θ : L} {k : ℕ}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]
variable {fs : Row α} (S : Setup M θ k fs)
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))

include S hsp in
/-- **A basis normal at infinity.** `normBasis` always returns; its order is a basis of the
integral closure of `K[t]` in `L`, and it is normal at infinity with the exponents it returns. -/
theorem normBasis_spec : ∃ o es, normBasis O (k + 1) fs = some (o, es) ∧
    toPoly M o.1 ≠ 0 ∧ es.length = k + 1 ∧
    (∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x) ∧
    LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i) ∧
    ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F := by
  have : NoZeroSMulDivisors K[X] L := ⟨fun {c x} h ↦ by
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).1 h)
    · exact Or.inr h⟩
  obtain ⟨oW, hW, GW, hOW⟩ := intBasisT_spec F S hsp
  obtain ⟨oI, hI, ObI, II, hPI⟩ := infBasis_spec M F S hsp
  have hd := II.good.d0
  have hWd := GW.d0
  have hP := pMat_det_ne F S hsp II
  have hO' : ∀ x, x ∈ integralClosure K[X] L ↔ x ∈ ordOf M θ k oW := fun x ↦ by
    rw [mem_integralClosure_iff, hOW]
  have hliW : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k oW i := by
    have := (obasis S GW _ hO').linearIndependent.map' (integralClosure K[X] L).val.toLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    convert this using 1
    funext i
    exact (obasis_apply S GW _ hO' i).symm
  have hR := rMat_det_ne oI oW hd hWd hP hliW
  set Pl := pRows O (mInf fs) (k + 1) (bigE fs k oI.2) oI.2
  have hPl : Pl.length = k + 1 := length_pRows _ _ _ _
  have hdet : (matOf M (k + 1) (augRows O (k + 1) oW.2 Pl)).det ≠ 0 := by
    rw [matOf_aug M hPl]; exact hR
  obtain ⟨rows, hrows⟩ := nrmT_isSome M (length_augRows _ _ _) hdet
  obtain ⟨hlen, ⟨U, hU, hUrel⟩, hlead⟩ := nrm_spec M _ (length_augRows _ _ _) hdet hrows
  set D := toPoly M oW.1 * (pMat M fs k oI.2).det
  have hD : D ≠ 0 := mul_ne_zero hWd hP
  set g : ℤ := (bigE fs k oI.2 : ℤ) - zval O oI.1 -
    ((trim O (GPoly.mul O oW.1 (detL O (k + 1) Pl))).length - 1 : ℕ)
  have hrel : ∀ i : Fin (k + 1),
      wv M θ k (oW.1, rows.map fun r ↦ mkRow (k + 1) fun l ↦ ent (k + 1 + l) r) i =
        ∑ k', U i k' • wv M θ k oW k' := wv_rel hlen U hUrel oW.1
  refine ⟨(oW.1, rows.map fun r ↦ mkRow (k + 1) fun l ↦ ent (k + 1 + l) r),
    rows.map fun r ↦ -(((rlen O r (k + 1) - 1 : ℕ) : ℤ) + g), ?_, hWd, by simp [hlen], ?_, ?_, ?_⟩
  · simp only [normBasis, hW, hI, Option.bind_eq_bind, Option.bind_some]
    rw [show nrmT O (k + 1) (augRows O (k + 1) oW.2 (pRows O (mInf fs) (k + 1)
      (mInf fs * (k + 1) + (oI.2.map mInf).sum) oI.2)) = some rows from hrows]
    rfl
  · intro x
    rw [← hOW]
    exact Iff.of_eq (congrArg (x ∈ ·) (span_eq_of_unimod U hU hrel))
  · exact li_of_unimod U hU hrel hliW
  -- normality
  have hDL : algebraMap K[X] L D ≠ 0 :=
    fun h ↦ hD ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).1 h)
  set γ : F := zMap K F (toPoly M oI.1) * tE K F ^ bigE fs k oI.2 / algebraMap K[X] F D
  set R' : Matrix (Fin (k + 1)) (Fin (k + 1)) K[X] := Matrix.of fun i j ↦ rsem M (rows.getD i []) j
  have hwk : ∀ k' : Fin (k + 1), wv M θ k oW k' = (algebraMap K[X] L D)⁻¹ *
      (cL M (fs := fs) (k := k) oI * ∑ j, algebraMap K[X] L
        ((matOf M (k + 1) oW.2 * (pMat M fs k oI.2).adjugate) k' j) *
          vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j) := fun k' ↦ by
    rw [← w_eq oI oW hd hWd k', ← mul_assoc, inv_mul_cancel₀ hDL, one_mul]
  have hγL : ∀ r : K[X], algebraMap F L (γ * algebraMap K[X] F r) =
      (algebraMap K[X] L D)⁻¹ * cL M (fs := fs) (k := k) oI * algebraMap K[X] L r := by
    intro r
    simp only [γ, cL, map_mul, map_div₀, zMap_tower, map_pow, tE_tower,
      ← IsScalarTower.algebraMap_apply]
    ring
  have hw' : ∀ i : Fin (k + 1),
      wv M θ k (oW.1, rows.map fun r ↦ mkRow (k + 1) fun l ↦ ent (k + 1 + l) r) i =
        ∑ j, algebraMap F L (γ * algebraMap K[X] F (R' i j)) *
          vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j := by
    intro i
    rw [hrel i]
    simp_rw [hwk, Algebra.smul_def, hγL, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hr : rsem M (rows.getD i []) j =
        ∑ k', U i k' * (matOf M (k + 1) oW.2 * (pMat M fs k oI.2).adjugate) k' j :=
      rsem_rel hPl U hUrel i j
    rw [show R' i j = rsem M (rows.getD i []) j from rfl, hr, map_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    simp only [map_mul]; ring
  have hdeg : ∀ i j, (R' i j).natDegree ≤ rlen O (rows.getD i []) (k + 1) - 1 := by
    intro i j
    have h := degree_lt_rlen M (rows.getD i []) (k + 1) j.2
    by_cases h0 : rsem M (rows.getD i []) j = 0
    · simp only [R', Matrix.of_apply, h0, natDegree_zero]; exact Nat.zero_le _
    · rw [degree_eq_natDegree h0] at h
      have h' : (rsem M (rows.getD i []) j).natDegree < rlen O (rows.getD i []) (k + 1) := by
        exact_mod_cast h
      simp only [R', Matrix.of_apply]
      omega
  obtain ⟨q, hq, hq0⟩ := zval_spec M oI.1 hd
  have hmul : toPoly M (GPoly.mul O oW.1 (detL O (k + 1) Pl)) = D := by
    rw [GPoly.toPoly_mul, toPoly_detL]
  have hne : trim O (GPoly.mul O oW.1 (detL O (k + 1) Pl)) ≠ [] :=
    (GPoly.trim_eq_nil_iff M _).not.2 (by rw [hmul]; exact hD)
  have hδ : D.natDegree = (trim O (GPoly.mul O oW.1 (detL O (k + 1) Pl))).length - 1 := by
    rw [← hmul]; exact (GPoly.natDegree_toPoly_of_trim_ne_nil M hne).1
  have hγ : γ = tE K F ^ g * (zMap K F q * (zMap K F (reflect D.natDegree D))⁻¹) := by
    rw [show γ = zMap K F (toPoly M oI.1) * tE K F ^ bigE fs k oI.2 / algebraMap K[X] F D from rfl,
      hq, gamma_eq _ _ q D hD, hδ]
  obtain ⟨hu0, hu, hu'⟩ := unit_mem (F := F) q D hq0 hD
  intro y
  simp_rw [hw']
  rw [normal_iff (fun j : Fin (k + 1) ↦ vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j)
    (intInf_coord_iff F S hsp II hPI) R' (fun i ↦ rlen O (rows.getD i []) (k + 1)) hdeg hlead γ _ g
    hγ hu0 hu hu' y]
  refine forall_congr' fun i ↦ ?_
  rw [getD_map_lt _ _ _ [] (by rw [hlen]; exact i.2), neg_neg]

end VerifiedRisch.R2
