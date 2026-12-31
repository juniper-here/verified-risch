import VerifiedRisch.R2NormRel
import VerifiedRisch.R2NormDet
import VerifiedRisch.R2NormGamma
import VerifiedRisch.R2InfNormal
import VerifiedRisch.R2Unimod

/-!
# Lattices normal at infinity (milestone 2, step 6a)

`normLat_spec`: for a lattice `o_W` over `K[t]` with an independent basis, and a lattice `o_∞` at
infinity whose basis `v_j` is independent over `K(t)`, `normLat` always returns a basis of the same
lattice and exponents `e_i` such that, for any predicate `Q` that holds on `Σ c_j v_j` exactly when
no `c_j` has a pole at infinity, `Q (Σ y_i w_i)` holds exactly when no `y_i t^(-e_i)` has one.
`normBasis_spec` is the case of the integral closure.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  {θ : L} {k : ℕ}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]
variable {fs : Row α}

include F in
lemma algebraMap_inv_tower {p : K[X]} (hp : p ≠ 0) :
    algebraMap F L (algebraMap K[X] F p)⁻¹ = Ring.inverse (algebraMap K[X] L p) := by
  have i1 := (isUnit_iff_ne_zero.2 fun h ↦ hp (IsFractionRing.injective K[X] F
    (h.trans (map_zero _).symm)) : IsUnit (algebraMap K[X] F p)).nonempty_invertible.some
  have i2 : Invertible (algebraMap F L (algebraMap K[X] F p)) := i1.map (algebraMap F L)
  rw [← Ring.inverse_eq_inv', Ring.inverse_invertible, map_invOf, ← Ring.inverse_invertible,
    ← IsScalarTower.algebraMap_apply]

/-- **A lattice normal at infinity.** -/
theorem normLat_spec (oW oI : Ord α) (hWd : toPoly M oW.1 ≠ 0) (hd : toPoly M oI.1 ≠ 0)
    (hliW : LinearIndependent K[X] fun i : Fin (k + 1) ↦ wv M θ k oW i)
    (hli : ∀ g : Fin (k + 1) → F,
      ∑ j, algebraMap F L (g j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j = 0 →
        ∀ j, g j = 0)
    (Q : L → Prop) (hv : ∀ c : Fin (k + 1) → F,
      Q (∑ j, algebraMap F L (c j) * vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j) ↔
        ∀ j, c j ∈ infRing K F) :
    ∃ o es, normLat O (k + 1) (mC (k + 1) fs) oW oI = some (o, es) ∧ o.1 = oW.1 ∧
      es.length = k + 1 ∧ (o.2.length = k + 1 ∧ ∀ r ∈ o.2, rsem M r ∈ supp (k + 1)) ∧
      ordOf M θ k o = ordOf M θ k oW ∧
      LinearIndependent K[X] (fun i : Fin (k + 1) ↦ wv M θ k o i) ∧
      ∀ y : Fin (k + 1) → F, Q (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
        ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F := by
  have : NoZeroSMulDivisors K[X] L := NzUnit.noZeroSMulDivisors (K := K)
  have hP := pMat_det_ne_of (fs := fs) F hd hli
  have hR := rMat_det_ne oI oW hd hWd hP hliW
  set Pl := pRows O (mC (k + 1) fs) (k + 1) (bigE fs k oI.2) oI.2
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
    rows.map fun r ↦ -(((rlen O r (k + 1) - 1 : ℕ) : ℤ) + g), ?_, rfl, by simp [hlen],
    ⟨by simp [hlen], ?_⟩, ?_, ?_, ?_⟩
  · simp only [normLat, Option.bind_eq_bind]
    rw [show nrmT O (k + 1) (augRows O (k + 1) oW.2 (pRows O (mC (k + 1) fs) (k + 1)
      (mC (k + 1) fs * (k + 1) + (oI.2.map mInf).sum) oI.2)) = some rows from hrows]
    rfl
  · simp only [List.mem_map]
    rintro _ ⟨r, -, rfl⟩ j hj
    rw [rsem_mkRow]; simp [show ¬ j < k + 1 by omega]
  · exact span_eq_of_unimod U hU hrel
  · exact li_of_unimod U hU hrel hliW
  -- normality
  have hDL : IsUnit (algebraMap K[X] L D) := NzUnit.isUnit_algebraMap hD
  set γ : F := zMap K F (toPoly M oI.1) * tE K F ^ bigE fs k oI.2 / algebraMap K[X] F D
  set R' : Matrix (Fin (k + 1)) (Fin (k + 1)) K[X] := Matrix.of fun i j ↦ rsem M (rows.getD i []) j
  have hwk : ∀ k' : Fin (k + 1), wv M θ k oW k' = Ring.inverse (algebraMap K[X] L D) *
      (cL M (fs := fs) (k := k) oI * ∑ j, algebraMap K[X] L
        ((matOf M (k + 1) oW.2 * (pMat M fs k oI.2).adjugate) k' j) *
          vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j) := fun k' ↦ by
    rw [← w_eq oI oW hd hWd k', ← mul_assoc, Ring.inverse_mul_cancel _ hDL, one_mul]
  have hγL : ∀ r : K[X], algebraMap F L (γ * algebraMap K[X] F r) =
      Ring.inverse (algebraMap K[X] L D) * cL M (fs := fs) (k := k) oI * algebraMap K[X] L r := by
    intro r
    simp only [γ, cL, div_eq_mul_inv, map_mul, zMap_tower, map_pow, tE_tower,
      algebraMap_inv_tower F hD, ← IsScalarTower.algebraMap_apply]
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
    Q hv R' (fun i ↦ rlen O (rows.getD i []) (k + 1)) hdeg hlead γ _ g
    hγ hu0 hu hu' y]
  refine forall_congr' fun i ↦ ?_
  rw [getD_map_lt _ _ _ [] (by rw [hlen]; exact i.2), neg_neg]

end VerifiedRisch.R2
