import VerifiedRisch.R2NormSemP
import VerifiedRisch.R2InfCoord

/-!
# A basis normal at infinity: the identities in `L` (milestone 2, step 4e)

With `c = d∞(1/t) t^E`: `v_eq` is `c v_j = Σ_l P_jl θ^l`, `theta_eq` is
`det P θ^l = c Σ_j adj(P)_lj v_j`, and `w_eq` is `d_W det P w_i = c Σ_j R_ij v_j` with
`R = N_W adj(P)`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  {θ : L} {k : ℕ} {fs : Row α}

/-- `E = m n + Σ_j mInf(N∞_j)`. -/
def bigE (fs : Row α) (k : ℕ) (NI : List (Row α)) : ℕ := mC (k + 1) fs * (k + 1) + (NI.map mInf).sum

variable (M) in
/-- The matrix `P`. -/
noncomputable abbrev pMat (fs : Row α) (k : ℕ) (NI : List (Row α)) : Matrix (Fin (k + 1)) (Fin (k + 1)) K[X] :=
  matOf M (k + 1) (pRows O (mC (k + 1) fs) (k + 1) (bigE fs k NI) NI)

lemma zMap_mul_pow (N : ℕ) (f : K[X]) (hf : f.natDegree ≤ N) :
    zMap K L f * tE K L ^ N = algebraMap K[X] L (reflect N f) := by
  rw [← reflect_zMap N f hf, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ tE_isUnit, one_pow,
      mul_one]

/-- **`c v_j = Σ_l P_jl θ^l`.** -/
lemma v_eq (oI : Ord α) (hd : toPoly M oI.1 ≠ 0) (j : Fin (k + 1)) :
    zMap K L (toPoly M oI.1) * tE K L ^ bigE fs k oI.2 * vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j =
      ∑ l : Fin (k + 1), algebraMap K[X] L (pMat M fs k oI.2 j l) * θ ^ (l : ℕ) := by
  have hv : vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j = Ring.inverse (zMap K L
      (toPoly M oI.1)) *
      ∑ l ∈ Finset.range (k + 1), zMap K L (rsem M (oI.2.getD j []) l) *
        ((Ring.inverse (tE K L)) ^ mC (k + 1) fs * θ) ^ l := rfl
  have hz : IsUnit (zMap K L (toPoly M oI.1)) := zMap_isUnit hd
  rw [hv, ← mul_assoc, mul_comm _ (Ring.inverse (zMap K L _)), ← mul_assoc,
      Ring.inverse_mul_cancel _ hz, one_mul,
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun l ↦ tE K L ^ bigE fs k oI.2 * (zMap K L (rsem M (oI.2.getD j []) l) *
        ((Ring.inverse (tE K L)) ^ mC (k + 1) fs * θ) ^ l))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pMat, bigE, matOf_pRows, Matrix.of_apply, ← zMap_mul_pow _ _ (natDegree_le_E M _ _ _ l.2)]
  have hle : mC (k + 1) fs * l ≤ mC (k + 1) fs * (k + 1) + (oI.2.map mInf).sum :=
    le_add_right (Nat.mul_le_mul_left _ l.2.le)
  have hp : tE K L ^ (mC (k + 1) fs * (k + 1) + (oI.2.map mInf).sum) =
      tE K L ^ (mC (k + 1) fs * (k + 1) + (oI.2.map mInf).sum - mC (k + 1) fs * l) * tE K L ^ (mC (k + 1) fs * l) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hp, mul_pow, ← pow_mul]
  have h1 : tE K L ^ (mC (k + 1) fs * (l : ℕ)) * Ring.inverse (tE K L) ^ (mC (k + 1) fs * (l : ℕ)) = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel _ tE_isUnit, one_pow]
  linear_combination (zMap K L (rsem M (oI.2.getD (j : ℕ) []) l) * tE K L ^ (mC (k + 1) fs * (k + 1) +
    (List.map mInf oI.2).sum - mC (k + 1) fs * (l : ℕ)) * θ ^ (l : ℕ)) * h1

variable (M) in
/-- `c = d∞(1/t) t^E` in `L`. -/
noncomputable abbrev cL (oI : Ord α) : L := zMap K L (toPoly M oI.1) * tE K L ^ bigE fs k oI.2

/-- **`det P θ^l = c Σ_j adj(P)_lj v_j`.** -/
lemma theta_eq (oI : Ord α) (hd : toPoly M oI.1 ≠ 0) (l' : Fin (k + 1)) :
    algebraMap K[X] L (pMat M fs k oI.2).det * θ ^ (l' : ℕ) =
      cL M (fs := fs) (k := k) oI * ∑ j, algebraMap K[X] L ((pMat M fs k oI.2).adjugate l' j) *
        vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j := by
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (cL M oI), cL, v_eq oI hd, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, apply_ite (algebraMap K[X] L), map_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **`d_W det P w_i = c Σ_j R_ij v_j`.** -/
lemma w_eq (oI oW : Ord α) (hd : toPoly M oI.1 ≠ 0) (hW : toPoly M oW.1 ≠ 0) (i : Fin (k + 1)) :
    algebraMap K[X] L (toPoly M oW.1 * (pMat M fs k oI.2).det) * wv M θ k oW i =
      cL M (fs := fs) (k := k) oI * ∑ j, algebraMap K[X] L
        ((matOf M (k + 1) oW.2 * (pMat M fs k oI.2).adjugate) i j) *
          vInf (M := M) (θ := θ) (k := k) (fs := fs) oI j := by
  have hw : wv M θ k oW i = Ring.inverse (algebraMap K[X] L (toPoly M oW.1)) *
      ∑ l ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M (oW.2.getD i []) l) * θ ^ l := rfl
  have hz : IsUnit (algebraMap K[X] L (toPoly M oW.1)) := NzUnit.isUnit_algebraMap hW
  rw [hw, map_mul, mul_assoc, mul_left_comm, ← mul_assoc _ (Ring.inverse (algebraMap K[X] L
      (toPoly M oW.1))),
    Ring.mul_inverse_cancel _ hz, one_mul, ← Fin.sum_univ_eq_sum_range
      (fun l ↦ algebraMap K[X] L (rsem M (oW.2.getD i []) l) * θ ^ l), Finset.mul_sum]
  simp_rw [mul_left_comm (algebraMap K[X] L (pMat M fs k oI.2).det), theta_eq oI hd,
    Finset.mul_sum, Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [map_mul, matOf, Matrix.of_apply]
  ring

end VerifiedRisch.R2
