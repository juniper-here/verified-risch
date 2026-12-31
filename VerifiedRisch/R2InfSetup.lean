import VerifiedRisch.KtRows
import VerifiedRisch.R2InfCode
import VerifiedRisch.R2Zmap
import VerifiedRisch.R2Bound
import VerifiedRisch.R2NormLead

/-!
# Round 2 at infinity: the curve of `η = θ / t^m` (milestone 2, step 4e)

`setupInf`: in `AtInf L` (`K[X]` acting through `z = 1/t`), `η = z^m θ` satisfies the data of
`infFs`. `infBasis_spec`: `infBasis` always returns, and its order is maximal at `z`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma toPoly_revPad (N : ℕ) (p : GPoly α) (hp : (toPoly M p).natDegree ≤ N) :
    toPoly M (revPad O N p) = reflect N (toPoly M p) := by
  ext i
  rw [coeff_reflect, coeff_toPoly, revPad, List.map_map]
  rcases le_or_gt i N with h | h
  · rw [revAt_le h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [← sem_getD, List.getD_eq_getElem?_getD]
    rfl
  · rw [List.getD_eq_default _ _ (by simp; omega), revAt_eq_self_of_lt h,
      coeff_eq_zero_of_natDegree_lt (by omega)]

lemma le_mInf (fs : Row α) (j : ℕ) : (ent j fs).length ≤ mInf fs := by
  rw [ent, List.getD_eq_getElem?_getD]
  rcases h : fs[j]? with _ | f
  · simp
  · have hf := List.mem_of_getElem? h
    simp only [Option.getD_some, mInf]
    exact le_foldr_max' _ 0 _ (List.mem_map.2 ⟨f, hf, rfl⟩)

lemma natDegree_le_mInf (fs : Row α) (j : ℕ) : (rsem M fs j).natDegree ≤ mInf fs := by
  refine le_trans ?_ (le_mInf fs j)
  by_cases h : rsem M fs j = 0
  · simp [h]
  · have h' : toPoly M (ent j fs) ≠ 0 := h
    have := degree_toPoly_lt M (ent j fs)
    rw [degree_eq_natDegree h'] at this
    exact_mod_cast this.le

/-- `deg f_j ≤ m (n - j)`. -/
lemma natDegree_le_mC {n : ℕ} (fs : Row α) {j : ℕ} (hj : j < n) : (rsem M fs j).natDegree ≤ mC n fs * (n - j) := by
  have h1 : (rsem M fs j).natDegree ≤ (ent j fs).length - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    exact fun N hN ↦ (coeff_eq_zero_of_degree_lt ((degree_toPoly_lt M (ent j fs)).trans_le (by exact_mod_cast (by omega : (ent j fs).length ≤ N))))
  have h2 : ((ent j fs).length - 1 + (n - j - 1)) / (n - j) ≤ mC n fs := le_foldr_max' _ 0 _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
  refine h1.trans (le_trans ?_ (Nat.mul_le_mul_right _ h2))
  have h3 := Nat.div_add_mod ((ent j fs).length - 1 + (n - j - 1)) (n - j)
  have h4 := Nat.mod_lt ((ent j fs).length - 1 + (n - j - 1)) (show 0 < n - j by omega)
  rw [mul_comm]; omega

lemma rsem_infFs (n : ℕ) (fs : Row α) {j : ℕ} (hj : j < n) :
    rsem M (infFs O n fs) j = reflect (mC n fs * (n - j)) (rsem M fs j) := by
  rw [infFs, rsem_mkRow]
  simp only [hj, ↓reduceIte]
  rw [toPoly_revPad]
  · rfl
  · exact natDegree_le_mC M fs (by omega)

section Curve

variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K[X] L] [FaithfulSMul K[X] L] {θ : L}
  {k : ℕ}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]

include F in
lemma nzUnit_of_tower : NzUnit K L :=
  ⟨fun p hp ↦ by
    rw [IsScalarTower.algebraMap_apply K[X] F L]
    exact (isUnit_iff_ne_zero.2 fun h ↦ hp (IsFractionRing.injective K[X] F
      (h.trans (map_zero _).symm))).map _⟩

variable (K) in
/-- `η = θ / t^m`, in `L` with `K[X]` acting through `1/t`. -/
noncomputable def etaInf (θ : L) (m : ℕ) : AtInf L := toInf ((Ring.inverse (tE K L)) ^ m * θ)

lemma zMap_reflect' [FaithfulSMul K[X] L] [NzUnit K L] (N : ℕ) (f : K[X]) (hf : f.natDegree ≤ N) :
    zMap K L (reflect N f) = algebraMap K[X] L f * (Ring.inverse (tE K L)) ^ N := by
  rw [← zMap_reflect N f hf, mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ tE_isUnit, one_pow,
    mul_one]

variable {fs : Row α} (S : Setup M θ k fs)

include F S in
/-- **The data of the curve of `η` over `K[z]`.** -/
theorem setupInf : Setup M (etaInf K θ (mC (k + 1) fs)) k (infFs O (k + 1) fs) where
  hfs j hj := by rw [infFs, rsem_mkRow]; simp [show ¬j < k + 1 by omega]
  hθ := by
    have := nzUnit_of_tower (K := K) (L := L) F
    set m := mC (k + 1) fs
    show ((Ring.inverse (tE K L)) ^ m * θ) ^ (k + 1) = -∑ j ∈ Finset.range (k + 1),
      zMap K L (rsem M (infFs O (k + 1) fs) j) * ((Ring.inverse (tE K L)) ^ m * θ) ^ j
    have key : ∀ j ∈ Finset.range (k + 1), zMap K L (rsem M (infFs O (k + 1) fs) j) *
        ((Ring.inverse (tE K L)) ^ m * θ) ^ j =
        (Ring.inverse (tE K L)) ^ (m * (k + 1)) * (algebraMap K[X] L (rsem M fs j) * θ ^ j) := by
      intro j hj
      have hj := Finset.mem_range.1 hj
      rw [rsem_infFs M _ fs hj, zMap_reflect' _ _
        (natDegree_le_mC M fs (by omega)), mul_pow,
        ← pow_mul, show m * (k + 1) = m * (k + 1 - j) + m * j by
          rw [← Nat.mul_add, Nat.sub_add_cancel hj.le], pow_add]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← pow_mul, S.hθ]
    ring
  hli := by
    have hF := (LinearIndependent.iff_fractionRing K[X] F).1 S.hli
    have hz : (tE K F)⁻¹ ≠ 0 := inv_ne_zero tE_ne_zero
    have h1 := hF.units_smul fun j : Fin (k + 1) ↦ Units.mk0 ((tE K F)⁻¹ ^ (mC (k + 1) fs * j)) (pow_ne_zero _ hz)
    have h2 : ((fun j : Fin (k + 1) ↦ Units.mk0 ((tE K F)⁻¹ ^ (mC (k + 1) fs * j)) (pow_ne_zero _ hz)) •
        fun j : Fin (k + 1) ↦ θ ^ (j : ℕ)) = fun j : Fin (k + 1) ↦ ((Ring.inverse
            (tE K L)) ^ mC (k + 1) fs * θ) ^ (j : ℕ) := by
      funext j
      rw [Pi.smul_apply', Units.smul_def, Units.val_mk0, Algebra.smul_def, map_pow, tE_inv_tower,
          mul_pow, pow_mul]
    rw [h2] at h1
    have h3 : LinearIndependent (AtInf F) (fun j : Fin (k + 1) ↦ (etaInf K θ (mC (k + 1) fs)) ^ (j : ℕ)) := h1
    exact h3.restrict_scalars' K[X]

variable [NzUnit K L]

include S in
lemma span_inf (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) :
    ⊤ ≤ Submodule.span (AtInf F)
      (Set.range fun i : Fin (k + 1) ↦ (etaInf K θ (mC (k + 1) fs)) ^ (i : ℕ)) := by
  intro x _
  have hx := hsp (Submodule.mem_top : ofInf x ∈ ⊤)
  set P := Submodule.span (AtInf F)
      (Set.range fun i : Fin (k + 1) ↦ (etaInf K θ (mC (k + 1) fs)) ^ (i : ℕ))
  show toInf (ofInf x) ∈ P
  generalize ofInf x = y at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have hmem : (etaInf K θ (mC (k + 1) fs)) ^ (i : ℕ) ∈ P := Submodule.subset_span ⟨i, rfl⟩
    have := P.smul_mem (show AtInf F from tE K F ^ (mC (k + 1) fs * i)) hmem
    convert this using 1
    show toInf (θ ^ (i : ℕ)) =
      toInf ((tE K F ^ (mC (k + 1) fs * i)) • ((Ring.inverse (tE K L)) ^ mC (k + 1) fs * θ) ^ (i : ℕ))
    congr 1
    rw [Algebra.smul_def, map_pow, tE_tower, mul_pow, ← pow_mul, ← mul_assoc, ← mul_pow,
        Ring.mul_inverse_cancel _ tE_isUnit,
      one_pow, one_mul]
  | zero => exact P.zero_mem
  | add y z _ _ hy hz => exact P.add_mem hy hz
  | smul c y _ hy => exact P.smul_mem (show AtInf F from c) hy

variable [CharZero K] [Algebra.IsSeparable F L]

include S in
/-- **Round 2 at infinity always returns**, an order of the curve of `η` that is maximal at `z`. -/
theorem infBasis_spec (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ))) :
    ∃ o, infBasis O (k + 1) fs = some o ∧ ∃ Ob : Subalgebra K[X] (AtInf L),
      Inv M (etaInf K θ (mC (k + 1) fs)) k o Ob ∧ PMax Ob X := by
  have := nzUnit_of_tower (K := K) (L := L) F
  have S' := setupInf M F S
  have hsp' := span_inf M F S hsp
  have hD := disc_ne_zero (AtInf F) S' hsp'
  have := isReduced_quot (K := K) irreducible_X.squarefree
  have hlen : mu S' (inv_ord0 S') < (disc O (k + 1) (infFs O (k + 1) fs)).length := by
    have h1 : mu S' (inv_ord0 S') = (toPoly M (disc O (k + 1) (infFs O (k + 1) fs))).natDegree := by
      rw [disc_eq S']; rfl
    rw [h1, ← Nat.cast_lt (α := WithBot ℕ), ← degree_eq_natDegree hD]
    exact degree_toPoly_lt M _
  obtain ⟨o, ho⟩ := loop_bound (AtInf F) S' hsp' X X_ne_zero (tPoly O) (toPoly_tPoly M) _
    (inv_ord0 S') hlen
  obtain ⟨Ob, I, -, hP⟩ := loop_spec S' X X_ne_zero (tPoly O) (toPoly_tPoly M) _ (inv_ord0 S') ho
  exact ⟨o, ho, Ob, I, hP⟩

end Curve

end VerifiedRisch.R2
