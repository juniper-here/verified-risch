import VerifiedRisch.R2CheckSpec
import VerifiedRisch.R2RdeAnsRows
import VerifiedRisch.R2ToW

/-!
# The derivation matrix, proved (milestone 2, steps 5 and 7)

For `t′ = w` (`hD`), `thetaD_spec_w`: `thetaD w` denotes `θ′` once `F_Y(θ)` passes the inverse
check (`thetaD_spec` is the case `w = 1`). `derivMat_spec`: for an order `o` whose rows have
non-zero determinant, `derivMat w o = (E, M)` has `E ≠ 0` and `E wᵢ′ = Σⱼ Mᵢⱼ wⱼ`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Differential

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Differential L] (θ : L)
  (k : ℕ) (w : GPoly α)
variable (fs : Row α) (hfs : rsem M fs ∈ supp (k + 1))
  (hθ : θ ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), algebraMap K[X] L (rsem M fs j) * θ ^ j)
  (hD : ∀ p : K[X], (algebraMap K[X] L p)′ =
    algebraMap K[X] L (Differential.implicitDeriv (toPoly M w) p))
include hfs hθ hD

/-- **`thetaD w` denotes `θ′`** for `t′ = w`, once `F_Y(θ)` passes the inverse check. -/
theorem thetaD_spec_w (h : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true) :
    ElOk M k (thetaD O (k + 1) fs w) ∧ esem M θ k (thetaD O (k + 1) fs w) = θ′ := by
  obtain ⟨y1, y2⟩ := one_ok M θ k (O := O) (fYRow O (k + 1) fs) (mkRow_supp M k _)
  obtain ⟨i1, i2⟩ := invOk_spec M θ k fs hfs hθ _ y1 h
  have hneg : rsem M (rNeg O (fDRow O (k + 1) fs w)) ∈ supp (k + 1) := by
    rw [rsem_rNeg]; exact neg_mem (mkRow_supp M k _)
  obtain ⟨d1, d2⟩ := one_ok M θ k (O := O) _ hneg
  obtain ⟨t1, t2⟩ := elMul_spec M θ k fs hfs hθ _ _ d1 i1
  refine ⟨t1, ?_⟩
  have hFD : ev M θ (k + 1) (fDRow O (k + 1) fs w) =
      ev M θ (k + 1) (fs.map (GPoly.derivT O w)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [rsem_map_derivT]
    simp only [rsem, fDRow, ent_mkRow _ _ (Finset.mem_range.mp hj), toPoly_derivT]
  have hFY : ev M θ (k + 1) (fYRow O (k + 1) fs) =
      ev M θ (k + 1) (rowY O k fs) + ((k + 1 : ℕ) : L) * θ ^ k := by
    simp only [ev]
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [rsem_fYRow M k (O := O) fs hfs j
      (Finset.mem_range.mp hj)], ]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  have hev : ev M θ (k + 1) fs = ∑ j ∈ Finset.range (k + 1),
      algebraMap K[X] L (rsem M fs j) * θ ^ j := rfl
  have hdiff := congrArg (fun x ↦ x′) hθ
  simp only [Derivation.leibniz_pow, map_neg, ← hev, ev_deriv M θ k w hD fs hfs,
    nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel] at hdiff
  have key : ev M θ (k + 1) (fDRow O (k + 1) fs w) +
      ev M θ (k + 1) (fYRow O (k + 1) fs) * θ′ = 0 := by
    rw [hFD, hFY]; push_cast at hdiff ⊢; linear_combination hdiff
  show esem M θ k (elMul O (k + 1) fs ([O.one], rNeg O (fDRow O (k + 1) fs w))
    (elInv O (k + 1) fs ([O.one], fYRow O (k + 1) fs))) = θ′
  rw [t2, d2, ev_rNeg]
  rw [y2] at i2
  linear_combination -esem M θ k (elInv O (k + 1) fs ([O.one], fYRow O (k + 1) fs)) * key +
    θ′ * i2

omit hfs hθ hD in
lemma wv_eq_esem (o : Ord α) (i : ℕ) : wv M θ k o i = esem M θ k (o.1, o.2.getD i []) := by
  rw [wv, esem, mul_comm]

/-- **The derivation matrix**: `E wᵢ′ = Σⱼ Mᵢⱼ wⱼ` with `E ≠ 0`, for `(E, M) = derivMat w o`. -/
theorem derivMat_spec (hinv : invOk O (k + 1) fs ([O.one], fYRow O (k + 1) fs) = true)
    {o : Ord α} (hl : o.2.length = k + 1) (hs : ∀ r ∈ o.2, rsem M r ∈ supp (k + 1))
    (hd : toPoly M o.1 ≠ 0) (hdet : (matOf M (k + 1) o.2).det ≠ 0) :
    toPoly M (derivMat O (k + 1) fs w o).1 ≠ 0 ∧ ∀ i < k + 1,
      algebraMap K[X] L (toPoly M (derivMat O (k + 1) fs w o).1) * (wv M θ k o i)′ =
        ∑ j ∈ Finset.range (k + 1),
          algebraMap K[X] L (rsem M ((derivMat O (k + 1) fs w o).2.getD i []) j) *
            wv M θ k o j := by
  obtain ⟨t1, t2⟩ := thetaD_spec_w M θ k w fs hfs hθ hD hinv
  set thp := thetaD O (k + 1) fs w
  have hel : ∀ i < k + 1, ElOk M k (o.1, o.2.getD i []) := fun i hi ↦
    ⟨hd, hs _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)⟩
  set ds := (List.range (k + 1)).map fun i ↦
    toW O (k + 1) o (elDeriv O (k + 1) fs w thp (o.1, o.2.getD i [])) with hds
  have hget : ∀ i < k + 1, ds.getD i ([], []) =
      toW O (k + 1) o (elDeriv O (k + 1) fs w thp (o.1, o.2.getD i [])) := fun i hi ↦ by
    simp [hds, List.getD_eq_getElem?_getD, hi]
  have hdi : ∀ i < k + 1, toPoly M (ds.getD i ([], [])).1 ≠ 0 ∧
      (wv M θ k o i)′ * algebraMap K[X] L (toPoly M (ds.getD i ([], [])).1) =
        ∑ j ∈ Finset.range (k + 1),
          algebraMap K[X] L (rsem M (ds.getD i ([], [])).2 j) * wv M θ k o j := by
    intro i hi
    obtain ⟨e1, e2⟩ := elDeriv_spec M θ k w hD fs hfs hθ thp _ t1 t2 (hel i hi)
    have h := toW_spec' M (θ := θ) hl hs hd hdet _ e1
    rw [e2, ← wv_eq_esem] at h
    rw [hget i hi]; exact h
  have hc : ∀ c ∈ ds, toPoly M c.1 ≠ 0 := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    have := (hdi i (List.mem_range.1 hi)).1
    rwa [hget i (List.mem_range.1 hi)] at this
  obtain ⟨hE0, -, hEd⟩ := foldl_lcmP M ds [O.one] (by simp [M.sem_one]) hc
  refine ⟨hE0, fun i hi ↦ ?_⟩
  set E := ds.foldl (fun e d ↦ lcmP O e d.1) [O.one]
  have hmem : ds.getD i ([], []) ∈ ds := by
    rw [List.getD_eq_getElem _ _ (by simpa [hds] using hi)]; exact List.getElem_mem _
  set d := ds.getD i ([], [])
  have hdv := hEd d hmem
  have hq := GPoly.div_mul_of_dvd M E d.1 (hdi i hi).1 hdv
  have hrow : (derivMat O (k + 1) fs w o).2.getD i [] =
      (rSmul O (GPoly.div O E d.1) d.2).map (GPoly.trim O) := by
    show (ds.map fun d ↦ (rSmul O (GPoly.div O E d.1) d.2).map (GPoly.trim O)).getD i [] = _
    rw [show ([] : Row α) = (fun d : GPoly α × Row α ↦
      (rSmul O (GPoly.div O E d.1) d.2).map (GPoly.trim O)) ([], []) from rfl, List.getD_map]
  have hE : (derivMat O (k + 1) fs w o).1 = E := rfl
  rw [hrow, hE]
  simp only [rsem_map_trim, rsem_rSmul, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [hq, map_mul, mul_assoc, mul_comm (algebraMap K[X] L (toPoly M d.1)), (hdi i hi).2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc]; rfl

end VerifiedRisch.R2
