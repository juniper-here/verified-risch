import VerifiedRisch.R2SRank
import VerifiedRisch.R2SExp2

/-!
# The levels of an element of `O_∞` of the `s`-curve (milestone S5)

`lvl x k l`: the coefficient of `εᵏ w̃ₗ` (`ε = 1/s`) of `x`, for `k < E`. `lvl_decomp`: every
`x ∈ O_∞` is `Σ lvl x k l εᵏ w̃ₗ + εᴱ z` with `z ∈ O_∞`; `lvl_of_decomp`: the converse
(uniqueness of the levels).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {n : ℕ}
  {B : Type*} [CommRing B] [Algebra K[X] B] [FaithfulSMul K[X] B] [NzUnit K B]
  [Algebra (RatFunc K) B] [IsScalarTower K[X] (RatFunc K) B] [Algebra K B]
  [IsScalarTower K K[X] B] (Ns : ND K (RatFunc K) B n)

namespace ND

lemma crd_add (x y : B) (l : Fin n) : Ns.crd (x + y) l = Ns.crd x l + Ns.crd y l := by
  simp only [crd, map_add, Finsupp.add_apply, add_mul]

lemma crd_mul (a : RatFunc K) (x : B) (l : Fin n) :
    Ns.crd (algebraMap (RatFunc K) B a * x) l = a * Ns.crd x l := by
  simp only [crd]
  rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]

lemma crd_sum {ι : Type*} (s : Finset ι) (x : ι → B) (l : Fin n) :
    Ns.crd (∑ i ∈ s, x i) l = ∑ i ∈ s, Ns.crd (x i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [crd]
  | insert a s ha ih => rw [Finset.sum_insert ha, crd_add, ih, Finset.sum_insert ha]

lemma crd_wt (j l : Fin n) : Ns.crd (Ns.wt j) l = if j = l then 1 else 0 := by
  classical
  have h : Ns.wt j = ∑ i, algebraMap (RatFunc K) B ((Pi.single j (1 : RatFunc K) : Fin n → RatFunc K) i) *
        Ns.wt i := by
    simp [Pi.single_apply]
  rw [Ns.crd_eq h l]
  simp [Pi.single_apply, eq_comm]

end ND

/-- The level `k`, basis element `l` of `x`. -/
noncomputable def lvl (x : B) (k : ℕ) (l : Fin n) : K := (expF (Ns.crd x l)).coeff (k : ℤ)

lemma crd_mem_infRing {x : B} (hx : x ∈ oInf K B) (l : Fin n) :
    Ns.crd x l ∈ infRing K (RatFunc K) := by
  obtain ⟨c, hc, hxc⟩ := Ns.coords hx
  rw [Ns.crd_eq hxc l]; exact hc l

lemma coeff_const_zMap (y : K) (k m : ℕ) :
    (expF (algebraMap K[X] (RatFunc K) (C y) * zMap K (RatFunc K) (X ^ k))).coeff (m : ℤ) =
      if m = k then y else 0 := by
  rw [expF_const_mul, expF_zMap]
  simp [HahnSeries.ofPowerSeries_X_pow, HahnSeries.coeff_single]

lemma zMap_B_eq (g : K[X]) :
    zMap K B g = algebraMap (RatFunc K) B (zMap K (RatFunc K) g) := (zMap_tower g).symm

lemma lvl_decomp {x : B} (hx : x ∈ oInf K B) (E : ℕ) :
    ∃ z ∈ oInf K B, x = ∑ l, ∑ k ∈ Finset.range E,
      algebraMap K[X] B (C (lvl Ns x k l)) * zMap K B (X ^ k) * Ns.wt l +
        zMap K B (X ^ E) * z := by
  obtain ⟨c, hc, hxc⟩ := Ns.coords hx
  choose f' hf' hfc using fun l ↦ infRing_expand E (hc l)
  refine ⟨∑ l, algebraMap (RatFunc K) B (f' l) * Ns.wt l, Ns.sum_mem_oInf hf', ?_⟩
  have hl : ∀ k l, lvl Ns x k l = (expF (c l)).coeff (k : ℤ) := fun k l ↦ by
    rw [lvl, Ns.crd_eq hxc l]
  conv_lhs => rw [hxc]
  rw [zMap_B_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hfc l, map_add, map_sum, add_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hl, map_mul, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) B (C _),
      zMap_B_eq (B := B) (X ^ k)]
  · rw [map_mul]; ring

lemma lvl_of_decomp {x z : B} (hz : z ∈ oInf K B) (E : ℕ) (Y : ℕ → Fin n → K)
    (hx : x = ∑ l, ∑ k ∈ Finset.range E,
      algebraMap K[X] B (C (Y k l)) * zMap K B (X ^ k) * Ns.wt l + zMap K B (X ^ E) * z)
    (k : ℕ) (hk : k < E) (l : Fin n) : lvl Ns x k l = Y k l := by
  have hc : Ns.crd x l = ∑ j ∈ Finset.range E,
      algebraMap K[X] (RatFunc K) (C (Y j l)) * zMap K (RatFunc K) (X ^ j) +
        zMap K (RatFunc K) (X ^ E) * Ns.crd z l := by
    rw [hx, ND.crd_add, ND.crd_sum, zMap_B_eq, ND.crd_mul]
    congr 1
    simp only [ND.crd_sum]
    rw [Finset.sum_eq_single l]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) B, zMap_B_eq, ← map_mul, ND.crd_mul,
        ND.crd_wt]
      simp
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) B, zMap_B_eq, ← map_mul, ND.crd_mul,
        ND.crd_wt]
      simp [hl']
    · simp
  rw [lvl, hc, map_add, map_sum, HahnSeries.coeff_add, HahnSeries.coeff_sum]
  simp only [coeff_const_zMap]
  rw [coeff_zMap_pow_mul (crd_mem_infRing Ns hz l) E k hk, add_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte]

end VerifiedRisch.R2
