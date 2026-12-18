import VerifiedRisch.R2SInfMap
import VerifiedRisch.R2SLevS
import VerifiedRisch.R2SExp
import VerifiedRisch.R2InfDeg

/-!
# The rank of the ramified embedding (milestone S5)

`rank_core`: if a `K`-combination of `w̃ᵢ` maps to an element all of whose first `E` levels vanish
then the combination is zero.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]
  {L : Type*} [CommRing L] [Algebra K[X] L] [FaithfulSMul K[X] L] [NzUnit K L]
  [Algebra F L] [IsScalarTower K[X] F L] [Algebra K L] [IsScalarTower K K[X] L] {n : ℕ}
  (N : ND K F L n)

/-- `t · Σ vᵢ w̃ᵢ` is not integral at infinity unless all `vᵢ = 0`. -/
lemma eq_zero_of_intInf (V : Fin n → K)
    (h : IntInf K L (tE K L * ∑ i, algebraMap K[X] L (C (V i)) * N.wt i)) : ∀ i, V i = 0 := by
  have hx : tE K L * ∑ i, algebraMap K[X] L (C (V i)) * N.wt i =
      ∑ i, algebraMap F L (tE K F * algebraMap K[X] F (C (V i))) * N.wt i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, tE_tower, IsScalarTower.algebraMap_apply K[X] F L (C (V i))]
    ring
  rw [hx, ND.sum_wt, N.norm] at h
  intro i
  have h1 := h i
  have h2 : tE K F * algebraMap K[X] F (C (V i)) * tE K F ^ N.e i * tE K F ^ (-N.e i) =
      algebraMap K[X] F (X * C (V i)) * tE K F ^ (-(0 : ℤ)) := by
    rw [mul_assoc, mul_assoc, ← zpow_add₀ tE_ne_zero, add_neg_cancel, zpow_zero, mul_one]
    simp only [neg_zero, zpow_zero, mul_one, map_mul]
    rfl
  rw [h2] at h1
  have := (poly_mul_mem_infRing_iff (E := F) (X * C (V i)) 0).1 h1
  by_contra hv
  rcases this with h0 | h0
  · have := congrArg (fun p : K[X] ↦ p.coeff 1) h0
    simp only [coeff_X_mul, coeff_C_zero, coeff_zero] at this
    exact hv this
  · rw [natDegree_X_mul (C_ne_zero.2 hv)] at h0
    simp at h0

section Core

variable {B : Type*} [CommRing B] [Algebra K[X] B] [FaithfulSMul K[X] B] [NzUnit K B]
  [Algebra (RatFunc K) B] [IsScalarTower K[X] (RatFunc K) B] [Algebra K B]
  [IsScalarTower K K[X] B] (Ns : ND K (RatFunc K) B n)

lemma expF_const_mul (v : K) (g : RatFunc K) (m : ℤ) :
    (expF (algebraMap K[X] (RatFunc K) (C v) * g)).coeff m = v * (expF g).coeff m := by
  rw [map_mul, expF_algebraMap, polyInf, coe_eval₂RingHom, eval₂_C, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

lemma crd_sum (V : Fin n → K) (z : Fin n → B) (l : Fin n) :
    Ns.crd (∑ i, algebraMap K[X] B (C (V i)) * z i) l =
      ∑ i, algebraMap K[X] (RatFunc K) (C (V i)) * Ns.crd (z i) l := by
  have h : Ns.b.repr (∑ i, algebraMap K[X] B (C (V i)) * z i) l =
      ∑ i, algebraMap K[X] (RatFunc K) (C (V i)) * Ns.b.repr (z i) l := by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) B, ← Algebra.smul_def, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
  rw [ND.crd, h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ND.crd, mul_assoc]

variable {E : ℕ} {ι : L →+* B}

theorem rank_core (hE : 0 < E) (hinj : Function.Injective ι)
    (hι : ∀ p : K[X], ι (algebraMap K[X] L p) = algebraMap K[X] B (p.comp (X ^ E)))
    (V : Fin n → K)
    (H : ∀ l : Fin n, ∀ k₀ < E,
      ∑ i, V i * (expF (Ns.crd (ι (N.wt i)) l)).coeff (k₀ : ℤ) = 0) : ∀ i, V i = 0 := by
  have : Nontrivial B := (FaithfulSMul.algebraMap_injective K[X] B).nontrivial
  have hu : IsUnit (tE K L) := tE_isUnit
  have hB : IsUnit (tE K B) := tE_isUnit
  set x : L := ∑ i, algebraMap K[X] L (C (V i)) * N.wt i with hx
  have hxo : x ∈ oInf K L := by
    have : x = ∑ i, algebraMap F L (algebraMap K[X] F (C (V i))) * N.wt i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← IsScalarTower.algebraMap_apply]
    rw [this]
    exact N.sum_mem_oInf fun i ↦ const_mem_infRing _
  have hy : IntInf K B (ι x) := intInf_ram hE hι hu hxo
  obtain ⟨c, hc, hyc⟩ := Ns.coords hy
  have hιx : ι x = ∑ i, algebraMap K[X] B (C (V i)) * ι (N.wt i) := by
    rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hι, C_comp]
  have hcl : ∀ l, ∀ k₀ < E, (expF (c l)).coeff (k₀ : ℤ) = 0 := fun l k₀ hk ↦ by
    rw [← Ns.crd_eq hyc l, hιx, crd_sum Ns, map_sum, HahnSeries.coeff_sum]
    simp only [expF_const_mul]
    exact H l k₀ hk
  choose f' hf' hfc using fun l ↦ exists_zMap_pow_mul (hc l) E (hcl l)
  have hz : ∑ l, algebraMap (RatFunc K) B (f' l) * Ns.wt l ∈ oInf K B := Ns.sum_mem_oInf hf'
  set z := ∑ l, algebraMap (RatFunc K) B (f' l) * Ns.wt l with hzdef
  have hyz : ι x = zMap K B (X ^ E) * z := by
    rw [hyc, hzdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hfc l, map_mul, zMap_tower, mul_assoc]
  have hinv : tE K B ^ E * zMap K B (X ^ E) = 1 := by
    rw [map_pow, zMap, coe_eval₂RingHom, eval₂_X, ← mul_pow, Ring.mul_inverse_cancel _ hB,
      one_pow]
  have hιt : ι (tE K L) = tE K B ^ E := by
    rw [tE, hι, X_comp, map_pow]; rfl
  have hιz : ι (tE K L * x) = z := by
    rw [map_mul, hιt, hyz, ← mul_assoc, hinv, one_mul]
  have hint : IntInf K L (tE K L * x) := intInf_descent hE hinj hι hu (by rw [hιz]; exact hz)
  exact eq_zero_of_intInf N V hint

end Core

end VerifiedRisch.R2
