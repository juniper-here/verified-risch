import VerifiedRisch.R2NormFinal
import VerifiedRisch.R2InfDeg

/-!
# Step 7 proofs: the ansatz space

`ans_span`: with `w` a basis of the integral closure that is normal at infinity with exponents
`e` (what `normBasis_spec` gives), an integral `u` with `u t^(−D)` integral at infinity is
`Σ pᵢ wᵢ` with `deg pᵢ ≤ D + eᵢ`: a combination with constant coefficients of the `xʲ wᵢ`,
`j ≤ D + eᵢ`, the numerators of `prdeAns`'s basis.
-/

open Polynomial

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [FaithfulSMul K[X] L] {θ : L} {k : ℕ}
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L]

/-- **Integral, and integral at infinity after `t^(−D)`: in the span of `xʲ wᵢ`, `j ≤ D + eᵢ`.**
For a basis `w` of the integral closure, normal at infinity with exponents `e`. -/
theorem ans_span (o : Ord α) (es : List ℤ)
    (hint : ∀ x, x ∈ ordOf M θ k o ↔ IsIntegral K[X] x)
    (hnorm : ∀ y : Fin (k + 1) → F, IntInf K L (∑ i, algebraMap F L (y i) * wv M θ k o i) ↔
      ∀ i : Fin (k + 1), y i * tE K F ^ (-es.getD i 0) ∈ infRing K F)
    (u : L) (hu : IsIntegral K[X] u) (D : ℤ) (hD : IntInf K L (u * tE K L ^ (-D))) :
    ∃ c : Fin (k + 1) → ℕ → K, u = ∑ i : Fin (k + 1),
      ∑ j ∈ Finset.range (D + es.getD i 0 + 1).toNat,
        algebraMap K[X] L (C (c i j) * X ^ j) * wv M θ k o i := by
  obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).1 ((hint u).2 hu)
  have hmap : ∀ (q : K[X]) (m : ℤ), algebraMap F L (algebraMap K[X] F q * tE K F ^ m) =
      algebraMap K[X] L q * tE K L ^ m := fun q m ↦ by
    rw [map_mul, map_zpow₀, tE_tower, ← IsScalarTower.algebraMap_apply]
  have hsum : u * tE K L ^ (-D) = ∑ i : Fin (k + 1),
      algebraMap F L (algebraMap K[X] F (p i) * tE K F ^ (-D)) * wv M θ k o i := by
    rw [← hp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmap, Algebra.smul_def]; ring
  rw [hsum] at hD
  have hi := (hnorm _).1 hD
  have hdeg : ∀ i, p i = 0 ∨ ((p i).natDegree : ℤ) ≤ D + es.getD i 0 := by
    intro i
    have h := hi i
    rw [mul_assoc, ← zpow_add₀ (tE_ne_zero (K := K) (E := F)), show -D + -es.getD i 0 =
      -(D + es.getD i 0) by ring] at h
    exact (poly_mul_mem_infRing_iff (E := F) (p i) _).1 h
  refine ⟨fun i j ↦ (p i).coeff j, ?_⟩
  rw [← hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, ← Finset.sum_mul, ← map_sum]
  congr 2
  rcases hdeg i with h0 | hd
  · simp [h0]
  · conv_lhs => rw [as_sum_range' (p i) (D + es.getD i 0 + 1).toNat (by omega)]
    simp only [← C_mul_X_pow_eq_monomial]
