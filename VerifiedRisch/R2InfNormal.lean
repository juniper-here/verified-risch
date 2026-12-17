import VerifiedRisch.R2InfRing

/-!
# Normal at infinity (milestone 2, step 4e)

Trager's criterion. Let `v` be a basis with `Σ c_j v_j` integral at infinity exactly when every
`c_j` has no pole there, and `w_i = γ Σ_j R_ij v_j` with `R` over `K[t]`. Write `ℓ_i - 1` for a
bound on the degrees in row `i` and `A` for the matrix of the coefficients of `t^(ℓ_i - 1)`.
If `A` is nonsingular and `γ = t^g u` with `u` a unit at infinity, then `Σ y_i w_i` is integral
at infinity exactly when every `y_i t^(ℓ_i - 1 + g)` has no pole there: the basis `w` is
*normal at infinity*.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K[X] F] [FaithfulSMul K[X] F]

/-- `x · B(z)` has no pole at infinity iff `x` has none, when `B(0)` is nonsingular. -/
lemma vecMul_infRing_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) K[X]) (hB : B.det.coeff 0 ≠ 0)
    (x : Fin n → F) :
    (∀ j, ∑ i, x i * zMap K F (B i j) ∈ infRing K F) ↔ ∀ i, x i ∈ infRing K F := by
  constructor
  · intro h i
    set Bz := B.map (zMap K F)
    have hdet : Bz.det = zMap K F B.det := (RingHom.map_det _ _).symm
    have hd0 : Bz.det ≠ 0 := hdet ▸ zMap_ne_zero (ne_zero_of_coeff hB)
    have hu : IsUnit Bz.det := isUnit_iff_ne_zero.2 hd0
    have hx : x = Matrix.vecMul (Matrix.vecMul x Bz) Bz⁻¹ := by
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
    rw [hx, Matrix.vecMul, dotProduct]
    refine Subring.sum_mem _ fun j _ ↦ Subring.mul_mem _ ?_ ?_
    · simpa [Matrix.vecMul, dotProduct, Bz] using h j
    have hadj : Bz.adjugate = B.adjugate.map (zMap K F) := (RingHom.map_adjugate (zMap K F) B).symm
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, hadj, hdet,
      Matrix.map_apply]
    exact Subring.mul_mem _ (inv_zMap_mem_infRing hB) (zMap_mem_infRing _)
  · intro h j
    exact Subring.sum_mem _ fun i _ ↦ Subring.mul_mem _ (h i) (zMap_mem_infRing _)

variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K[X] L] [NzUnit K L] [Algebra F L]
  [IsScalarTower K[X] F L]

/-- **Trager's normality criterion at infinity**, for any predicate `Q` (integral at infinity, or
in a lattice at infinity) that holds on `Σ c_j v_j` exactly when no `c_j` has a pole there. -/
theorem normal_iff {n : ℕ} (v : Fin n → L) (Q : L → Prop)
    (hv : ∀ c : Fin n → F, Q (∑ j, algebraMap F L (c j) * v j) ↔ ∀ j, c j ∈ infRing K F)
    (R : Matrix (Fin n) (Fin n) K[X]) (ℓ : Fin n → ℕ) (hdeg : ∀ i j, (R i j).natDegree ≤ ℓ i - 1)
    (hA : (Matrix.of fun i j ↦ (R i j).coeff (ℓ i - 1)).det ≠ 0)
    (γ u : F) (g : ℤ) (hγ : γ = tE K F ^ g * u) (hu0 : u ≠ 0) (hu : u ∈ infRing K F)
    (hu' : u⁻¹ ∈ infRing K F) (y : Fin n → F) :
    Q (∑ i, algebraMap F L (y i) *
        ∑ j, algebraMap F L (γ * algebraMap K[X] F (R i j)) * v j) ↔
      ∀ i, y i * tE K F ^ (((ℓ i - 1 : ℕ) : ℤ) + g) ∈ infRing K F := by
  have hsum : ∑ i, algebraMap F L (y i) * ∑ j, algebraMap F L (γ * algebraMap K[X] F (R i j)) * v j =
      ∑ j, algebraMap F L (∑ i, y i * (γ * algebraMap K[X] F (R i j))) * v j := by
    simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [hsum, hv]
  set B : Matrix (Fin n) (Fin n) K[X] := Matrix.of fun i j ↦ reflect (ℓ i - 1) (R i j)
  have hB : B.det.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
    convert hA using 2
    ext i j
    simp [B, ← coeff_zero_eq_eval_zero, coeff_reflect]
  have ht : tE K F ≠ 0 := tE_ne_zero
  have key : ∀ j, ∑ i, y i * (γ * algebraMap K[X] F (R i j)) =
      ∑ i, (y i * γ * tE K F ^ (ℓ i - 1)) * zMap K F (B i j) := by
    intro j
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← zMap_reflect (ℓ i - 1) (R i j) (hdeg i j)]
    simp only [B, Matrix.of_apply]
    ring
  simp only [key]
  rw [vecMul_infRing_iff B hB]
  refine forall_congr' fun i ↦ ?_
  have e : y i * γ * tE K F ^ (ℓ i - 1) = y i * tE K F ^ (((ℓ i - 1 : ℕ) : ℤ) + g) * u := by
    rw [hγ, zpow_add₀ ht, zpow_natCast]; ring
  rw [e, mul_unit_mem_iff hu0 hu hu']

end VerifiedRisch.R2
