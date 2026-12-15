import VerifiedRisch.NfCoord
import RischTragerBronstein.Algebraic.EllDecideK
import RischTragerBronstein.Computable.ResultantC

/-!
# `NF f` has rational coordinates (RTB's `QCoords`)

RTB's curve code (`Curves/ProcLog*`) works over any field of constants with a ℚ-basis and
linear coordinates (`EllQuad.QCoords`). For `NF f = ℚ[y]/(f)` the basis is `1, θ, …, θ^(d−1)`,
`d = deg f`, and the coordinates are the stored remainder's coefficients (`coord`).
-/

open Polynomial CPoly

namespace VerifiedRisch.Nf

variable (f : CPoly ℚ) [hf : Fact (Irreducible (toPoly f))]

lemma toPoly_add_val (x y : NFK.NF f) : toPoly (x + y).1 = toPoly x.1 + toPoly y.1 := by
  apply rep_eq
  · exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (NFK.degree_val f x) (NFK.degree_val f y))
  · rw [NFK.toAR_add, NFK.toAR, NFK.toAR, map_add]

lemma toPoly_ratMul_val (q : ℚ) (x : NFK.NF f) :
    toPoly ((q : NFK.NF f) * x).1 = C q * toPoly x.1 := by
  have h := toPoly_lin f 1 (fun _ ↦ q) (fun _ ↦ x)
  simpa using h

/-- The coordinate `k` as a ℚ-linear map. -/
def coordL (k : ℕ) : NFK.NF f →ₗ[ℚ] ℚ where
  toFun := coord f k
  map_add' x y := by
    rw [coord_eq_coeff, coord_eq_coeff, coord_eq_coeff, toPoly_add_val, coeff_add]
  map_smul' q x := by
    rw [RingHom.id_apply, smul_eq_mul, Rat.smul_def, coord_eq_coeff, coord_eq_coeff,
      toPoly_ratMul_val, coeff_C_mul]

lemma toAR_theta_pow (i : ℕ) : NFK.toAR f (theta f ^ i) = AdjoinRoot.mk (toPoly f) (X ^ i) := by
  have e : ∀ y, NFK.toAR f y = NFK.toARHom f y := fun _ ↦ rfl
  rw [e, map_pow, ← e, theta, NFK.toAR_mk, map_pow]
  simp

/-- Every element is the combination of the powers of `θ` with its coordinates. -/
lemma repr_theta (z : NFK.NF f) :
    z = ∑ i ∈ Finset.range (toPoly f).natDegree, (coord f i z : NFK.NF f) * theta f ^ i := by
  have hdeg : (toPoly z.1).natDegree < (toPoly f).natDegree := by
    by_cases hz : toPoly z.1 = 0
    · rw [hz, natDegree_zero]; exact hf.out.natDegree_pos
    · exact natDegree_lt_natDegree hz (NFK.degree_val f z)
  apply NFK.toAR_injective f
  have e : ∀ y, NFK.toAR f y = NFK.toARHom f y := fun _ ↦ rfl
  rw [e (∑ _ ∈ _, _), map_sum, NFK.toAR, as_sum_range' _ _ hdeg, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, ← e, ← e, toAR_ratCast_mk, toAR_theta_pow, ← map_mul, coord_eq_coeff,
    C_mul_X_pow_eq_monomial]

instance nfQCoords : EllQuad.QCoords (NFK.NF f) where
  dim := degT f
  coord i := coordL f i
  bvec i := theta f ^ (i : ℕ)
  repr z := by
    conv_lhs => rw [repr_theta f z, ← degT_eq]
    rw [← Fin.sum_univ_eq_sum_range]
    rfl

end VerifiedRisch.Nf
