import VerifiedRisch.R2SFacts2
import VerifiedRisch.R2SRes
import VerifiedRisch.R2ResAlg

/-!
# Level `0` of the derivation: `D₀` versus `D₁` (milestone S4b)

`lvl0_cmp`: `D₀ x − D₁ x ∈ ε O_∞`, so they have the same level-`0` coordinates.
`repr_mk_crd`: the coordinates of a class of `R̄ₛ` are the level-`0` coordinates.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {k E : ℕ} {P : ℕ → K[X]}

local notation "𝔹" => SB K k E P

lemma repr_mk_crd {n : ℕ} (N : ND K (RatFunc K) 𝔹 n) (y : oInf K 𝔹) (j : Fin n) :
    N.rbarBasis.repr (Ideal.Quotient.mk (Ideal.span {zO K 𝔹}) y) j =
      (expF (N.crd (y : 𝔹) j)).coeff 0 := by
  obtain ⟨c, hc, hy⟩ := N.coords y.2
  rw [N.repr_mk hc hy, N.crd_eq hy, coeff_zero_expF (hc j)]

lemma lvl0_cmp {n : ℕ} (N : ND K (RatFunc K) 𝔹 n) (g₀ g₁ : RatFunc K)
    (hsep : (sPoly K k E P).Separable)
    (hg : IntInf K 𝔹 (algebraMap (RatFunc K) 𝔹 (g₀ - g₁))) {x : 𝔹} (hx : IntInf K 𝔹 x)
    (j : Fin n) :
    (expF (N.crd ((SB.diff g₀ hsep).deriv x) j)).coeff 0 =
      (expF (N.crd ((SB.diff g₁ hsep).deriv x) j)).coeff 0 := by
  obtain ⟨z, hz, hxz⟩ := SB.diff_cmp g₀ g₁ hsep hg hx
  have h : (SB.diff g₀ hsep).deriv x = (SB.diff g₁ hsep).deriv x + zMap K 𝔹 X * z := by
    rw [← hxz]; ring
  rw [h, ND.crd_add, zMap_B_eq, ND.crd_mul, map_add, HahnSeries.coeff_add]
  have := coeff_zMap_pow_mul (crd_mem_infRing N hz j) 1 0 one_pos
  rw [pow_one, Nat.cast_zero] at this
  rw [this, add_zero]

end VerifiedRisch.R2
