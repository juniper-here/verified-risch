import VerifiedRisch.R2SDerivLin
import VerifiedRisch.R2SSetup
import VerifiedRisch.R2RbarDeriv
import VerifiedRisch.R2RedBounds

/-!
# `D₀` and `D₁` agree modulo `1/s` (milestone S4b)

For derivations `D_g` of the `s`-curve ring with `s′ = g`: for `x` integral at infinity,
`D_{g₀} x − D_{g₁} x ∈ (1/s) O_∞` whenever `g₀ − g₁` is integral at infinity (`diff_cmp`).
The proof: `D_g = D₀ + g ∂` (`diff_lin`) with `s ∂ = D_s − D₀`, both of which have `s′` a
polynomial of degree `≤ 1` and keep integrality (Seidenberg at infinity).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K] [CharZero K] {k E : ℕ} {p : ℕ → K[X]}

namespace SB

/-- `D_w` keeps integrality at infinity for `s′ = w` of degree `≤ 1`. -/
theorem diff_intInf (w : K[X]) (hw : w.natDegree ≤ 1) (hsep : (sPoly K k E p).Separable)
    {x : SB K k E p} (hx : IntInf K (SB K k E p) x) :
    IntInf K (SB K k E p) ((diff (algebraMap K[X] (RatFunc K) w) hsep).deriv x) := by
  have : IsReduced (SB K k E p) := isReduced_of_squarefree _ hsep.squarefree
  let _ := diff (algebraMap K[X] (RatFunc K) w) hsep
  exact intInf_deriv_red (RatFunc K) w (diff_hD w hsep) hw hx

/-- **`D_{g₀} x − D_{g₁} x ∈ (1/s) O_∞`.** -/
theorem diff_cmp (g₀ g₁ : RatFunc K) (hsep : (sPoly K k E p).Separable)
    (hg : IntInf K (SB K k E p) (algebraMap (RatFunc K) (SB K k E p) (g₀ - g₁)))
    {x : SB K k E p} (hx : IntInf K (SB K k E p) x) :
    ∃ z : SB K k E p, IntInf K (SB K k E p) z ∧
      (diff g₀ hsep).deriv x - (diff g₁ hsep).deriv x = zMap K (SB K k E p) X * z := by
  have h0 := diff_intInf (0 : K[X]) (by simp) hsep hx
  have hs := diff_intInf (X : K[X]) (by simp) hsep hx
  rw [map_zero] at h0
  have hlin := diff_lin (algebraMap K[X] (RatFunc K) X) hsep x
  have hl0 := diff_lin g₀ hsep x
  have hl1 := diff_lin g₁ hsep x
  have htE : algebraMap (RatFunc K) (SB K k E p) (algebraMap K[X] (RatFunc K) X) =
      tE K (SB K k E p) := (IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E p) X).symm
  rw [htE] at hlin
  set D0 := (diff 0 hsep).deriv x
  set D1 := (diff 1 hsep).deriv x
  set Ds := (diff (algebraMap K[X] (RatFunc K) X) hsep).deriv x
  refine ⟨algebraMap (RatFunc K) (SB K k E p) (g₀ - g₁) * (Ds - D0), ?_, ?_⟩
  · have hs' : Ds ∈ oInf K (SB K k E p) := hs
    have h0' : D0 ∈ oInf K (SB K k E p) := h0
    have hg' : algebraMap (RatFunc K) (SB K k E p) (g₀ - g₁) ∈ oInf K (SB K k E p) := hg
    exact (oInf K (SB K k E p)).mul_mem hg' ((oInf K (SB K k E p)).sub_mem hs' h0')
  · rw [hl0, hl1, zMap_X, map_sub]
    have hu := Ring.inverse_mul_cancel _ (tE_isUnit (K := K) (E := SB K k E p))
    have : D1 - D0 = Ring.inverse (tE K (SB K k E p)) * (Ds - D0) := by
      rw [hlin]
      linear_combination (-(D1 - D0)) * hu
    rw [show _ = _ from (by ring : (D0 + algebraMap (RatFunc K) (SB K k E p) g₀ * (D1 - D0)) -
      (D0 + algebraMap (RatFunc K) (SB K k E p) g₁ * (D1 - D0)) =
      (algebraMap (RatFunc K) (SB K k E p) g₀ - algebraMap (RatFunc K) (SB K k E p) g₁) *
        (D1 - D0)), this]
    ring

end SB

end VerifiedRisch.R2
