import VerifiedRisch.CurveDecide
import RischTragerBronstein.Torsion.CurveWitMob

/-!
# The antiderivative from a witness of a Möbius-transformed curve problem

`mobW_valid`: if `mobCheck P P' e k₀ DA` holds and RTB's `decideLogW` returns a witness `w` for
the transformed problem `P'`, then on the transformed curve `S'` (with `t = 1/(x − e)` and
`y' = y tᵏ⁰`), `f = v′ + ∑ⱼ cⱼ uⱼ′/uⱼ` for the original derivation, with `v`, `uⱼ` the functions
of `w`. Over any field `F` of constants of the problem, for any embedding `F → Kc`.

Proof: `t′ = −t²`, so for the derivation `δ = (1/τ) ∂` with `τ = −t²` we have `δ t = 1`, and RTB's
`decideLogW_valid` gives the identity for `δ` and the integrand `f/τ` of `P'` (`mob_curve`);
multiplying by `τ` gives it for `∂`.
-/

open Polynomial IntermediateField EllQuad.QCoords

namespace CurveNF

open CPoly Sup NFC Curves Differential

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

/-- **The antiderivative from a Möbius witness.** -/
theorem mobW_valid (hC : ∀ c : Kc, c′ = 0) (S : CurveData Kc E) (hx : S.x′ = 1)
    (P P' : CurveProb F) (ι : F →+* Kc) (hSF : S.F = (toB P.Fc).map (mapRingHom ι)) (e : F)
    (k₀ DA : ℕ) (hmob : mobCheck P P' e k₀ DA = true) (ws : List (LogWit F)) (w : CurveW F)
    (hw : P'.decideLogW ws = some (some w)) :
    ∃ S' : CurveData Kc E, S'.x = 1 / (S.x - algebraMap Kc E (ι e)) ∧ S'.y = S.y * S'.x ^ k₀ ∧
      (S.fE P ι : E) = (S'.vvE P' ι w.cs : E)′ +
        (if w.logs then ∑ j : Fin (dim F), algebraMap Kc E (CurveData.cj ι w.ws j) *
          ((S'.uE ι (CurveProb.witAt w.ws j) : E)′ / (S'.uE ι (CurveProb.witAt w.ws j) : E))
          else 0) ∧
      (w.logs = true → ∀ j, (S'.uE ι (CurveProb.witAt w.ws j) : E) ≠ 0) := by
  obtain ⟨S', hx', hy', hS'F, hfS'⟩ := mob_curve S P P' ι hSF e k₀ DA hmob
    (P'.valid_spec (CurveProb.valid_of_decideLogW hw))
  have hcE : ∀ r : Kc, (algebraMap Kc E r)′ = 0 := fun r ↦ by
    rw [deriv_algebraMap, hC, map_zero]
  have ht0 : S'.x ≠ 0 := by rw [hx']; exact one_div_ne_zero (x_sub_ne S (ι e))
  have ht' : (S'.x)′ = -S'.x ^ 2 := by
    rw [hx', Derivation.leibniz_div, map_sub, hx, hcE]
    simp only [Derivation.map_one_eq_zero, smul_eq_mul, mul_zero, sub_zero, mul_one, zero_sub]
    field_simp
  set τ : E := -S'.x ^ 2 with hτ
  have hτ0 : τ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ ht0)
  -- the derivation `δ = (1/τ) ∂`, for which `t` is the variable
  let d0 : Derivation ℤ E E := Differential.deriv
  have hδ : ∀ z : E, (rescale ⟨d0⟩ (1 / τ)).deriv z = 1 / τ * z′ := fun z ↦ by
    rw [rescale_deriv]
  have hδt : (rescale ⟨d0⟩ (1 / τ)).deriv S'.x = 1 := by
    rw [hδ, ht']; exact one_div_mul_cancel hτ0
  have hδA : @DifferentialAlgebra Kc E _ _ _ _ (rescale ⟨d0⟩ (1 / τ)) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale ⟨d0⟩ (1 / τ)) fun r ↦ by
      rw [hδ, hcE, hC, map_zero, mul_zero]
  obtain ⟨hv, hne⟩ := @CurveProb.decideLogW_valid Kc E _ _ _ _ _ _ (rescale ⟨d0⟩ (1 / τ)) hδA
    _ _ _ _ _ S' hC hδt P' ι hS'F ws w hw
  refine ⟨S', hx', hy', ?_, hne⟩
  have hf : (S.fE P ι : E) = τ * (S'.fE P' ι : E) := by
    rw [hfS']; field_simp
  rw [hf, hv]
  simp only [hδ]
  split_ifs
  · rw [mul_add, Finset.mul_sum]
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun j _ ↦ by field_simp
  · rw [mul_add, mul_zero, add_zero, add_zero, ← mul_assoc, mul_one_div_cancel hτ0, one_mul]

end CurveNF
