import VerifiedRisch.R2AnsFin

/-!
# Step 7 proofs: the ansatz bound above infinity

`IBr`: a branch above `x = ∞` (`x ↦ T⁻ᴺ`). `ans_inf`: a solution `Z` of `Z′ + (fa/fq) Z = G`
has order `≥ −N B` there when `G` has order `≥ −N W`, `B > W`, and `B` bounds the rational
residue `−fa_{d−1}` (`rde_branch_gen` with `x′ = 1`, `dx = −N T⁻ᴺ⁻¹ dT`).
-/

open Polynomial HahnSeries Curves Differential

namespace VerifiedRisch.R2

section Poly

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

lemma coeff_infSub_nat (N : ℕ) (hN : 0 < N) (P : C[X]) (j : ℕ) :
    (infSub (K := K) N P).coeff (-((N : ℤ) * j)) = algebraMap C K (P.coeff j) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, Polynomial.coeff_add, map_add]
  | monomial n a =>
    rw [infSub, coe_eval₂RingHom, eval₂_monomial, RingHom.comp_apply, single_pow, one_pow,
      HahnSeries.C_apply, single_mul_single, mul_one, zero_add, HahnSeries.coeff_single,
      coeff_monomial]
    have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have e : (-((N : ℤ) * j) = n • (-(N : ℤ))) ↔ n = j := by
      rw [nsmul_eq_mul]
      constructor
      · intro h
        have : (N : ℤ) * n = N * j := by linarith
        exact_mod_cast mul_left_cancel₀ hN0 this
      · rintro rfl; ring
    by_cases h : n = j
    · simp only [e.2 h, h, ↓reduceIte]
    · simp only [show ¬ (-((N : ℤ) * j) = n • (-(N : ℤ))) from fun h' ↦ h (e.1 h'), h,
        ↓reduceIte, map_zero]

end Poly

end VerifiedRisch.R2

namespace Curves

open IntermediateField

variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable (S : CurveData C L) (K' : Type*) [Field K'] [Algebra C K']

/-- A branch above `x = ∞`: `x ↦ T⁻ᴺ`, `y ↦ r` with `F(T⁻ᴺ, r) = 0`. -/
structure IBr where
  N : ℕ
  hN : N ≠ 0
  r : LaurentSeries K'
  hr : (S.F.map (infSub N)).eval r = 0

variable {S K'}

/-- The expansion along a branch above infinity. -/
noncomputable def IBr.emb (β : IBr S K') : C⟮S.x⟯⟮S.y⟯ →+* LaurentSeries K' :=
  S.embG (infSub β.N) (infSub_injective β.N (Nat.pos_of_ne_zero β.hN)) β.r β.hr

end Curves

namespace VerifiedRisch.R2

open IntermediateField

set_option linter.unusedSectionVars false

variable {K' : Type*} [Field K'] {C L : Type*} [Field C] [Field L] [Algebra C L] [Algebra C K']

lemma emb_pE_inf (S : CurveData C L) (β : IBr S K') (p : C[X]) :
    β.emb (pE S p) = infSub β.N p := by
  rw [IBr.emb, S.embG_polyX]

variable [CharZero K'] [CharZero C] [CharZero L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]

/-- **The ansatz bound above infinity.** If `Z′ + (fa/fq) Z = G` (`fq` monic) with `G` of order
`≥ −N W` along the branch, and `c` bounds the rational values `−fa_{d−1}` (`d = deg fq`, the
coefficient of `1/x` in `fa/fq` when `deg fa < d`), then `Z` has order `≥ −N B` for `B > W`,
`B ≥ c`. -/
theorem ans_inf (S : CurveData C L) (hC : ∀ c : C, c′ = 0) (hx : S.x′ = 1) (β : IBr S K')
    (Z G : C⟮S.x⟯⟮S.y⟯) (fa fq : C[X]) (hfq : fq.Monic)
    (hE : (Z : L)′ + ((pE S fa / pE S fq : C⟮S.x⟯⟮S.y⟯) : L) * Z = G)
    (W : ℕ) (hG : LowerBd (β.emb G) (-((β.N * W : ℕ) : ℤ))) (c : ℕ)
    (hc : ∀ q : ℚ, 0 < q → fa.natDegree < fq.natDegree →
      fa.coeff (fq.natDegree - 1) = -(q : C) → q ≤ c)
    (B : ℕ) (hB1 : W + 1 ≤ B) (hB2 : c ≤ B) :
    LowerBd (β.emb Z) (-((β.N * B : ℕ) : ℤ)) := by
  classical
  have hN : 0 < β.N := Nat.pos_of_ne_zero β.hN
  have hN0 : (β.N : K') ≠ 0 := by exact_mod_cast hN.ne'
  have hD := lowerBd_single (-(β.N : ℤ) - 1) (-(β.N : K'))
  rw [← SuperData.derivation_infX β.N] at hD
  have hw := hG.mul hD
  set fE : C⟮S.x⟯⟮S.y⟯ := pE S fa / pE S fq
  have hfq0 : fq ≠ 0 := hfq.ne_zero
  have hfE : β.emb fE * infSub β.N fq = infSub β.N fa := by
    rw [← emb_pE_inf, ← emb_pE_inf, ← map_mul, div_mul_cancel₀ _ (pE_ne_zero S hfq0)]
  have hres :
      LowerBd (β.emb fE * LaurentSeries.derivation (single (-(β.N : ℤ)) (1 : K'))) (-1) →
      ∀ k : ℕ, (β.emb fE * LaurentSeries.derivation (single (-(β.N : ℤ)) (1 : K'))).coeff (-1) =
          (k : K') → k ≤ β.N * c := by
    rw [SuperData.derivation_infX β.N]
    intro hA k hk
    have hf : LowerBd (β.emb fE) β.N := by
      have h := hA.mul (lowerBd_single ((β.N : ℤ) + 1) (-1 / (β.N : K')))
      rw [mul_assoc, single_mul_single, show -(β.N : ℤ) - 1 + (β.N + 1) = 0 by ring,
        show -(β.N : K') * (-1 / β.N) = 1 by field_simp, single_zero_one, mul_one,
        show (-1 : ℤ) + (β.N + 1) = β.N by ring] at h
      exact h
    have hk' := coeff_mul_lowerBd hf (lowerBd_single (-(β.N : ℤ) - 1) (-(β.N : K')))
    rw [show (β.N : ℤ) + (-(β.N : ℤ) - 1) = -1 by ring, hk, HahnSeries.coeff_single_same] at hk'
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact Nat.zero_le _
    rcases eq_or_ne fa 0 with rfl | hfa
    · have hb0 : infSub (K := K') β.N fq ≠ 0 :=
        (map_ne_zero_iff _ (infSub_injective β.N hN)).2 hfq0
      rw [map_zero] at hfE
      rw [(mul_eq_zero.1 hfE).resolve_right hb0, HahnSeries.coeff_zero, zero_mul] at hk'
      exact absurd (Nat.cast_eq_zero.1 hk') hk0.ne'
    have hprod := hf.mul (CurveData.lowerBd_infSub (K := K') β.N hN fq)
    rw [hfE] at hprod
    have hdeg : fa.natDegree + 1 ≤ fq.natDegree := by
      have h1 := coeff_infSub_nat (K := K') β.N hN fa fa.natDegree
      by_contra hlt
      have h2 : -((β.N : ℤ) * fa.natDegree) < β.N + -((β.N * fq.natDegree : ℕ) : ℤ) := by
        have : β.N * fq.natDegree ≤ β.N * fa.natDegree := Nat.mul_le_mul_left _ (by omega)
        push_cast at this ⊢; linarith
      rw [hprod _ h2] at h1
      exact Polynomial.leadingCoeff_ne_zero.2 hfa
        ((algebraMap C K').injective (by rw [Polynomial.leadingCoeff, ← h1, map_zero]))
    have hcf := coeff_mul_lowerBd hf (CurveData.lowerBd_infSub (K := K') β.N hN fq)
    rw [hfE, show (β.N : ℤ) + -((β.N * fq.natDegree : ℕ) : ℤ) =
        -((β.N : ℤ) * ((fq.natDegree - 1 : ℕ) : ℤ)) by
          push_cast [Nat.cast_sub (by omega : 1 ≤ fq.natDegree)]; ring,
      coeff_infSub_nat (K := K') β.N hN fa, show -((β.N * fq.natDegree : ℕ) : ℤ) =
        -((β.N : ℤ) * (fq.natDegree : ℤ)) by push_cast; ring, coeff_infSub_nat β.N hN fq,
      hfq.coeff_natDegree, map_one, mul_one] at hcf
    rw [← hcf] at hk'
    have hq : fa.coeff (fq.natDegree - 1) = -(((k : ℚ) / β.N : ℚ) : C) := by
      apply (algebraMap C K').injective
      rw [map_neg, map_ratCast]
      push_cast
      field_simp
      linear_combination hk'
    have := hc ((k : ℚ) / β.N) (by positivity) (by omega) hq
    rw [div_le_iff₀ (by exact_mod_cast hN)] at this
    exact_mod_cast (by linarith : (k : ℚ) ≤ β.N * c)
  have hz := rde_branch_gen S hC hx _ (CurveData.hX_inf β.N hN) (infSub β.N)
    (infSub_injective β.N hN) (fun P ↦ by rw [SuperData.infSub_eq_subst]) β.r β.hr
    Z fE G hE _ hw (β.N * c) hres
  refine hz.mono ?_
  have h1 : β.N * W + β.N ≤ β.N * B := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hB1
  have h2 : β.N * c ≤ β.N * B := Nat.mul_le_mul_left _ hB2
  generalize β.N * W = A at *
  generalize β.N * B = D at *
  generalize β.N * c = E at *
  omega

end VerifiedRisch.R2
