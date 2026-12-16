import VerifiedRisch.T3Norm

/-!
# Putting a basis into RTB's normal shape (milestone 2, T3a)

RTB's certificates want the basis function at index `0` to be `1` (`B₀ = D`), with `δ₀ = 0`,
and the common denominator `D` monic. Starting from any basis `Bⱼ/D` whose `i₀`-th function is a
nonzero constant `a`, swap indices `0` and `i₀`, put `D` at index `0`, and divide everything by
the leading coefficient of `D` (`normB`, `normD`, `normδ`). Each new function is a nonzero
constant times an old one (`fnWQ_normB`), so RTB's four local conditions carry over
(`T3Norm`).
-/

open Polynomial HahnSeries IntermediateField

namespace Curves

variable {C L : Type*} [Field C] [Field L] [Algebra C L]

namespace CurveData

variable (S : CurveData C L)

/-- The index `0` of a basis. -/
def idx0 : Fin S.F.natDegree := ⟨0, Nat.pos_of_ne_zero S.natDegree_F_ne_zero⟩

variable {S}

lemma polyF_mul (P Q : C[X]) : S.polyF (P * Q) = S.polyF P * S.polyF Q := by
  simp only [polyF, map_mul]

lemma polyF_one : S.polyF 1 = 1 := by
  simp only [polyF, map_one]

lemma aeval_x_ne_zero₀ {D : C[X]} (hD : D ≠ 0) : aeval S.x D ≠ 0 := fun h ↦ S.htr ⟨D, hD, h⟩

lemma evXY_CC' (q : C[X]) : S.evXY (Polynomial.C q) = aeval S.x q := by simp [evXY]

/-- Scaling `W` and `Q` by the same nonzero constant leaves `W/Q` unchanged. -/
lemma fnWQ_mul_CC (W : C[X][X]) (D : C[X]) {u : C} (hu : u ≠ 0) :
    S.fnWQ (W * Polynomial.C (Polynomial.C u)) (D * Polynomial.C u) = S.fnWQ W D := by
  apply Subtype.ext
  have hu' : algebraMap C L u ≠ 0 := (map_ne_zero_iff _ (algebraMap C L).injective).2 hu
  rw [coe_fnWQ, coe_fnWQ, S.evXY_mul, evXY_CC', aeval_C, aeval_mul, aeval_C, mul_inv,
    mul_comm (aeval S.x D)⁻¹, ← mul_assoc, mul_assoc (S.evXY W), mul_inv_cancel₀ hu', mul_one]

lemma fnWQ_C_self {D : C[X]} (hD : D ≠ 0) : S.fnWQ (Polynomial.C D) D = 1 := by
  apply Subtype.ext
  rw [coe_fnWQ, evXY_CC', mul_inv_cancel₀ (aeval_x_ne_zero₀ hD), OneMemClass.coe_one]

variable (B : Fin S.F.natDegree → C[X][X]) (D : C[X]) (i₀ : Fin S.F.natDegree)
  (δ : Fin S.F.natDegree → ℕ)

/-- The monic common denominator. -/
noncomputable def normD : C[X] := D * Polynomial.C D.leadingCoeff⁻¹

/-- The normalized basis: `D` at index `0`, the rest swapped and divided by `lc D`. -/
noncomputable def normB : Fin S.F.natDegree → C[X][X] := fun j ↦
  if j = S.idx0 then Polynomial.C (normD D)
  else B (Equiv.swap S.idx0 i₀ j) * Polynomial.C (Polynomial.C D.leadingCoeff⁻¹)

/-- The pole orders at infinity, swapped along. -/
noncomputable def normδ : Fin S.F.natDegree → ℕ := fun j ↦ δ (Equiv.swap S.idx0 i₀ j)

lemma normD_monic (hD : D ≠ 0) : (normD D).Monic := monic_mul_leadingCoeff_inv hD

lemma normD_ne_zero (hD : D ≠ 0) : normD D ≠ 0 := (normD_monic D hD).ne_zero

lemma normB_idx0 : normB B D i₀ S.idx0 = Polynomial.C (normD D) := by
  simp only [normB, ↓reduceIte]

lemma normδ_idx0 : normδ i₀ δ S.idx0 = δ i₀ := by
  simp only [normδ, Equiv.swap_apply_left]

lemma one_le_normδ (hpos : ∀ j, j ≠ i₀ → 1 ≤ δ j) (j : Fin S.F.natDegree) (hj : j ≠ S.idx0) :
    1 ≤ normδ i₀ δ j :=
  hpos _ fun h ↦ hj ((Equiv.swap S.idx0 i₀).injective (h.trans (Equiv.swap_apply_left _ _).symm))

/-- The constants by which `normB` rescales the old functions. -/
noncomputable def normc (a : C) : Fin S.F.natDegree → C := fun j ↦ if j = S.idx0 then a⁻¹ else 1

lemma normc_ne_zero {a : C} (ha : a ≠ 0) (j : Fin S.F.natDegree) : normc (S := S) a j ≠ 0 := by
  unfold normc; split_ifs <;> simp [ha]

/-- **Each normalized function is a nonzero constant times an old one.** -/
lemma fnWQ_normB (hD : D ≠ 0) (a : C) (ha : a ≠ 0)
    (hconst : S.fnWQ (B i₀) D = S.polyF (Polynomial.C a)) (j : Fin S.F.natDegree) :
    S.fnWQ (normB B D i₀ j) (normD D) =
      S.polyF (Polynomial.C (normc a j)) * S.fnWQ (B (Equiv.swap S.idx0 i₀ j)) D := by
  by_cases hj : j = S.idx0
  · subst hj
    rw [normB_idx0, fnWQ_C_self (normD_ne_zero D hD), Equiv.swap_apply_left, hconst, ← polyF_mul,
      ← Polynomial.C_mul]
    simp only [normc, ↓reduceIte, inv_mul_cancel₀ ha, Polynomial.C_1, polyF_one]
  · have hl : D.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hD)
    simp only [normB, normc, hj, ↓reduceIte, Polynomial.C_1, polyF_one, one_mul]
    exact fnWQ_mul_CC _ D hl

end CurveData

end Curves
