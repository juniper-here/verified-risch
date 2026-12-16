import VerifiedRisch.T3BasisInf

/-!
# Constants of a curve with a split fibre at infinity (milestone 2, T3a)

If the fibre above infinity splits over the base field `C` (`τ : InfSys`), every function that is
algebraic over `C` is in `C` (`InfSys.eq_const_of_isIntegral`): it and its inverse have no pole
along the branches of `τ`, so it has order `0` there, and subtracting its value at one branch
leaves a zero there.
-/

open Polynomial HahnSeries IntermediateField Differential

namespace Curves

variable {C L : Type*} [Field C] [Field L] [Algebra C L]

namespace CurveData

variable {S : CurveData C L}

lemma InfSys.ev_polyF (τ : S.InfSys) (k : Fin S.F.natDegree) (P : C[X]) :
    τ.ev k (S.polyF P) = infSub τ.N P := by
  rw [InfSys.ev, S.embG_polyF]

lemma InfSys.ev_polyF_C (τ : S.InfSys) (k : Fin S.F.natDegree) (a : C) :
    τ.ev k (S.polyF (Polynomial.C a)) = HahnSeries.C a := by
  rw [InfSys.ev_polyF, infSub, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- Functions algebraic over `C` have no pole along the branches of `τ`. -/
lemma InfSys.lowerBd_of_isIntegral (τ : S.InfSys) (k : Fin S.F.natDegree) (u : C⟮S.x⟯⟮S.y⟯)
    (hu : IsIntegral C (u : L)) : LowerBd (τ.ev k u) 0 := by
  obtain ⟨P, hP, hev⟩ := hu
  refine root_lowerBd (P.map HahnSeries.C) (hP.map _) 0 le_rfl (fun i _ ↦ ?_) _ ?_
  · rw [coeff_map, zero_mul]; exact lowerBd_C _
  have e : (∑ i ∈ Finset.range (P.natDegree + 1),
      S.polyF (Polynomial.C (P.coeff i)) * u ^ i) = 0 := by
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ← hev, eval₂_eq_sum_range]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [S.coe_polyF, aeval_C]
  have := congrArg (S.embG (infSub τ.N) (infSub_injective _ τ.hN) (τ.r k)
    (S.root_of_split _ τ.r τ.hs k)) e
  rw [map_sum, map_zero] at this
  rw [eval_map, eval₂_eq_sum_range, ← this]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, ← InfSys.ev, τ.ev_polyF_C]
  rfl

/-- **Functions algebraic over `C` are constants**, given a split fibre above infinity. -/
theorem InfSys.eq_const_of_isIntegral (τ : S.InfSys) (u : C⟮S.x⟯⟮S.y⟯)
    (hu : IsIntegral C (u : L)) :
    u = S.polyF (Polynomial.C
      ((τ.ev ⟨0, Nat.pos_of_ne_zero S.natDegree_F_ne_zero⟩ u).coeff 0)) := by
  set k₀ : Fin S.F.natDegree := ⟨0, Nat.pos_of_ne_zero S.natDegree_F_ne_zero⟩
  set a := (τ.ev k₀ u).coeff 0
  set g := S.embG (infSub τ.N) (infSub_injective _ τ.hN) (τ.r k₀)
    (S.root_of_split _ τ.r τ.hs k₀)
  have hg : ∀ w, τ.ev k₀ w = g w := fun _ ↦ rfl
  by_contra hne
  set v := u - S.polyF (Polynomial.C a)
  have hv : v ≠ 0 := sub_ne_zero.2 hne
  have hca : IsIntegral C ((S.polyF (Polynomial.C a) : C⟮S.x⟯⟮S.y⟯) : L) := by
    rw [S.coe_polyF, aeval_C]; exact isIntegral_algebraMap
  have hvi : IsIntegral C (v : L) := by
    have : (v : L) = (u : L) - ((S.polyF (Polynomial.C a) : C⟮S.x⟯⟮S.y⟯) : L) := rfl
    rw [this]; exact hu.sub hca
  have hvi' : IsIntegral C ((v⁻¹ : C⟮S.x⟯⟮S.y⟯) : L) := by
    rw [IntermediateField.coe_inv]
    exact isAlgebraic_iff_isIntegral.1 (IsAlgebraic.inv_iff.2 hvi.isAlgebraic)
  have h2 := nonneg_of_lowerBd (τ.lowerBd_of_isIntegral k₀ _ hvi')
  have hg0 : g v ≠ 0 := (map_ne_zero_iff _ g.injective).2 hv
  have h0 : (g v).coeff 0 = 0 := by
    rw [map_sub, ← hg, ← hg, τ.ev_polyF_C, HahnSeries.coeff_sub, HahnSeries.C_apply,
      coeff_single_same, sub_self]
  have h1 : 1 ≤ (g v).order := by
    have hnn := nonneg_of_lowerBd (τ.lowerBd_of_isIntegral k₀ _ hvi)
    rw [hg] at hnn
    rcases eq_or_lt_of_le hnn with h | h
    · have := mt HahnSeries.coeff_order_eq_zero.1 hg0
      rw [← h, h0] at this
      exact absurd rfl this
    · omega
  have hmul := order_mul hg0 ((map_ne_zero_iff _ g.injective).2 (inv_ne_zero hv))
  rw [← map_mul, mul_inv_cancel₀ hv, map_one, order_one] at hmul
  rw [hg] at h2
  omega

end CurveData

end Curves
