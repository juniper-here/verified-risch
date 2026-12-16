import VerifiedRisch.T3Const

/-!
# Changing a basis by a permutation and nonzero constants (milestone 2, T3a)

RTB's local conditions (`RegAt`, `IndepAt`, `PoleBd`, `IndepInf`) depend only on the functions
`Bⱼ/D`, and survive permuting them and scaling each by a nonzero constant. This is how Round 2's
basis is normalized to RTB's shape (`w₀ = 1`, `D` monic).
-/

open Polynomial HahnSeries IntermediateField Differential

namespace Curves

variable {C L : Type*} [Field C] [Field L] [Algebra C L]

namespace CurveData

variable {S : CurveData C L}

lemma LocSys.ev_polyF_C_mul (σ : S.LocSys) (k : Fin S.F.natDegree) (a : C)
    (f : C⟮S.x⟯⟮S.y⟯) : σ.ev k (S.polyF (Polynomial.C a) * f) = HahnSeries.C a * σ.ev k f := by
  simp only [LocSys.ev, map_mul, S.embG_polyF, branchSub_C_eq, Algebra.algebraMap_self,
    RingHom.id_apply]

lemma InfSys.ev_polyF_C_mul (τ : S.InfSys) (k : Fin S.F.natDegree) (a : C)
    (f : C⟮S.x⟯⟮S.y⟯) : τ.ev k (S.polyF (Polynomial.C a) * f) = HahnSeries.C a * τ.ev k f := by
  have := τ.ev_polyF_C k a
  simp only [InfSys.ev] at this ⊢
  rw [map_mul, this]

variable {B B' : Fin S.F.natDegree → C[X][X]} {D D' : C[X]}
  (e : Equiv.Perm (Fin S.F.natDegree)) (c : Fin S.F.natDegree → C)
  (h : ∀ j, S.fnWQ (B' j) D' = S.polyF (Polynomial.C (c j)) * S.fnWQ (B (e j)) D)

include h

theorem regAt_reindex (σ : S.LocSys) (hR : RegAt σ B D) : RegAt σ B' D' := fun j k ↦ by
  rw [h, σ.ev_polyF_C_mul]
  simpa using (lowerBd_C (c j)).mul (hR (e j) k)

theorem poleBd_reindex (τ : S.InfSys) {δ δ' : Fin S.F.natDegree → ℕ} (hδ : ∀ j, δ' j = δ (e j))
    (hP : PoleBd τ B D δ) : PoleBd τ B' D' δ' := fun j k ↦ by
  rw [h, τ.ev_polyF_C_mul, hδ]
  simpa using (lowerBd_C (c j)).mul (hP (e j) k)

theorem indepAt_reindex (hc : ∀ j, c j ≠ 0) (σ : S.LocSys) (hI : IndepAt σ B D) :
    IndepAt σ B' D' := by
  intro a ha
  have h0 := hI (fun i ↦ a (e.symm i) * c (e.symm i)) fun k ↦ by
    convert ha k using 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h, σ.ev_polyF_C_mul, Equiv.symm_apply_apply, map_mul, mul_assoc]
  funext j
  have := congrFun h0 (e j)
  simp only [Equiv.symm_apply_apply, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_right (hc j)

theorem indepInf_reindex (hc : ∀ j, c j ≠ 0) (τ : S.InfSys) {δ δ' : Fin S.F.natDegree → ℕ}
    (hδ : ∀ j, δ' j = δ (e j)) (hI : IndepInf τ B D δ) : IndepInf τ B' D' δ' := by
  intro a ha
  have h0 := hI (fun i ↦ a (e.symm i) * c (e.symm i)) fun k ↦ by
    convert ha k using 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h, τ.ev_polyF_C_mul, Equiv.symm_apply_apply, map_mul, hδ]
    ring
  funext j
  have := congrFun h0 (e j)
  simp only [Equiv.symm_apply_apply, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_right (hc j)

end CurveData

end Curves
