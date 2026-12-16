import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The residue field of a place, with its derivation

If a derivation `D` of `L` maps the valuation ring `A` of `ν` into itself and its maximal ideal
into itself, it induces a derivation of the residue field `k = A / 𝔪` (`resDeriv_mk`).
-/

open Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.Res

variable {L : Type*} [Field L] [Differential L] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (ν : Valuation L Γ) (h1 : ∀ x, ν x ≤ 1 → ν x′ ≤ 1) (h2 : ∀ x, ν x < 1 → ν x′ < 1)

/-- The residue field of `ν`. -/
abbrev ResF := IsLocalRing.ResidueField ν.valuationSubring

include h1 in
/-- The derivation on the valuation ring. -/
def derA (a : ν.valuationSubring) : ν.valuationSubring := ⟨(a : L)′, h1 _ a.2⟩

lemma mem_max_iff (a : ν.valuationSubring) :
    a ∈ IsLocalRing.maximalIdeal ν.valuationSubring ↔ ν a < 1 :=
  Valuation.mem_maximalIdeal_iff (v := ν)

include h2 in
lemma derA_mem (a : ν.valuationSubring) (ha : a ∈ IsLocalRing.maximalIdeal ν.valuationSubring) :
    derA ν h1 a ∈ IsLocalRing.maximalIdeal ν.valuationSubring := by
  rw [mem_max_iff] at ha ⊢; exact h2 _ ha

/-- The map induced on the residue field. -/
def resD : ResF ν → ResF ν := fun q ↦ Quotient.liftOn' q
  (fun a ↦ IsLocalRing.residue ν.valuationSubring (derA ν h1 a)) (fun a b hab ↦ by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    have hab' : a - b ∈ IsLocalRing.maximalIdeal ν.valuationSubring :=
      (Submodule.quotientRel_def _).1 hab
    have := derA_mem ν h1 h2 _ hab'
    convert this using 1
    ext; simp [derA])

lemma resD_mk (a : ν.valuationSubring) :
    resD ν h1 h2 (IsLocalRing.residue _ a) = IsLocalRing.residue _ (derA ν h1 a) := rfl

lemma residue_surj : Function.Surjective (IsLocalRing.residue ν.valuationSubring) :=
  Ideal.Quotient.mk_surjective

/-- The residue derivation, as an additive map. -/
noncomputable def resDAdd : ResF ν →+ ResF ν where
  toFun := resD ν h1 h2
  map_zero' := by
    rw [← map_zero (IsLocalRing.residue ν.valuationSubring), resD_mk]
    congr 1; ext; simp [derA]
  map_add' := fun x y ↦ by
    obtain ⟨a, rfl⟩ := residue_surj ν x
    obtain ⟨b, rfl⟩ := residue_surj ν y
    rw [← map_add, resD_mk, resD_mk, resD_mk, ← map_add]
    congr 1; ext; simp [derA]

/-- **The residue derivation.** -/
noncomputable def resDeriv : Derivation ℤ (ResF ν) (ResF ν) :=
  Derivation.mk' (resDAdd ν h1 h2).toIntLinearMap fun x y ↦ by
    obtain ⟨a, rfl⟩ := residue_surj ν x
    obtain ⟨b, rfl⟩ := residue_surj ν y
    simp only [smul_eq_mul]
    show resD ν h1 h2 (IsLocalRing.residue _ a * IsLocalRing.residue _ b) =
      IsLocalRing.residue _ a * resD ν h1 h2 (IsLocalRing.residue _ b) +
        IsLocalRing.residue _ b * resD ν h1 h2 (IsLocalRing.residue _ a)
    rw [← map_mul, resD_mk, resD_mk, resD_mk, ← map_mul, ← map_mul, ← map_add]
    congr 1; ext; simp [derA, Derivation.leibniz]

lemma resDeriv_mk (a : ν.valuationSubring) :
    resDeriv ν h1 h2 (IsLocalRing.residue _ a) = IsLocalRing.residue _ (derA ν h1 a) := rfl

end VerifiedRisch.Res
