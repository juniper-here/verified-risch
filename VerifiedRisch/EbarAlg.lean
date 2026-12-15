import VerifiedRisch.CurveRatPart

/-!
# `Ebar` is algebraic over the curve field `L`

Through `ψbar`, `Ebar = K̄(x)(y)` is algebraic over `L = K(x)(y)`: `K̄` is algebraic over `ℚ`, and
`x`, `y` come from `L` (`ebar_isAlgebraic`).
-/

open Polynomial CPoly Differential Curves IntermediateField

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))
  [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] [Fact (Irreducible (FbarX f C0))]
  [Fact (FbarX f C0).Monic]

attribute [local instance] ρAlg ψAlg

instance ebar_isAlgebraic : Algebra.IsAlgebraic (LC f C0) (Ebar f C0) := by
  have hT : IsScalarTower ℚ (LC f C0) (Ebar f C0) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp [eq_ratCast]
  let S : Subfield (Ebar f C0) := (algebraicClosure (LC f C0) (Ebar f C0)).toSubfield
  have hmem : ∀ z, IsAlgebraic (LC f C0) z → z ∈ S := fun z hz ↦
    (mem_algebraicClosure_iff (F := LC f C0) (E := Ebar f C0)).2 hz
  have hK : ∀ k : Kbar f, algebraMap (Kbar f) (Ebar f C0) k ∈ S := fun k ↦
    hmem _ ((((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) k).algHom
      (algebraMap (Kbar f) (Ebar f C0)).toRatAlgHom)).tower_top (LC f C0))
  have hx : xb f C0 ∈ S := by
    refine hmem _ ?_
    have : xb f C0 = algebraMap (LC f C0) (Ebar f C0) (AdjoinRoot.of _ RatFunc.X) := by
      rw [ψAlg_apply, ψbar_of, ratFuncMap_X]; rfl
    rw [this]; exact isAlgebraic_algebraMap _
  have hy : AdjoinRoot.root (FbarX f C0) ∈ S := by
    refine hmem _ ?_
    rw [← ψbar_root f C0, ← ψAlg_apply]; exact isAlgebraic_algebraMap _
  let T1 : IntermediateField (Kbar f) (Ebar f C0) := S.toIntermediateField hK
  have h1 : (Kbar f)⟮xb f C0⟯ ≤ T1 := IntermediateField.adjoin_simple_le_iff.2 hx
  let T2 : IntermediateField (Kbar f)⟮xb f C0⟯ (Ebar f C0) :=
    S.toIntermediateField fun w ↦ h1 w.2
  have h2 : (Kbar f)⟮xb f C0⟯⟮AdjoinRoot.root (FbarX f C0)⟯ ≤ T2 :=
    IntermediateField.adjoin_simple_le_iff.2 hy
  exact ⟨fun z ↦ (mem_algebraicClosure_iff (F := LC f C0) (E := Ebar f C0)).1
    (h2 (ebar_gen z))⟩

end CurveBar

end VerifiedRisch
