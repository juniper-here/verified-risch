import VerifiedRisch.CurveRatPart
import VerifiedRisch.CurveIntegrate

/-!
# The witness of an integral on the curve

`witOf a` is RTB's search answer for `a ∈ L` at the bound where it answers (`searchN`): a witness
`V` of an elementary integral, or `none`, which proves that `a` has no elementary integral.
-/

open Polynomial CPoly Differential Curves EllQuad.QCoords

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}

/-- The witness of an integral of `a`, if there is one. -/
def witOf (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f))) :
    Option CurveNF.CurveWK :=
  match CurveNF.decideEnumKW f (probOf f C0 a) (searchN hS habs a) with
  | some (some V) => some V
  | _ => none

/-- The search's answer at its bound, with what it proves. -/
lemma witOf_facts [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f))) :
    ∃ o, CurveNF.decideEnumKW f (probOf f C0 a) (searchN hS habs a) = some o ∧
      (HasElementaryIntegral (AdjoinRoot.mk (FX f C0)
        (CPoly.toPoly (a.map (GFrac.sem (nfRischField f).M)))) → o.isSome) ∧
      ∀ V, o = some V → V.Src f (probOf f C0 a) := by
  have : Fact (Irreducible (FbarX f C0)) := ⟨fbarX_irreducible hS habs⟩
  have : Fact (FbarX f C0).Monic := ⟨fbarX_monic hS⟩
  have hfind := Nat.find_spec (exists_answer hS habs a)
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 hfind
  obtain ⟨N₀, h⟩ := decide_bar hS habs a
  obtain ⟨o, ho, hE, hsrc⟩ := h (max (searchN hS habs a) N₀) (le_max_right _ _)
  have hoo : o' = o := Option.some_injective _
    ((CurveNF.decideEnumKW_mono f ho' (le_max_left _ _)).symm.trans ho)
  subst hoo
  exact ⟨o', ho', hE, hsrc⟩

/-- A witness comes from the search, with its root of `f`. -/
theorem witOf_some [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f)))
    {V : CurveNF.CurveWK} (hV : witOf hS habs a = some V) :
    V.Src f (probOf f C0 a) := by
  obtain ⟨o, ho, -, hsrc⟩ := witOf_facts hS habs a
  unfold witOf at hV
  rw [ho] at hV
  rcases o with _ | V'
  · simp at hV
  · simp only [Option.some.injEq] at hV
    subst hV
    exact hsrc V' rfl

/-- No witness: `a` has no elementary integral. -/
theorem witOf_none [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]
    (hS : C0.shapeOK = true) (habs : AbsIrr f C0)
    (a : GPoly (GFrac (NFK.NF f))) (hV : witOf hS habs a = none) :
    ¬ HasElementaryIntegral ((ML f C0).sem a) := by
  obtain ⟨o, ho, hE, -⟩ := witOf_facts hS habs a
  unfold witOf at hV
  rw [ho] at hV
  rcases o with _ | V'
  · intro hE'
    have hsem : (ML f C0).sem a =
        AdjoinRoot.mk (FX f C0) (CPoly.toPoly (a.map (GFrac.sem (nfRischField f).M))) := by
      rw [ML_sem, toPoly_MX]
    rw [hsem] at hE'
    exact absurd (hE hE') (by simp)
  · simp at hV

attribute [local instance] ψAlg

/-- **A witness gives the rational part** of `a` in `Ebar`: the image of `ratPartCode V`. -/
theorem witOf_ratRep [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]
    (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f)))
    {V : CurveNF.CurveWK} (hV : witOf hS habs a = some V) :
    haveI : Fact (Irreducible (FbarX f C0)) := ⟨fbarX_irreducible hS habs⟩
    haveI : Fact (FbarX f C0).Monic := ⟨fbarX_monic hS⟩
    RatRep (Kbar f) (algebraMap (LC f C0) (Ebar f C0) ((ML f C0).sem a))
      (algebraMap (LC f C0) (Ebar f C0) ((ML f C0).sem (ratPartCode f C0 V))) := by
  have : Fact (Irreducible (FbarX f C0)) := ⟨fbarX_irreducible hS habs⟩
  have : Fact (FbarX f C0).Monic := ⟨fbarX_monic hS⟩
  have hsrc := witOf_some hS habs a hV
  have : Fact (Irreducible (toPoly V.W.M.1)) := ⟨Kron.irredQ_sound _ V.W.M.2⟩
  obtain ⟨hr, -⟩ := id hsrc
  have : Fact (Irreducible (RL f C0 V.r)) := ⟨RL_irreducible f C0 V.r (hr := hr)⟩
  have : Fact (RL f C0 V.r).Monic := ⟨RL_monic f C0 V.r⟩
  exact witness_ratRep f C0 hS habs a V hr hsrc

end CurveBar

end VerifiedRisch
