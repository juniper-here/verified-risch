import VerifiedRisch.CurveHolds

/-!
# Integration on the curve, as a search that always halts

`curveIntegrate hS habs a` checks a directly built certificate (`autoCertK`) and otherwise runs
the exhaustive search with growing bounds, stopping at the first bound where it answers
(`Nat.find`; such a bound exists by `decide_bar`). A witness gives `answerOf`; "no witness" gives
`nonElem`. `curveIntegrate_spec`: the result meets the interface's
specification. Since the search never gets a wrong answer at a larger bound
(`decideFirst_mono`), the first answer is the one at every large bound, where `decide_bar`
says it is complete.
-/

open Polynomial CPoly Differential Curves EllQuad.QCoords

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}

/-- The search answers at some bound. -/
theorem exists_answer (hS : C0.shapeOK = true) (habs : AbsIrr f C0)
    (a : GPoly (GFrac (NFK.NF f))) :
    ∃ N, (CurveNF.decideFirst f (probOf f C0 a) N).isSome := by
  have : Fact (Irreducible (FX f C0)) := ⟨fx_irreducible hS habs⟩
  have : Fact (FX f C0).Monic := ⟨fx_monic hS⟩
  have : Fact (Irreducible (FbarX f C0)) := ⟨fbarX_irreducible hS habs⟩
  have : Fact (FbarX f C0).Monic := ⟨fbarX_monic hS⟩
  obtain ⟨N₀, h⟩ := decide_bar hS habs a
  obtain ⟨o, ho, -⟩ := h N₀ le_rfl
  exact ⟨N₀, by rw [ho]; rfl⟩

/-- The first bound where the search answers. -/
def searchN (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f))) : ℕ :=
  Nat.find (exists_answer hS habs a)

/-- The search's answer at its bound, computed without running the built certificate twice. -/
def ansOf (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f))) :
    Option (Option CurveNF.CurveWK) :=
  match CurveNF.autoAns f (probOf f C0 a) with
  | some o => some o
  | none => CurveNF.decideEnumKW f (probOf f C0 a) (searchN hS habs a)

lemma ansOf_eq (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f))) :
    ansOf hS habs a = CurveNF.decideFirst f (probOf f C0 a) (searchN hS habs a) := by
  unfold ansOf CurveNF.decideFirst
  cases CurveNF.autoAns f (probOf f C0 a) <;> rfl

/-- **Integration on the curve.** -/
def curveIntegrate (hS : C0.shapeOK = true) (habs : AbsIrr f C0)
    (a : GPoly (GFrac (NFK.NF f))) : IntResult (GPoly (GFrac (NFK.NF f))) :=
  match ansOf hS habs a with
  | some (some V) => answerOf f C0 V
  | _ => .nonElem

/-- **Integration on the curve meets the specification**: an elementary antiderivative, or a
proof that there is none. -/
theorem curveIntegrate_spec [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]
    (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f))) :
    IntSpec (ML f C0).sem (GPoly.toPoly (ML f C0)) ((ML f C0).sem a)
      (curveIntegrate hS habs a) := by
  have : Fact (Irreducible (FbarX f C0)) := ⟨fbarX_irreducible hS habs⟩
  have : Fact (FbarX f C0).Monic := ⟨fbarX_monic hS⟩
  have hfind := Nat.find_spec (exists_answer hS habs a)
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 hfind
  obtain ⟨N₀, h⟩ := decide_bar hS habs a
  obtain ⟨o, ho, hE, hsrc⟩ := h (max (searchN hS habs a) N₀) (le_max_right _ _)
  have hoo : o' = o := Option.some_injective _
    ((CurveNF.decideFirst_mono f ho' (le_max_left _ _)).symm.trans ho)
  subst hoo
  have hN : CurveNF.decideFirst f (probOf f C0 a) (searchN hS habs a) = some o' := ho'
  unfold curveIntegrate
  rw [ansOf_eq, hN]
  cases o' with
  | none =>
    intro hE'
    have hsem : (ML f C0).sem a =
        AdjoinRoot.mk (FX f C0) (CPoly.toPoly (a.map (GFrac.sem (nfRischField f).M))) := by
      rw [ML_sem, toPoly_MX]
    rw [hsem] at hE'
    exact absurd (hE hE') (by simp)
  | some V =>
    have : Fact (Irreducible (toPoly V.W.M.1)) := ⟨Kron.irredQ_sound _ V.W.M.2⟩
    obtain ⟨hr, -⟩ := hsrc V rfl
    have : Fact (Irreducible (RL f C0 V.r)) := ⟨RL_irreducible f C0 V.r (hr := hr)⟩
    have : Fact (RL f C0 V.r).Monic := ⟨RL_monic f C0 V.r⟩
    exact answerOf_spec f C0 hS habs a V hr (hsrc V rfl)

end CurveBar

end VerifiedRisch
