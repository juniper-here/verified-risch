import VerifiedRisch.CurveMean

/-!
# The curve level's answer from a witness

From a witness `V` of RTB's search, `answerOf V` is `elem g logs` with `g` the mean of `v` over
the conjugates of `γ` and one log term `(R, cⱼ/d, uⱼ)` per `j` when the witness has a logarithmic
part. `answerOf_spec`: it meets the interface's specification, `f = g′ + Σ (log terms)` in every
extension where `R` splits, with constant coefficients.
-/

open Polynomial CPoly Differential Curves EllQuad.QCoords

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))

/-- The log terms of a witness. -/
def logsOf (V : CurveNF.CurveWK) : List (LogTerm (GPoly (GFrac (NFK.NF f)))) :=
  haveI : Fact (Irreducible (toPoly V.W.M.1)) := ⟨Kron.irredQ_sound _ V.W.M.2⟩
  let xy := xyCodes f C0 V.r V.W.mob
  if V.W.w.logs then
    (List.finRange (dim (NFC.NF V.W.M.1))).map fun j ↦
      ⟨rCode f V.r,
        GPoly.smul (OL f C0) ((OL f C0).inv ((OL f C0).natCast (dR f V.r)))
          (κR f C0 (CurveData.cj (RingHom.id _) V.W.w.ws j)),
        uCode f C0 V.r xy.1 xy.2 (CurveProb.witAt V.W.w.ws j)⟩
  else []

/-- **The answer from a witness.** -/
def answerOf (V : CurveNF.CurveWK) : IntResult (GPoly (GFrac (NFK.NF f))) :=
  haveI : Fact (Irreducible (toPoly V.W.M.1)) := ⟨Kron.irredQ_sound _ V.W.M.2⟩
  let xy := xyCodes f C0 V.r V.W.mob
  .elem (meanCode f C0 V.r (vCode f C0 V.r xy.1 xy.2 V.W.P V.W.w.cs)) (logsOf f C0 V)

lemma toPoly_MX (a : GPoly (GFrac (NFK.NF f))) :
    GPoly.toPoly (MX f) a = CPoly.toPoly (a.map (GFrac.sem (nfRischField f).M)) := by
  induction a with
  | nil => rfl
  | cons c a ih => rw [GPoly.toPoly_cons, List.map_cons, CPoly.toPoly_cons, ih]; rfl

variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

attribute [local instance] γAlg nfMDiff

/-- **The answer from a witness meets the specification.** -/
theorem answerOf_spec (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f)))
    (V : CurveNF.CurveWK) [Fact (Irreducible (toPoly V.W.M.1))]
    [Fact (Irreducible (RL f C0 V.r))] [Fact (RL f C0 V.r).Monic]
    (hr : aeval V.r (toPoly f) = 0) (hsrc : V.Src f (probOf f C0 a)) :
    IntSpec (ML f C0).sem (GPoly.toPoly (ML f C0)) ((ML f C0).sem a) (answerOf f C0 V) := by
  obtain ⟨hid, hnz⟩ := witness_codes f C0 hS habs a V hr hsrc
  set xy := xyCodes f C0 V.r V.W.mob with hxy
  set h := GPoly.toPoly (ML f C0) (vCode f C0 V.r xy.1 xy.2 V.W.P V.W.w.cs) with hh
  have hF : (ML f C0).sem a = AdjoinRoot.mk (FX f C0)
      (CPoly.toPoly (a.map (GFrac.sem (nfRischField f).M))) := by rw [ML_sem, toPoly_MX]
  rw [← hF] at hid
  change Holds _ ((ML f C0).sem (meanCode f C0 V.r _)) _
  rw [sem_meanCode]
  cases hl : V.W.w.logs with
  | false =>
    have hnil : logsOf f C0 V = [] := by simp [logsOf, hl]
    rw [hnil, List.map_nil, holds_nil_iff]
    simp only [hl, Bool.false_eq_true, ↓reduceIte, add_zero] at hid
    exact ConjSum.conj_sum_nil (RL f C0 V.r) _ _ hid
  | true =>
    simp only [hl, ↓reduceIte] at hid
    set n := dim (NFC.NF V.W.M.1)
    set cp : Fin n → (LC f C0)[X] := fun j ↦
      GPoly.toPoly (ML f C0) (κR f C0 (CurveData.cj (RingHom.id _) V.W.w.ws j)) with hcp
    set up : Fin n → (LC f C0)[X] := fun j ↦
      GPoly.toPoly (ML f C0) (uCode f C0 V.r xy.1 xy.2 (CurveProb.witAt V.W.w.ws j)) with hup
    have hlist : (logsOf f C0 V).map (fun l ↦ (⟨GPoly.toPoly (ML f C0) l.R,
        GPoly.toPoly (ML f C0) l.C, GPoly.toPoly (ML f C0) l.S⟩ : LogPoly (LC f C0))) =
        (List.finRange n).map fun j ↦ ⟨RL f C0 V.r, C ((RL f C0 V.r).natDegree : LC f C0)⁻¹ * cp j,
          up j⟩ := by
      simp only [logsOf, hl, ↓reduceIte, List.map_map]
      refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_apply, toPoly_rCode, GPoly.toPoly_smul, (ML f C0).sem_inv,
        (ML f C0).sem_natCast, dR_eq f C0 V.r]
      rfl
    rw [hlist]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have hfin : List.finRange n = [] :=
        List.eq_nil_of_length_eq_zero (by rw [List.length_finRange, hn])
      have : IsEmpty (Fin n) := hn ▸ Fin.isEmpty'
      rw [hfin, List.map_nil, holds_nil_iff]
      rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hid
      exact ConjSum.conj_sum_nil (RL f C0 V.r) _ _ hid
    · intro E _ _ _ _ hsplit
      have hc : Multiset.card ((RL f C0 V.r).map (algebraMap (LC f C0) E)).roots =
          (RL f C0 V.r).natDegree :=
        hsplit _ (List.mem_map.2 ⟨⟨0, hn⟩, List.mem_finRange _, rfl⟩)
      have key := ConjSum.conj_sum (RL f C0 V.r) (E := E) ((ML f C0).sem a) h cp up hid hc
      refine ⟨fun l hl γ hγ ↦ ?_, ?_⟩
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
        refine ConjSum.const_at_root _ (cp j) ?_ γ hγ
        change ((MR f C0 V.r).sem (κR f C0 _))′ = 0
        rw [sem_κR]
        exact γR_deriv f C0 V.r _
      · rw [key, List.map_map, ← Fin.sum_univ_def]
        rfl

end CurveBar

end VerifiedRisch
