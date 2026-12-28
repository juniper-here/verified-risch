import VerifiedRisch.CurveEbarRoots
import VerifiedRisch.EbarConst
import VerifiedRisch.LdrRep
import VerifiedRisch.LdrPiNF
import VerifiedRisch.NfConv

/-!
# The rational part of an integral on the curve

For a witness `V` of an integral of `a ∈ L` (RTB's search), `ratPartCode V` is the code of
`Σⱼ π(cⱼ)·mean_R(uⱼ′/uⱼ)`, with `cⱼ ∈ ℚ(γ)` the witness's log coefficients, `π` the normalized
trace (`trNF`) and the mean over the roots of `R` (`meanCode`). Summing the witness identity over
the roots of `R` in `Ebar` (`conj_sum`) gives a representation `a = G′ + Σ eⱼδ·Uⱼδ′/Uⱼδ` with
`eⱼδ = cⱼ(δ)/d ∈ K̄`, and `π(eⱼδ) = π(cⱼ)/d` for every root `δ`, so its rational part is the image
of `ratPartCode V` (`witness_ratRep`).
-/

open Polynomial CPoly Differential Curves EllQuad.QCoords

set_option linter.unusedSectionVars false

namespace VerifiedRisch

instance nfk_isAlgebraic (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] :
    Algebra.IsAlgebraic ℚ (NFK.NF f) := ⟨fun _ ↦
  (isAlgebraic_algHom_iff (nfConv f).toRingHom.toRatAlgHom (nfConv f).injective).mp
    (CurveNF.nf_isAlgebraic f _)⟩

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (C0 : Curves.CurveProb (NFC.NF f))

instance kbar_isAlgebraic : Algebra.IsAlgebraic ℚ (Kbar f) :=
  Algebra.IsAlgebraic.trans ℚ (NFK.NF f) (Kbar f)

/-- `u′/u` in `LR`, as a code. -/
def dlogR {M : CPoly ℚ} (r : NFC.NF M) (u : αR f) : αR f :=
  CodeEval.divC (OR f C0 r) ((OR f C0 r).deriv u) u

/-- **The rational part of a witness's log part**, as a code of `L`:
`Σⱼ π(cⱼ) · mean_R(uⱼ′/uⱼ)`. -/
def ratPartCode (V : CurveNF.CurveWK) : GPoly (GFrac (NFK.NF f)) :=
  haveI : Fact (Irreducible (toPoly V.W.M.1)) := ⟨Kron.irredQ_sound _ V.W.M.2⟩
  let xy := xyCodes f C0 V.r V.W.mob
  if V.W.w.logs then
    CodeEval.sumC (OL f C0) ((List.finRange (dim (NFC.NF V.W.M.1))).map fun j ↦
      (OL f C0).mul (ratCode (OL f C0) (trNF V.W.M.1 (CurveData.cj (RingHom.id _) V.W.w.ws j).1))
        (meanCode f C0 V.r (dlogR f C0 V.r
          (uCode f C0 V.r xy.1 xy.2 (CurveProb.witAt V.W.w.ws j)))))
  else (OL f C0).zero

variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] [Fact (Irreducible (FbarX f C0))]
  [Fact (FbarX f C0).Monic]

attribute [local instance] ψAlg

/-- The sum over the roots of `R` in `Ebar` of `σ_δ(h)` is `d` times the mean of `h`. -/
lemma sum_roots_σ {M : CPoly ℚ} [Fact (Irreducible (toPoly M))] (r : NFC.NF M)
    [Fact (Irreducible (RL f C0 r))] [Fact (RL f C0 r).Monic] (h : (LC f C0)[X]) :
    (((RL f C0 r).map (algebraMap (LC f C0) (Ebar f C0))).roots.map fun δ ↦
      (h.map (algebraMap (LC f C0) (Ebar f C0))).eval δ).sum =
      ((RL f C0 r).natDegree : Ebar f C0) *
        algebraMap (LC f C0) (Ebar f C0) (ConjSum.mean (RL f C0 r) h) := by
  have hd0 : (RL f C0 r).natDegree ≠ 0 :=
    (Irreducible.natDegree_pos (Fact.out : Irreducible (RL f C0 r))).ne'
  rw [sum_roots_eval_map _ _ h (RL_monic f C0 r) (card_roots_RL_ebar f C0 r), ConjSum.mean,
    map_div₀, map_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hd0)]

lemma aux_mul_div {E : Type*} [Field E] (t A D : E) (hD : D ≠ 0) : t * A = t / D * (D * A) := by
  field_simp

/-- **The rational part of an integral, from a witness**: in `Ebar`, `f` has a representation
`G′ + Σ eⱼ·Uⱼ′/Uⱼ` with `eⱼ ∈ K̄` whose rational part is the image of `ratPartCode V`. -/
theorem witness_ratRep (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f)))
    (V : CurveNF.CurveWK) [Fact (Irreducible (toPoly V.W.M.1))]
    [Fact (Irreducible (RL f C0 V.r))] [Fact (RL f C0 V.r).Monic]
    (hr : aeval V.r (toPoly f) = 0) (hsrc : V.Src f (probOf f C0 a)) :
    RatRep (Kbar f) (algebraMap (LC f C0) (Ebar f C0) ((ML f C0).sem a))
      (algebraMap (LC f C0) (Ebar f C0) ((ML f C0).sem (ratPartCode f C0 V))) := by
  obtain ⟨hid, hnz⟩ := witness_codes f C0 hS habs a V hr hsrc
  set xy := xyCodes f C0 V.r V.W.mob with hxy
  set h := GPoly.toPoly (ML f C0) (vCode f C0 V.r xy.1 xy.2 V.W.P V.W.w.cs) with hh
  have hF : (ML f C0).sem a = AdjoinRoot.mk (FX f C0)
      (CPoly.toPoly (a.map (GFrac.sem (nfRischField f).M))) := by rw [ML_sem, toPoly_MX]
  rw [← hF] at hid
  cases hl : V.W.w.logs with
  | false =>
    simp only [hl, Bool.false_eq_true, ↓reduceIte, add_zero] at hid
    have e := ConjSum.conj_sum_nil (RL f C0 V.r) _ _ hid
    have hz : (ML f C0).sem (ratPartCode f C0 V) = 0 := by
      rw [ratPartCode]
      simp only [hl, Bool.false_eq_true, ↓reduceIte]
      exact (ML f C0).sem_zero
    rw [hz, map_zero, e, ← deriv_algebraMap]
    exact ratRep_deriv _
  | true =>
    simp only [hl, ↓reduceIte] at hid
    set n := dim (NFC.NF V.W.M.1)
    set cj : Fin n → NFC.NF V.W.M.1 := fun j ↦ CurveData.cj (RingHom.id _) V.W.w.ws j with hcj
    set uj : Fin n → αR f := fun j ↦ uCode f C0 V.r xy.1 xy.2 (CurveProb.witAt V.W.w.ws j)
      with huj
    set cp : Fin n → (LC f C0)[X] := fun j ↦ GPoly.toPoly (ML f C0) (κR f C0 (cj j)) with hcp
    set up : Fin n → (LC f C0)[X] := fun j ↦ GPoly.toPoly (ML f C0) (uj j) with hup
    have key := ConjSum.conj_sum (RL f C0 V.r) (E := Ebar f C0) ((ML f C0).sem a) h cp up hid
      (card_roots_RL_ebar f C0 V.r)
    set ψ := algebraMap (LC f C0) (Ebar f C0) with hψ
    set rts := ((RL f C0 V.r).map ψ).roots with hrts
    set d := (RL f C0 V.r).natDegree with hd
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2
      (Irreducible.natDegree_pos (Fact.out : Irreducible (RL f C0 V.r))).ne'
    -- `σ_δ` of a code of `LR`
    have hσ : ∀ δ (hδ : δ ∈ rts) (x : αR f),
        ConjSum.σ (RL f C0 V.r) δ hδ ((MR f C0 V.r).sem x) =
          ((GPoly.toPoly (ML f C0) x).map ψ).eval δ := fun δ hδ x ↦ by
      rw [MR_sem, ConjSum.σ_mk]
    have hlog : ∀ j, ∀ δ (hδ : δ ∈ rts), Differential.logDeriv (((up j).map ψ).eval δ) =
        ((GPoly.toPoly (ML f C0) (dlogR f C0 V.r (uj j))).map ψ).eval δ := fun j δ hδ ↦ by
      rw [← hσ δ hδ, ← hσ δ hδ, dlogR, CodeEval.sem_divC, (MR f C0 V.r).sem_deriv, map_div₀,
        ConjSum.σ_deriv, Differential.logDeriv]
    -- the rational part
    have hP : ψ ((ML f C0).sem (ratPartCode f C0 V)) =
        ∑ j, (rts.map fun δ ↦ (((trNF V.W.M.1 (cj j).1 / d : ℚ) : Ebar f C0)) *
          Differential.logDeriv (((up j).map ψ).eval δ)).sum := by
      rw [ratPartCode]
      simp only [hl, ↓reduceIte]
      rw [CodeEval.sem_sumC, List.map_map, map_list_sum, List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.comp_apply, (ML f C0).sem_mul, sem_ratCode, sem_meanCode, map_mul,
        map_ratCast]
      rw [Multiset.map_congr rfl fun δ hδ ↦ by rw [hlog j δ hδ], Multiset.sum_map_mul_left,
        sum_roots_σ f C0 V.r]
      push_cast
      have hdE : ((d : ℕ) : Ebar f C0) ≠ 0 := by exact_mod_cast hd0
      rw [← hd]
      exact aux_mul_div _ _ _ hdE
    refine ratRep_congr (ratRep_add (ratRep_deriv _) (ratRep_finset_sum Finset.univ _ _
      fun j _ ↦ ratRep_multiset_sum rts _ _ fun δ hδ ↦ ?_)) key.symm (by rw [hP, zero_add])
    have hU : ((up j).map ψ).eval δ ≠ 0 := by
      rw [← hσ δ hδ]
      exact (_root_.map_ne_zero _).2 (hnz hl j)
    obtain ⟨δ', rfl, hM⟩ := root_RL_ebar f C0 V.r δ hδ
    have hcoef : ((C (d : LC f C0)⁻¹ * cp j).map ψ).eval (algebraMap (Kbar f) (Ebar f C0) δ') =
        algebraMap (Kbar f) (Ebar f C0) ((d : Kbar f)⁻¹ * aeval δ' (toPoly (cj j).1)) := by
      rw [hcp]
      simp only [toPoly_κR, Polynomial.map_mul, map_C, Polynomial.map_map, eval_mul, eval_C,
        map_inv₀, map_natCast, map_mul, eval_map]
      rw [show ψ.comp (algebraMap ℚ (LC f C0)) =
        (algebraMap (Kbar f) (Ebar f C0)).comp (algebraMap ℚ (Kbar f)) from RingHom.ext_rat _ _,
        ← Polynomial.hom_eval₂, ← aeval_def]
    have hπ : ((piQ ((d : Kbar f)⁻¹ * aeval δ' (toPoly (cj j).1)) : ℚ) : Ebar f C0) =
        ((trNF V.W.M.1 (cj j).1 / d : ℚ) : Ebar f C0) := by
      congr 1
      rw [show (d : Kbar f)⁻¹ * aeval δ' (toPoly (cj j).1) =
        ((d : ℚ)⁻¹) • aeval δ' (toPoly (cj j).1) by rw [Rat.smul_def]; push_cast; rfl,
        map_smul, piQ_apply, piQf_aeval_nf V.W.M.1 δ' hM, smul_eq_mul, div_eq_inv_mul]
    rw [hcoef, ← hπ]
    exact ratRep_single _ _ hU

end CurveBar

end VerifiedRisch
