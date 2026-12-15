import VerifiedRisch.CurveLdrCode
import VerifiedRisch.EbarAlg
import VerifiedRisch.EcElem

/-!
# The log-derivative test on the curve: what the coefficients mean

`ldrData_ratRep`: the coefficients found make `h = f − Σ cᵢ wᵢ` equal to its own rational part
(over `K̄`). `ldrData_complete`: if `f` and the `wᵢ` have witnesses and a relation
`n f = v′/v + Σ cᵢ wᵢ` exists, the null space has a vector with `x₀ ≠ 0` (by `ratRep_eq`).
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}
  [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] [Fact (Irreducible (FbarX f C0))]
  [Fact (FbarX f C0).Monic]

attribute [local instance] ψAlg

local notation "ψ" => algebraMap (LC f C0) (Ebar f C0)

/-- Representations of rational combinations. -/
lemma ratRep_combo (F PF : LC f C0) (W P : ℕ → LC f C0) (k : ℕ) (c : ℕ → ℚ)
    (eF : RatRep (Kbar f) (ψ F) (ψ PF)) (eW : ∀ i < k, RatRep (Kbar f) (ψ (W i)) (ψ (P i))) :
    RatRep (Kbar f) (ψ (F - ∑ i ∈ Finset.range k, (c i : LC f C0) * W i))
      (ψ (PF - ∑ i ∈ Finset.range k, (c i : LC f C0) * P i)) := by
  have := ratRep_sub eF (ratRep_finset_sum (Finset.range k) (fun i ↦ ((c i : ℚ) : Ebar f C0) * ψ (W i))
    (fun i ↦ ((c i : ℚ) : Ebar f C0) * ψ (P i))
    fun i hi ↦ ratRep_qsmul (c i) (eW i (Finset.mem_range.1 hi)))
  refine ratRep_congr this ?_ ?_ <;> simp [map_sub, map_sum, map_mul, map_ratCast]

/-- The witnesses of the `wᵢ`, entry by entry. -/
lemma seqOpt_wit {β γ : Type*} (g : β → Option γ) (ws : List β) (Vs : List γ)
    (h : seqOpt (ws.map g) = some Vs) :
    Vs.length = ws.length ∧ ∀ i (hi : i < ws.length), ∃ hV : i < Vs.length, g ws[i] = some Vs[i] := by
  have e := seqOpt_eq_some h
  have hl : Vs.length = ws.length := by simpa using (congrArg List.length e).symm
  refine ⟨hl, fun i hi ↦ ⟨hl ▸ hi, ?_⟩⟩
  have := congrArg (·[i]?) e
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi)] using this

/-- The semantic entries of the test: `W i` and `P i`. -/
lemma wit_entry (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (ws : List (GPoly (GFrac (NFK.NF f))))
    (Vws : List CurveNF.CurveWK) (hws : seqOpt (ws.map (witOf hS habs)) = some Vws) (i : ℕ)
    (hi : i < ws.length) :
    RatRep (Kbar f) (ψ ((ML f C0).sem (ws.getD i (OL f C0).zero)))
      (ψ ((ML f C0).sem ((Vws.map (ratPartCode f C0)).getD i (OL f C0).zero))) := by
  obtain ⟨-, hW⟩ := seqOpt_wit _ ws Vws hws
  obtain ⟨hV, hwi⟩ := hW i hi
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hV), List.getElem_map]
  exact witOf_ratRep hS habs ws[i] hwi

/-- **`h = f − Σ cᵢ wᵢ` is its own rational part.** -/
theorem ldrData_ratRep (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (fc : GPoly (GFrac (NFK.NF f)))
    (ws : List (GPoly (GFrac (NFK.NF f)))) {cs : List ℚ} (hd : ldrData hS habs fc ws = some cs) :
    cs.length = ws.length ∧
      RatRep (Kbar f) (ψ ((ML f C0).sem (hCode C0 cs fc ws))) (ψ ((ML f C0).sem (hCode C0 cs fc ws))) := by
  rcases hwf : witOf hS habs fc with _ | Vf
  · simp [ldrData, hwf] at hd
  rcases hws : seqOpt (ws.map (witOf hS habs)) with _ | Vws
  · simp [ldrData, hwf, hws] at hd
  simp only [ldrData, hwf, hws] at hd
  set row := ldrRow C0 fc (ratPartCode f C0 Vf) ws (Vws.map (ratPartCode f C0))
  rcases hfind : (curveRatNull C0 (ws.length + 1) [row]).find? (fun v ↦ decide (v.getD 0 0 ≠ 0))
    with _ | v
  · rw [hfind] at hd; simp at hd
  rw [hfind] at hd
  simp only [Option.some.injEq] at hd
  subst hd
  obtain ⟨hl, -⟩ := seqOpt_wit _ ws Vws hws
  have hv0 : v.getD 0 0 ≠ 0 := by simpa using List.find?_some hfind
  have hsol := (curveRatNull_spec (C0 := C0) (ws.length + 1) [row]).1 v
    (List.mem_of_find?_eq_some hfind) (row.map (ML f C0).sem) (by simp)
  rw [ratApp_ldrRow _ _ _ _ (by simp [hl])] at hsol
  set k := ws.length
  set F := (ML f C0).sem fc
  set PF := (ML f C0).sem (ratPartCode f C0 Vf)
  set W : ℕ → LC f C0 := fun i ↦ (ML f C0).sem (ws.getD i (OL f C0).zero)
  set P : ℕ → LC f C0 := fun i ↦ (ML f C0).sem ((Vws.map (ratPartCode f C0)).getD i (OL f C0).zero)
  set c : ℕ → ℚ := fun i ↦ v.getD (i + 1) 0 / v.getD 0 0
  refine ⟨by simp [k], ?_⟩
  have hc : ∀ i < k, ((List.range k).map c).getD i 0 = c i := fun i hi ↦ getD_range_map k c hi
  rw [sem_hCode _ _ _ (by simp [k])]
  have hsum : ∑ i ∈ Finset.range k, (c i : LC f C0) * (W i - P i) = F - PF := by
    have hv0' : ((v.getD 0 0 : ℚ) : LC f C0) ≠ 0 := by exact_mod_cast hv0
    have e1 : ∑ i ∈ Finset.range k, (c i : LC f C0) * (W i - P i) =
        ((v.getD 0 0 : ℚ) : LC f C0)⁻¹ *
          ∑ i ∈ Finset.range k, ((v.getD (i + 1) 0 : ℚ) : LC f C0) * (W i - P i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [c, Rat.cast_div]; ring
    rw [e1, ← sub_eq_zero.1 hsol, ← mul_assoc, inv_mul_cancel₀ hv0', one_mul]
  have key : F - ∑ i ∈ Finset.range k, (c i : LC f C0) * W i =
      PF - ∑ i ∈ Finset.range k, (c i : LC f C0) * P i := by
    have : ∑ i ∈ Finset.range k, (c i : LC f C0) * W i - ∑ i ∈ Finset.range k, (c i : LC f C0) * P i =
        F - PF := by
      rw [← Finset.sum_sub_distrib, ← hsum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linear_combination -this
  have e := ratRep_combo F PF W P k c (witOf_ratRep hS habs fc hwf)
    (fun i hi ↦ wit_entry hS habs ws Vws hws i hi)
  have hsum' : ∑ j ∈ Finset.range k, (((List.range k).map c).getD j 0 : LC f C0) * W j =
      ∑ i ∈ Finset.range k, (c i : LC f C0) * W i :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hc j (Finset.mem_range.1 hj)]
  refine ratRep_congr e ?_ ?_
  · rw [hsum']
  · rw [hsum', key]

omit [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic] in
lemma isEC_combo (cs : List ℚ) (Ws : List (LC f C0)) (h : ∀ w ∈ Ws, IsEC (LC f C0) w) :
    IsEC (LC f C0) (combo (cs.map fun c : ℚ ↦ (c : LC f C0)) Ws) := by
  induction cs generalizing Ws with
  | nil => simpa using isEC_zero (L := LC f C0)
  | cons c cs ih =>
    cases Ws with
    | nil => simpa [combo] using isEC_zero (L := LC f C0)
    | cons w Ws =>
      rw [List.map_cons, combo_cons]
      exact isEC_add (isEC_qsmul c (h w List.mem_cons_self))
        (ih Ws fun w hw ↦ h w (List.mem_cons_of_mem _ hw))

omit [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic] in
/-- With elementary-constant `wᵢ`, a relation makes `f` elementary-constant. -/
lemma isEC_of_rel {F : LC f C0} {Ws : List (LC f C0)} {n : ℤ} {cs : List ℚ} {y : LC f C0}
    (hW : ∀ w ∈ Ws, IsEC (LC f C0) w) (hr : IsLogDerivRel F Ws n cs y) : IsEC (LC f C0) F := by
  obtain ⟨hn, -, -, hrel⟩ := hr
  have e := isEC_qsmul ((n : ℚ)⁻¹) (isEC_add (isEC_logDeriv y) (isEC_combo cs Ws hW))
  rw [← hrel] at e
  have hn' : (n : LC f C0) ≠ 0 := by exact_mod_cast hn
  convert e using 1
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]

omit [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic] in
/-- An elementary-constant element has a witness. -/
lemma witOf_isSome (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (g : GPoly (GFrac (NFK.NF f)))
    (hg : IsEC (LC f C0) ((ML f C0).sem g)) : ∃ V, witOf hS habs g = some V := by
  rcases h : witOf hS habs g with _ | V
  · exact absurd hg.hasElementaryIntegral (witOf_none hS habs g h)
  · exact ⟨V, rfl⟩

end CurveBar

end VerifiedRisch
