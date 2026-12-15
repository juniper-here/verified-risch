import VerifiedRisch.CurveWit
import VerifiedRisch.CurveLdrTest
import VerifiedRisch.LdrKtCode
import VerifiedRisch.AdjoinSpecs

/-!
# The log-derivative test on the curve: the relation's coefficients

For `n f = v′/v + Σ cᵢ wᵢ`: find the witnesses of `f, w₁, …, wₖ` (`witOf`) and their rational
parts `P(g)` (`ratPartCode`), and a rational vector `x` with `x₀ (f − P(f)) − Σ xᵢ₊₁ (wᵢ − P(wᵢ)) = 0`
and `x₀ ≠ 0` (`ratNull` of the curve, one row). `ldrData` returns `cᵢ = xᵢ₊₁ / x₀`; then
`h = f − Σ cᵢ wᵢ` equals its own rational part (`ldrData_ratRep`).
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}

/-- The curve's null space of rational vectors. -/
def curveRatNull (C0 : Curves.CurveProb (NFC.NF f)) (N : ℕ)
    (rows : List (List (GPoly (GFrac (NFK.NF f))))) : List (List ℚ) :=
  algRatNull (xOps (nfOps f)) (fxCode f C0) N rows

/-- `g − P` as a code. -/
def subC (C0 : Curves.CurveProb (NFC.NF f)) (g P : GPoly (GFrac (NFK.NF f))) :
    GPoly (GFrac (NFK.NF f)) :=
  (OL f C0).add g ((OL f C0).neg P)

/-- The row `[f − P(f), −(w₁ − P(w₁)), …]`. -/
def ldrRow (C0 : Curves.CurveProb (NFC.NF f)) (fc Pf : GPoly (GFrac (NFK.NF f)))
    (ws Ps : List (GPoly (GFrac (NFK.NF f)))) : List (GPoly (GFrac (NFK.NF f))) :=
  subC C0 fc Pf :: List.zipWith (fun w P ↦ (OL f C0).neg (subC C0 w P)) ws Ps

/-- **The coefficients `cᵢ`** of a relation, if the witnesses exist and the null space has a
vector with `x₀ ≠ 0`. -/
def ldrData (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (fc : GPoly (GFrac (NFK.NF f)))
    (ws : List (GPoly (GFrac (NFK.NF f)))) : Option (List ℚ) :=
  match witOf hS habs fc, seqOpt (ws.map (witOf hS habs)) with
  | some Vf, some Vws =>
    match (curveRatNull C0 (ws.length + 1) [ldrRow C0 fc (ratPartCode f C0 Vf) ws
        (Vws.map (ratPartCode f C0))]).find? (fun v ↦ decide (v.getD 0 0 ≠ 0)) with
    | some v => some ((List.range ws.length).map fun i ↦ v.getD (i + 1) 0 / v.getD 0 0)
    | none => none
  | _, _ => none

/-- `h = f − Σ cᵢ wᵢ` as a code. -/
def hCode (C0 : Curves.CurveProb (NFC.NF f)) (cs : List ℚ) (fc : GPoly (GFrac (NFK.NF f)))
    (ws : List (GPoly (GFrac (NFK.NF f)))) : GPoly (GFrac (NFK.NF f)) :=
  subC C0 fc (fcombo (OL f C0) cs ws)

variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

omit [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] in
lemma curveRatNull_spec [hi : Fact (Irreducible (FX f C0))] [hm : Fact (FX f C0).Monic] (N : ℕ)
    (rows : List (List (GPoly (GFrac (NFK.NF f))))) :
    RatNullSpec N (rows.map fun ρ ↦ ρ.map (ML f C0).sem) (curveRatNull C0 N rows) := by
  exact @adjoinVia_ratNull_spec _ _ _ _ _ _ (Level.baseNf f).R (fxCode f C0) (FX f C0) hi hm
    (toPoly_fxCode f C0) N rows

lemma sem_subC (g P : GPoly (GFrac (NFK.NF f))) :
    (ML f C0).sem (subC C0 g P) = (ML f C0).sem g - (ML f C0).sem P := by
  rw [subC, (ML f C0).sem_add, (ML f C0).sem_neg, sub_eq_add_neg]

lemma sem_hCode (cs : List ℚ) (fc : GPoly (GFrac (NFK.NF f))) (ws : List (GPoly (GFrac (NFK.NF f))))
    (hl : ws.length ≤ cs.length) :
    (ML f C0).sem (hCode C0 cs fc ws) = (ML f C0).sem fc -
      ∑ j ∈ Finset.range ws.length, (cs.getD j 0 : LC f C0) * (ML f C0).sem (ws.getD j (OL f C0).zero) := by
  rw [hCode, sem_subC, sem_fcombo (ML f C0) cs ws hl]

lemma getD_zipWith {β γ δ : Type*} (g : β → γ → δ) (l₁ : List β) (l₂ : List γ) (a : β) (b : γ)
    (d : δ) {i : ℕ} (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    (List.zipWith g l₁ l₂).getD i d = g (l₁.getD i a) (l₂.getD i b) := by
  rw [List.getD_eq_getElem _ _ (by simp [h₁, h₂]), List.getElem_zipWith,
    List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂]

/-- **The row, applied to a rational vector.** -/
lemma ratApp_ldrRow (fc Pf : GPoly (GFrac (NFK.NF f))) (ws Ps : List (GPoly (GFrac (NFK.NF f))))
    (hl : Ps.length = ws.length) (x : ℕ → ℚ) :
    ratApp (ws.length + 1) ((ldrRow C0 fc Pf ws Ps).map (ML f C0).sem) x =
      (x 0 : LC f C0) * ((ML f C0).sem fc - (ML f C0).sem Pf) -
        ∑ i ∈ Finset.range ws.length, (x (i + 1) : LC f C0) *
          ((ML f C0).sem (ws.getD i (OL f C0).zero) - (ML f C0).sem (Ps.getD i (OL f C0).zero)) := by
  rw [ratApp, Finset.sum_range_succ', sub_eq_add_neg, add_comm (_ * _),
    ← Finset.sum_neg_distrib (f := fun i ↦ (x (i + 1) : LC f C0) *
      ((ML f C0).sem (ws.getD i (OL f C0).zero) - (ML f C0).sem (Ps.getD i (OL f C0).zero)))]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi := Finset.mem_range.1 hi
    rw [getD_map_sem (ML f C0), ldrRow, List.getD_cons_succ,
      getD_zipWith _ _ _ (OL f C0).zero (OL f C0).zero _ hi (hl ▸ hi), (ML f C0).sem_neg, sem_subC]
    ring
  · rw [getD_map_sem (ML f C0), ldrRow, List.getD_cons_zero, sem_subC, mul_comm]

end CurveBar

end VerifiedRisch
