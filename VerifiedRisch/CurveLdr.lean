import VerifiedRisch.CurveLdrComplete
import VerifiedRisch.ExpDescent

/-!
# The log-derivative test on the curve (DESIGN D7)

`ldrCurve f ws` decides `n f = v′/v + Σ cᵢ wᵢ` for elementary-constant `wᵢ`:

1. the coefficients `cᵢ` (`ldrData`): `h = f − Σ cᵢ wᵢ` is then its own rational part over `K̄`;
2. the first `m ≥ 1` for which `y′ = m h y` has a non-zero solution (`ldrTest`), found by
   `Nat.find`. Such an `m` exists (`ldrP_exists`): `D h = W′/W` over `K̄` (`ratRep_exists_exp`),
   and the constant coefficient of the minimal polynomial of `W` over `L` solves the equation for
   `m = deg · D` (`exp_descent`);
3. the answer `m f = y′/y + Σ (m cᵢ) wᵢ`.

`ldrCurve_spec`: the answer is a relation, and `none` means there is none.
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}

/-- The search predicate: no coefficients, or a solution for `m + 1`. -/
def ldrP (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (fc : GPoly (GFrac (NFK.NF f)))
    (ws : List (GPoly (GFrac (NFK.NF f)))) (m : ℕ) : Bool :=
  match ldrData hS habs fc ws with
  | none => true
  | some cs => (ldrTest hS habs (hCode C0 cs fc ws) (m + 1)).isSome

attribute [local instance] ψAlg

/-- **The search halts.** -/
theorem ldrP_exists (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (fc : GPoly (GFrac (NFK.NF f)))
    (ws : List (GPoly (GFrac (NFK.NF f)))) : ∃ m, ldrP hS habs fc ws m = true := by
  rcases hd : ldrData hS habs fc ws with _ | cs
  · exact ⟨0, by simp [ldrP, hd]⟩
  have : Fact (Irreducible (FX f C0)) := ⟨fx_irreducible hS habs⟩
  have : Fact (FX f C0).Monic := ⟨fx_monic hS⟩
  have : Fact (Irreducible (FbarX f C0)) := ⟨fbarX_irreducible hS habs⟩
  have : Fact (FbarX f C0).Monic := ⟨fbarX_monic hS⟩
  obtain ⟨-, e⟩ := ldrData_ratRep hS habs fc ws hd
  set hs := (ML f C0).sem (hCode C0 cs fc ws)
  obtain ⟨D, Wt, hD, hWt, hDW⟩ := ratRep_exists_exp e
  have hd' : Wt′ = algebraMap (LC f C0) (Ebar f C0) ((D : LC f C0) * hs) * Wt := by
    rw [map_mul, map_natCast, hDW, Differential.logDeriv, div_mul_cancel₀ _ hWt]
  obtain ⟨hdeg, hc0, hc0'⟩ := exp_descent (K := LC f C0) (E := Ebar f C0)
    (Algebra.IsAlgebraic.isAlgebraic Wt).isIntegral hWt _ hd'
  set d := (minpoly (LC f C0) Wt).natDegree
  have hpos : 1 ≤ d * D := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hdeg.ne' hD)
  refine ⟨d * D - 1, ?_⟩
  simp only [ldrP, hd, Nat.sub_add_cancel hpos]
  rcases ht : ldrTest hS habs (hCode C0 cs fc ws) (d * D) with _ | y
  · exact absurd (ldrTest_none hS habs _ _ ht _ (by rw [hc0']; push_cast; ring)) hc0
  · rfl

/-- **The log-derivative test on the curve.** -/
def ldrCurve (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (fc : GPoly (GFrac (NFK.NF f)))
    (ws : List (GPoly (GFrac (NFK.NF f)))) : Option (ℤ × List ℚ × GPoly (GFrac (NFK.NF f))) :=
  match ldrData hS habs fc ws with
  | none => none
  | some cs =>
    let m := Nat.find (ldrP_exists hS habs fc ws) + 1
    match ldrTest hS habs (hCode C0 cs fc ws) m with
    | some y => some ((m : ℤ), cs.map ((m : ℚ) * ·), y)
    | none => none

variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

/-- **The log-derivative test on the curve meets its specification** (for elementary-constant
`wᵢ`): a relation when it answers, and none exists when it answers `none`. -/
theorem ldrCurve_spec (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (fc : GPoly (GFrac (NFK.NF f)))
    (ws : List (GPoly (GFrac (NFK.NF f)))) (hW : ∀ w ∈ ws, IsEC (LC f C0) ((ML f C0).sem w)) :
    LogDerivRelSpec ((ML f C0).sem fc) (ws.map (ML f C0).sem)
      ((ldrCurve hS habs fc ws).map fun r ↦ (r.1, r.2.1, (ML f C0).sem r.2.2)) := by
  have : Fact (Irreducible (FbarX f C0)) := ⟨fbarX_irreducible hS habs⟩
  have : Fact (FbarX f C0).Monic := ⟨fbarX_monic hS⟩
  unfold ldrCurve
  rcases hd : ldrData hS habs fc ws with _ | cs
  · exact ldrData_complete hS habs fc ws hd hW
  simp only
  set m := Nat.find (ldrP_exists hS habs fc ws) + 1
  rcases ht : ldrTest hS habs (hCode C0 cs fc ws) m with _ | y
  · have h2 := Nat.find_spec (ldrP_exists hS habs fc ws)
    rw [ldrP, hd] at h2
    have h3 : (ldrTest hS habs (hCode C0 cs fc ws) m).isSome = true := h2
    rw [ht] at h3
    simp at h3
  obtain ⟨hy0, hy⟩ := ldrTest_some hS habs _ m ht
  obtain ⟨hl, -⟩ := ldrData_ratRep hS habs fc ws hd
  refine ⟨by simp only [m]; omega, by simp [hl], hy0, ?_⟩
  dsimp only
  rw [combo_ws, Differential.logDeriv, hy, mul_div_assoc, div_self hy0, mul_one,
    sem_hCode _ _ _ (by simp [hl])]
  have hg : ∀ i, ((cs.map ((m : ℚ) * ·)).getD i 0 : LC f C0) = (m : LC f C0) * (cs.getD i 0 : LC f C0) := by
    intro i
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases cs[i]? <;> simp
  simp only [hg, mul_sub, mul_assoc, ← Finset.mul_sum]
  push_cast
  ring

end CurveBar

end VerifiedRisch
