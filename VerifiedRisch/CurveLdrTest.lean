import VerifiedRisch.RdeSpec
import VerifiedRisch.ConstNull

/-!
# Solutions of `y′ = m h y` on the curve

`ldrTest h m` solves `y′ − m h y = 0` with the Risch equation on the curve (`prdeCurve` with no
right side), finds a basis of the constant solutions of its rows (`constNull`), and returns a
non-zero solution if one of the basis solutions is not zero. `ldrTest_some`: what it returns is a
non-zero solution; `ldrTest_none`: if it returns nothing, `0` is the only solution.
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}

/-- The coefficient `−m h` of the equation `y′ − m h y = 0`. -/
def ldrCoef (C0 : Curves.CurveProb (NFC.NF f)) (h : GPoly (GFrac (NFK.NF f))) (m : ℕ) : GPoly (GFrac (NFK.NF f)) :=
  (OL f C0).neg ((OL f C0).mul ((OL f C0).natCast m) h)

/-- **A non-zero solution of `y′ = m h y`**, if there is one. -/
def ldrTest (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (h : GPoly (GFrac (NFK.NF f)))
    (m : ℕ) : Option (GPoly (GFrac (NFK.NF f))) :=
  haveI : Fact (Irreducible (FX f C0)) := ⟨fx_irreducible hS habs⟩
  haveI : Fact (FX f C0).Monic := ⟨fx_monic hS⟩
  let pr := prdeCurve f C0 hS (ldrCoef C0 h m) []
  ((constNull (OL f C0) pr.1.length pr.2).map fun v ↦
    dotC (OL f C0) pr.1.length v pr.1).find? fun y ↦ !(OL f C0).isZero y

variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

lemma sem_ldrCoef (h : GPoly (GFrac (NFK.NF f))) (m : ℕ) :
    (ML f C0).sem (ldrCoef C0 h m) = -((m : LC f C0) * (ML f C0).sem h) := by
  rw [ldrCoef, (ML f C0).sem_neg, (ML f C0).sem_mul, (ML f C0).sem_natCast]

/-- The equation's specification, with no right side. -/
lemma ldr_prde (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (h : GPoly (GFrac (NFK.NF f)))
    (m : ℕ) (Y : LC f C0) :
    Y′ = (m : LC f C0) * (ML f C0).sem h * Y ↔
      ∃ ds : List (LC f C0), ds.length = (prdeCurve f C0 hS (ldrCoef C0 h m) []).1.length ∧
        (∀ d ∈ ds, d′ = 0) ∧
        Y = combo ds ((prdeCurve f C0 hS (ldrCoef C0 h m) []).1.map (ML f C0).sem) ∧
        ∀ ρ ∈ (prdeCurve f C0 hS (ldrCoef C0 h m) []).2, combo (ρ.map (ML f C0).sem) ds = 0 := by
  have : Fact (FbarX f C0).Monic := ⟨fbarX_monic hS⟩
  have : Fact (Irreducible (FbarX f C0)) := ⟨fbarX_irreducible hS habs⟩
  have := prdeCurve_spec hS habs (ldrCoef C0 h m) [] Y [] rfl (by simp)
  simp only [List.map_nil, combo_nil_left, sem_ldrCoef, List.nil_append, List.forall_mem_map,
    List.length_map] at this
  rw [← this]
  constructor <;> intro e <;> linear_combination e

lemma getD_range_map {K : Type*} [Zero K] (N : ℕ) (g : ℕ → K) {k : ℕ} (hk : k < N) :
    ((List.range N).map g).getD k 0 = g k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]; simp

/-- The value of a basis solution: `Σₖ vₖ hₖ`. -/
lemma sem_dotC_vec (N : ℕ) (v hs : List (GPoly (GFrac (NFK.NF f)))) :
    (ML f C0).sem (dotC (OL f C0) N v hs) =
      ∑ k ∈ Finset.range N, vec (ML f C0) v k * (hs.map (ML f C0).sem).getD k 0 := by
  rw [sem_dotC (ML f C0), dotN]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [getD_map_sem (ML f C0), vec]

/-- A row applied to the constants `ds`. -/
lemma combo_row (N : ℕ) (ρ : List (GPoly (GFrac (NFK.NF f)))) (ds : List (LC f C0))
    (hds : ds.length ≤ N) :
    combo (ρ.map (ML f C0).sem) ds = rapp (ML f C0) N ρ (fun j ↦ ds.getD j 0) := by
  rw [combo_eq_dotN _ _ N hds, dotN, rapp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [getD_map_sem (ML f C0)]

/-- **`ldrTest` returns a non-zero solution.** -/
theorem ldrTest_some (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (h : GPoly (GFrac (NFK.NF f)))
    (m : ℕ) {y : GPoly (GFrac (NFK.NF f))} (hy : ldrTest hS habs h m = some y) :
    (ML f C0).sem y ≠ 0 ∧ ((ML f C0).sem y)′ = (m : LC f C0) * (ML f C0).sem h * (ML f C0).sem y := by
  set pr := prdeCurve f C0 hS (ldrCoef C0 h m) []
  set N := pr.1.length
  have hp := List.find?_some hy
  have hmem := List.mem_of_find?_eq_some hy
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨hconst, hsol, -⟩ := constNull_spec (ML f C0) N pr.2
  refine ⟨fun h0 ↦ ?_, (ldr_prde hS habs h m _).2 ⟨(List.range N).map (vec (ML f C0) v),
    by simp; rfl, ?_, ?_, ?_⟩⟩
  · have h1 := ((ML f C0).isZero_iff _).2 h0
    rw [h1] at hp
    simp at hp
  · intro d hd
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
    exact hconst v hv j
  · rw [sem_dotC_vec, combo_eq_dotN _ _ N (by simp; exact le_of_eq rfl), dotN]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [getD_range_map N _ (Finset.mem_range.1 hk)]
  · intro ρ hρ
    rw [combo_row N ρ _ (by simp),
      rapp_congr (ML f C0) N ρ _ (vec (ML f C0) v) (fun j hj ↦ getD_range_map N _ hj)]
    exact hsol v hv ρ hρ

/-- **If `ldrTest` returns nothing, `y′ = m h y` has only the solution `0`.** -/
theorem ldrTest_none (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (h : GPoly (GFrac (NFK.NF f)))
    (m : ℕ) (hn : ldrTest hS habs h m = none) (Y : LC f C0)
    (hY : Y′ = (m : LC f C0) * (ML f C0).sem h * Y) : Y = 0 := by
  set pr := prdeCurve f C0 hS (ldrCoef C0 h m) []
  set N := pr.1.length
  obtain ⟨ds, hlen, hc, rfl, hrows⟩ := (ldr_prde hS habs h m Y).1 hY
  obtain ⟨-, -, hspan⟩ := constNull_spec (ML f C0) N pr.2
  set vs := constNull (OL f C0) N pr.2
  obtain ⟨z, -, hz⟩ := hspan (fun j ↦ ds.getD j 0) (fun j _ ↦ by
      rw [List.getD_eq_getElem?_getD]
      cases hj : ds[j]? with
      | none => simp
      | some d => exact hc d (List.mem_of_getElem? hj))
    (fun ρ hρ ↦ by rw [← combo_row N ρ ds (le_of_eq hlen)]; exact hrows ρ hρ)
  have h0 : ∀ l < vs.length,
      (ML f C0).sem (dotC (OL f C0) N (vs.getD l []) pr.1) = 0 := fun l hl ↦ by
    have hm : vs.getD l [] ∈ vs := by rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl
    simp only [ldrTest] at hn
    have := List.find?_eq_none.1 hn _ (List.mem_map.2 ⟨_, hm, rfl⟩)
    simp only [Bool.not_eq_true'] at this
    exact ((ML f C0).isZero_iff _).1 (by simpa using this)
  rw [combo_eq_dotN _ _ N (by simp; exact le_of_eq rfl), dotN]
  calc ∑ k ∈ Finset.range N, ds.getD k 0 * (pr.1.map (ML f C0).sem).getD k 0
      = ∑ k ∈ Finset.range N, bval (ML f C0) vs z k * (pr.1.map (ML f C0).sem).getD k 0 :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hz k (Finset.mem_range.1 hk)]
    _ = ∑ l ∈ Finset.range vs.length, z l *
          (ML f C0).sem (dotC (OL f C0) N (vs.getD l []) pr.1) := by
        simp only [bval, Finset.sum_mul, sem_dotC_vec, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 0 := Finset.sum_eq_zero fun l hl ↦ by rw [h0 l (Finset.mem_range.1 hl), mul_zero]

end CurveBar

end VerifiedRisch
