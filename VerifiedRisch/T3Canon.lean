import VerifiedRisch.T3IBCert

/-!
# Canonical coefficient lists (N7b, step 5)

RTB's integral-basis certificate (`ibCertOf`) is built from the canonical lists `ofB`/`dcOf` of
polynomials, while Round 2's codes give arbitrary (untrimmed) lists. `canonP`, `canonB` are
computable canonical forms with `canonP p = dcOf (toPoly p)` and `canonB l = ofB (toB l)`, so the
code-side certificate has exactly the lists of the semantic one.
-/

open Polynomial

namespace Curves

open CPoly Sup

section Canon

variable {F : Type*} [Field F] [DecidableEq F]

/-- The canonical list of a polynomial: trimmed, and `[0]` for zero. -/
def canonP (p : CPoly F) : CPoly F := if trim p = [] then [0] else trim p

lemma canonP_eq (p : CPoly F) : canonP p = CurveData.dcOf (toPoly p) := by
  by_cases h : trim p = []
  · have h0 : toPoly p = 0 := (trim_eq_nil_iff p).mp h
    simp [canonP, h, CurveData.dcOf, h0]
  · simp only [canonP, h, ↓reduceIte]
    apply List.ext_getElem
    · rw [length_trim h]; simp [CurveData.dcOf]
    · intro i h1 h2
      have e := congrArg (fun q ↦ q.coeff i) (toPoly_trim p)
      rw [coeff_toPoly] at e
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at e
      simp only [CurveData.dcOf, List.getElem_map, List.getElem_range]
      exact e

/-- The index of the last nonzero entry (`0` if none). -/
def topIdx (l : BPoly F) : ℕ :=
  ((Finset.range l.length).filter fun i ↦ trim (l.getD i []) ≠ []).sup id

/-- The canonical form of a bivariate list. -/
def canonB (l : BPoly F) : BPoly F :=
  (List.range (topIdx l + 1)).map fun i ↦ canonP (l.getD i [])

lemma natDegree_toB_eq (l : BPoly F) : (toB l).natDegree = topIdx l := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_toB]
    by_cases hl : i < l.length
    · have : trim (l.getD i []) = [] := by
        by_contra hne
        have : i ≤ topIdx l := Finset.le_sup (f := id)
          (Finset.mem_filter.2 ⟨Finset.mem_range.2 hl, hne⟩)
        omega
      exact (trim_eq_nil_iff _).1 this
    · rw [List.getD_eq_default _ _ (by omega)]; rfl
  · unfold topIdx
    refine Finset.sup_le fun i hi ↦ ?_
    obtain ⟨hl, hne⟩ := Finset.mem_filter.1 hi
    refine le_natDegree_of_ne_zero ?_
    rw [coeff_toB]
    exact fun h0 ↦ hne ((trim_eq_nil_iff _).2 h0)

/-- **The canonical form is `ofB ∘ toB`.** -/
lemma canonB_eq (l : BPoly F) : canonB l = ofB (toB l) := by
  rw [canonB, ofB, natDegree_toB_eq]
  refine List.map_congr_left fun i _ ↦ ?_
  rw [canonP_eq, coeff_toB]
  rfl

end Canon

end Curves
