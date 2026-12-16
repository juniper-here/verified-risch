import VerifiedRisch.R2HnfTri
import VerifiedRisch.R2ResIdealSpec

/-!
# The residue ideal's code is well formed (milestone 2, step 6e, bridge T2g, part 1)

`resIdeal_ok`: for `D ≠ 0` the code `resIdeal` has rows in the first `k + 1` columns, exactly
`k + 1` rows, a nonzero denominator and a nonzero determinant. These are the code-level
hypotheses of `mem_idInv_iff`. The rank comes from the rows `D eᵢ` of the summand `D Ō`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) {k : ℕ}

/-- The rows of `resIdeal` before `hnf`. -/
lemma resIdeal_rows_supp (T : List (List (Row α))) (D : GPoly α) (Gr : Row α) (r : α)
    (j : ℕ) (one : Row α) :
    let I := idGen O (k + 1) T [O.one]
      [powMod O (k + 1) T D (mkRow (k + 1) fun i ↦ GPoly.add O (ent i Gr)
        (GPoly.mul O (GPoly.smul O (O.neg r) (GPoly.derivX O D)) (ent i one))) j]
    let J : Idl α := ([O.one], (idOne O (k + 1)).2.map (rSmul O D))
    RowsOK M (k + 1) I ∧ RowsOK M (k + 1) J := by
  intro I J
  refine ⟨hnf_supp M _ _ fun r hr ↦ ?_, rowsOK_rSmul M (fun r hr ↦ ?_) D⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map,
      List.mem_range] at hr
    obtain ⟨i, -, rfl⟩ := hr
    exact rsem_mkRow_supp _
  · simp only [idOne, List.mem_map, List.mem_range] at hr
    obtain ⟨i, -, rfl⟩ := hr
    exact unitRow_supp i

/-- **The code of `resIdeal` is well formed** (for `D ≠ 0`). -/
theorem resIdeal_ok (T : List (List (Row α))) {D : GPoly α} (hD : toPoly M D ≠ 0) (Gr : Row α)
    (r : α) (j : ℕ) (one : Row α) :
    RowsOK M (k + 1) (resIdeal O (k + 1) T D Gr r j one) ∧
      (resIdeal O (k + 1) T D Gr r j one).2.length = k + 1 ∧
      toPoly M (resIdeal O (k + 1) T D Gr r j one).1 ≠ 0 ∧
      toPoly M (detL O (k + 1) (resIdeal O (k + 1) T D Gr r j one).2) ≠ 0 := by
  obtain ⟨hI, hJ⟩ := resIdeal_rows_supp M (k := k) T D Gr r j one
  set I := idGen O (k + 1) T [O.one]
      [powMod O (k + 1) T D (mkRow (k + 1) fun i ↦ GPoly.add O (ent i Gr)
        (GPoly.mul O (GPoly.smul O (O.neg r) (GPoly.derivX O D)) (ent i one))) j]
  set J : Idl α := ([O.one], (idOne O (k + 1)).2.map (rSmul O D))
  have hrows : ∀ r ∈ I.2.map (rSmul O J.1) ++ J.2.map (rSmul O I.1),
      rsem M r ∈ supp (k + 1) := by
    intro r hr
    rcases List.mem_append.1 hr with h | h
    · exact rowsOK_rSmul M hI _ r h
    · exact rowsOK_rSmul M hJ _ r h
  have hR : ∀ i < k + 1, ∃ v ∈ spanR M (I.2.map (rSmul O J.1) ++ J.2.map (rSmul O I.1)),
      v ∈ lowZero i ∧ v i ≠ 0 := by
    intro i hi
    refine ⟨rsem M (rSmul O I.1 (rSmul O D (unitRow (O := O) (k + 1) i))),
      mem_spanR M _ (List.mem_append_right _ ?_), fun l hl ↦ ?_, ?_⟩
    · simp only [J, idOne, List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
      exact ⟨i, hi, rfl⟩
    · rw [rsem_rSmul, rsem_rSmul, Pi.smul_apply, Pi.smul_apply,
        rsem_unitRow (M := M) i l hi]
      simp [show l ≠ i by omega]
    · rw [rsem_rSmul, rsem_rSmul, Pi.smul_apply, Pi.smul_apply,
        rsem_unitRow (M := M) i i hi]
      have h1 : toPoly M I.1 = 1 := toPoly_one (M := M)
      simpa [h1] using hD
  refine ⟨hnf_supp M _ _ hrows, hnf_length M _ _ hrows hR, ?_, detL_hnf_ne_zero M _ _ hrows hR⟩
  change toPoly M (GPoly.mul O I.1 J.1) ≠ 0
  rw [GPoly.toPoly_mul, show I.1 = [O.one] from rfl, show J.1 = [O.one] from rfl,
    toPoly_one (M := M)]
  rw [mul_one]; exact one_ne_zero

end VerifiedRisch.R2
