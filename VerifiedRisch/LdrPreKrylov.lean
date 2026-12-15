import VerifiedRisch.LdrPreCode
import VerifiedRisch.LdrResComplete

/-!
# The Krylov polynomial of the pre-step (DESIGN D7)

`krylovPoly_sound`: an answer is a nonzero polynomial with constant coefficients and `R ∣ P(r)`.
`krylovPoly_complete`: there is an answer when every factor of `R` divides `r - c` for a constant
`c` (a constant annihilator exists, `exists_constAnnihilator`, and `constNull` is exact).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M

lemma natDegree_take_lt (R v : GPoly α) (hR0 : tp R ≠ 0) :
    (tp (v.take R.length)).natDegree < R.length := by
  have hRN : (tp R).natDegree < R.length :=
    (natDegree_lt_iff_degree_lt hR0).mpr (GPoly.degree_toPoly_lt M R)
  by_cases h0 : tp (v.take R.length) = 0
  · rw [h0, natDegree_zero]; exact lt_of_le_of_lt (Nat.zero_le _) hRN
  · exact lt_of_lt_of_le ((natDegree_lt_iff_degree_lt h0).mpr
      (GPoly.degree_toPoly_lt M _)) (List.length_take_le _ _)

/-- **An answer of `krylovPoly` annihilates `r` modulo `R`.** -/
theorem krylovPoly_sound (r R k : GPoly α) (hR0 : tp R ≠ 0) (h : krylovPoly O r R = some k) :
    tp k ≠ 0 ∧ (∀ a ∈ k, (M.sem a)′ = 0) ∧ tp R ∣ (tp k).comp (tp r) := by
  unfold krylovPoly at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  set N := R.length with hNdef
  obtain ⟨hvc, hvsol, -⟩ := constNull_spec M N (krylovRows O r R N)
  have hvmem := List.mem_of_find?_eq_some hv
  refine ⟨fun h0 ↦ ?_, fun a ha ↦ ?_, ?_⟩
  · have h1 := List.find?_some hv
    rw [(GPoly.isZero_iff M _).mpr h0] at h1
    exact Bool.noConfusion h1
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    have := hvc v hvmem j
    rw [vec, List.getD_eq_getElem _ _ (lt_of_lt_of_le hj (List.length_take_le' _ _))] at this
    rwa [List.getElem_take]
  · have h := (krylov_iff M r R hR0 N (vec M v)).mp (hvsol v hvmem)
    rw [comp_eq_sum _ _ (natDegree_take_lt M R v hR0)]
    convert h using 2 with j hj
    rw [coeff_toPoly_take M v N j (Finset.mem_range.mp hj), vec]

/-- **`krylovPoly` answers** when every factor of `R` divides `r - c` for a constant `c`. -/
theorem krylovPoly_complete (r R : GPoly α) (hR0 : tp R ≠ 0)
    (h : ∀ p : K[X], Irreducible p → p ∣ tp R → ∃ c : K, c′ = 0 ∧ p ∣ tp r - C c) :
    ∃ k, krylovPoly O r R = some k := by
  obtain ⟨F, hFm, hFd, hFc, hFdvd⟩ := exists_constAnnihilator hR0 h
  set N := R.length with hNdef
  have hRN : (tp R).natDegree < N :=
    (natDegree_lt_iff_degree_lt hR0).mpr (GPoly.degree_toPoly_lt M R)
  have hFN : F.natDegree < N := lt_of_le_of_lt hFd hRN
  set vs := constNull O N (krylovRows O r R N) with hvsdef
  obtain ⟨-, -, hvall⟩ := constNull_spec M N (krylovRows O r R N)
  have hxF : ∀ ρ ∈ krylovRows O r R N, rapp M N ρ F.coeff = 0 := by
    rw [krylov_iff M r R hR0 N F.coeff]
    rwa [comp_eq_sum _ _ hFN] at hFdvd
  obtain ⟨z, -, hz⟩ := hvall F.coeff (fun j _ ↦ hFc j) hxF
  obtain ⟨v, hv⟩ : ∃ v, vs.find? (fun v ↦ !GPoly.isZero O (v.take N)) = some v := by
    by_contra hnone
    push Not at hnone
    have hfind := List.find?_eq_none.mp (Option.eq_none_iff_forall_ne_some.mpr hnone)
    have hzero : ∀ v ∈ vs, ∀ j < N, M.sem (v.getD j O.zero) = 0 := fun v hv j hj ↦ by
      have h1 := hfind v hv
      simp only [Bool.not_eq_true', Bool.not_eq_false] at h1
      rw [← coeff_toPoly_take M v N j hj, (GPoly.isZero_iff M _).mp h1, coeff_zero]
    have h1 := hz F.natDegree hFN
    simp only [hFm.coeff_natDegree, bval] at h1
    rw [Finset.sum_eq_zero fun l hl ↦ by
      rw [vec, hzero _ (getD_mem_of_lt _ _ (Finset.mem_range.mp hl)) _ hFN, mul_zero]] at h1
    exact one_ne_zero h1
  exact ⟨_, by unfold krylovPoly; rw [← hNdef, ← hvsdef, hv]; rfl⟩

end VerifiedRisch
