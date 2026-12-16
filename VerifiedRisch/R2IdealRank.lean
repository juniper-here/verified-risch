import VerifiedRisch.R2HnfTri
import VerifiedRisch.R2ResIdealSpec

/-!
# Codes of nonzero ideals have full rank (milestone 2, step 6e, bridge T2g, part 3)

`rank_of_mulOb_le`: if the ideal coded by `I` contains `d Ō` for a polynomial `d ≠ 0`, then the
span of its rows holds, for each column `i`, a vector vanishing before `i` and not at `i` (namely
the coordinates of `h d wᵢ`). For a code whose rows are an `hnf` this gives exactly `k + 1` rows
and a nonzero determinant (`codeOK_of_mulOb_le`): the code-level hypotheses of `mem_idInv_iff`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] {θ : L} {k : ℕ}
variable {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k o)

/-- **Full rank from a nonzero multiple of `Ō`.** -/
theorem rank_of_mulOb_le {I : Idl α} (hI : RowsOK M (k + 1) I) (hh : toPoly M I.1 ≠ 0)
    {d : K[X]} (hd : d ≠ 0) (hle : mulOb Ob (algebraMap K[X] L d) ≤ fracI M S G Ob hO I) :
    ∀ i < k + 1, ∃ v ∈ spanR M I.2, v ∈ lowZero i ∧ v i ≠ 0 := by
  intro i hi
  have hw : algebraMap K[X] L d * wv M θ k o i ∈ fracI M S G Ob hO I :=
    hle ((mem_mulOb Ob).2 ⟨_, wv_mem Ob hO hi, rfl⟩)
  obtain ⟨v, hv, hfv⟩ := Submodule.mem_map.1 hw
  set c : ℕ → K[X] := (toPoly M I.1 * d) • rsem M (unitRow (O := O) (k + 1) i)
  have hvs : v ∈ supp (k + 1) := (spanR_le_iff M _ _).2 hI hv
  have hcs : c ∈ supp (k + 1) := Submodule.smul_mem _ _ (unitRow_supp i)
  have he : elt S G Ob hO v = elt S G Ob hO c := by
    apply Subtype.ext
    rw [fsem_apply] at hfv
    have hh' : algebraMap K[X] L (toPoly M I.1) ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] L)).2 hh
    rw [elt_smul, Subalgebra.coe_smul, elt_unitRow S G Ob hO i hi, Algebra.smul_def, map_mul]
    rw [inv_mul_eq_iff_eq_mul₀ hh'] at hfv
    rw [hfv]; ring
  have hvc : v = c := by
    rw [← crd_elt S G Ob hO hvs, he, crd_elt S G Ob hO hcs]
  refine ⟨v, hv, fun l hl ↦ ?_, ?_⟩
  · rw [hvc]
    simp [c, rsem_unitRow (M := M) i l hi, show l ≠ i by omega]
  · rw [hvc]
    simp [c, rsem_unitRow (M := M) i i hi, hh, hd]

/-- **The code-level hypotheses of `mem_idInv_iff`** for a code `(h, hnf rows)` of an ideal
containing `d Ō`, `d ≠ 0`. -/
theorem codeOK_of_mulOb_le (h : GPoly α) (rows : List (Row α))
    (hS : ∀ r ∈ rows, rsem M r ∈ supp (k + 1)) (hh : toPoly M h ≠ 0) {d : K[X]} (hd : d ≠ 0)
    (hle : mulOb Ob (algebraMap K[X] L d) ≤ fracI M S G Ob hO (h, hnf O (k + 1) rows)) :
    RowsOK M (k + 1) (h, hnf O (k + 1) rows) ∧ (hnf O (k + 1) rows).length = k + 1 ∧
      toPoly M (detL O (k + 1) (hnf O (k + 1) rows)) ≠ 0 := by
  have hI : RowsOK M (k + 1) (h, hnf O (k + 1) rows) := hnf_supp M _ _ hS
  have hR := rank_of_mulOb_le S G Ob hO hI hh hd hle
  have hR' : ∀ i < k + 1, ∃ v ∈ spanR M rows, v ∈ lowZero i ∧ v i ≠ 0 := by
    simpa only [spanR_hnf M _ _ hS] using hR
  exact ⟨hI, hnf_length M _ _ hS hR', detL_hnf_ne_zero M _ _ hS hR'⟩

end VerifiedRisch.R2
