import VerifiedRisch.R2CoverQuot
import VerifiedRisch.R2CoverDiv
import VerifiedRisch.R2OneW

/-!
# Elements of the integral closure from rows, and places from their ideals

`o` is a basis `w` of the integral closure `B` of `K[t]` in `L` (`hO`).

* `repr_elt`, `elt_unitRow'`: the coordinates of the element of a row, and the unit rows;
* `fracI_one_hnf`: the fractional ideal of `([1], hnf rows)` is the span of the elements of the rows;
* `hs_eq_of_lt_one`: two places with the same elements of valuation `< 1` in `B` are equal.
-/

open Polynomial IsDedekindDomain

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [Algebra K[X] L] [NoZeroSMulDivisors K[X] L] [FaithfulSMul K[X] L] {θ : L} {k : ℕ}
  {fs : Row α} (S : Setup M θ k fs) {o : Ord α} (G : Good M k o)
  (hO : ∀ x, x ∈ integralClosure K[X] L ↔ x ∈ ordOf M θ k o)

local notation "Bc" => integralClosure K[X] L
local notation "bw" => obasis S G (integralClosure K[X] L) hO

lemma getD_range_map {β : Type*} (f : ℕ → β) (d : β) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

lemma repr_elt (c : ℕ → K[X]) (i : Fin (k + 1)) : (bw).repr (elt S G Bc hO c) i = c i := by
  rw [elt, (bw).repr_sum_self]

lemma elt_unitRow' (i : Fin (k + 1)) : elt S G Bc hO (rsem M (unitRow (O := O) (k + 1) i)) = bw i :=
  Subtype.ext (by rw [elt_unitRow S G Bc hO i i.2, obasis_apply])

/-- The fractional ideal of `([1], hnf rows)` is the span of the elements of the rows. -/
lemma fracI_one_hnf (rows : List (Row α)) (h : ∀ r ∈ rows, rsem M r ∈ supp (k + 1)) :
    fracI M S G Bc hO ([O.one], hnf O (k + 1) rows) =
      Submodule.span K[X] ((fun r ↦ (elt S G Bc hO (rsem M r) : L)) '' {r | r ∈ rows}) := by
  rw [fracI, spanR_hnf M _ _ h, spanR_eq_span, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, by rw [fsem_apply, toPoly_one (M := M), map_one, inv_one, one_mul]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, ⟨r, hr, rfl⟩, by rw [fsem_apply, toPoly_one (M := M), map_one, inv_one, one_mul]⟩

variable [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L]

omit [IsDedekindDomain (integralClosure K[X] L)] [IsFractionRing (integralClosure K[X] L) L] in
lemma algebraMap_Bc_injective : Function.Injective (algebraMap K[X] Bc) := fun p q h ↦
  FaithfulSMul.algebraMap_injective K[X] L (by
    rw [IsScalarTower.algebraMap_apply K[X] Bc L, h, ← IsScalarTower.algebraMap_apply])

/-- Two places with the same elements of valuation `< 1` in `B` are equal. -/
lemma hs_eq_of_lt_one {v v' : HeightOneSpectrum Bc}
    (h : ∀ x : L, x ∈ Bc ∧ v.valuation L x < 1 ↔ x ∈ Bc ∧ v'.valuation L x < 1) : v = v' := by
  refine HeightOneSpectrum.ext (Ideal.ext fun b ↦ ?_)
  rw [← v.valuation_lt_one_iff_mem (K := L), ← v'.valuation_lt_one_iff_mem (K := L)]
  have := h (algebraMap Bc L b)
  simp only [show algebraMap Bc L b ∈ Bc from b.2, true_and] at this
  exact this

variable {fac : GPoly α → List (GPoly α)}

end VerifiedRisch.R2
