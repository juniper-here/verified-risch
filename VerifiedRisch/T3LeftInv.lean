import RischTragerBronstein.Torsion.AutoPrime
import RischTragerBronstein.Torsion.NullTest
import RischTragerBronstein.Algebraic.SupModRank
import RischTragerBronstein.Jacobian.PrincipalTest

/-!
# Left inverses by linear solving are found whenever one exists (milestone 2, T3a)

RTB's checks at a point and above infinity ask for a left inverse `Lm` of a matrix `M`
(`leftInvCheck`). RTB's `leftInvL` computes one, row by row, with the verified solver `linSolve`.

* `leftInvL_sound`: what `leftInvL` returns passes `leftInvCheck`;
* `leftInvL_complete`: if any left inverse passes, `leftInvL` returns one.

So the certificate's left inverses need no search.
-/

open Polynomial

namespace Curves

open CPoly Sup

lemma mapM_eq_some_getD {α β : Type*} (f : α → Option β) (d : β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys →
      ∀ i (hi : i < l.length), f l[i] = some (ys.getD i d)
  | [], _, _, i, hi => absurd hi (by simp)
  | a :: l, ys, h, i, hi => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    rcases i with _ | i
    · simpa using hb
    · simpa using mapM_eq_some_getD f d l bs hbs i (by simpa using hi)

lemma mapM_isSome_iff_all {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (l.mapM f).isSome ↔ ∀ a ∈ l, (f a).isSome
  | [] => by simp
  | a :: l => by
    rw [List.mapM_cons, List.forall_mem_cons, ← mapM_isSome_iff_all f l]
    cases f a <;> cases l.mapM f <;> simp

variable {F : Type*}

/-- The rows of the `R × n` matrix `M`, as RTB's `leftInvL` takes them. -/
def matRows (M : ℕ → ℕ → F) (R n : ℕ) : List (List F) :=
  (List.range R).map fun r ↦ (List.range n).map fun j ↦ M r j

lemma matRows_length (M : ℕ → ℕ → F) (R n : ℕ) : (matRows M R n).length = R := by
  simp [matRows]

variable [Field F]

lemma matRows_entry (M : ℕ → ℕ → F) {R n r j : ℕ} (hr : r < R) :
    ((matRows M R n).getD r []).getD j 0 = if j < n then M r j else 0 := by
  rw [List.getD_eq_getElem (matRows M R n) [] (by rw [matRows_length]; exact hr)]
  simp only [matRows, List.getElem_map, List.getElem_range]
  by_cases hj : j < n
  · simp only [hj, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
      List.getElem_range]
  · simp only [hj, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by simp; omega)]

variable [DecidableEq F]

/-- The `j`-th coefficient of `∑ᵣ cᵣ rowᵣ`. -/
lemma coeff_lcomb_matRows (M : ℕ → ℕ → F) (R n : ℕ) (cs : List F) (hcs : cs.length = R)
    (j : ℕ) : (lcomb cs (matRows M R n)).coeff j =
      ∑ r ∈ Finset.range R, cs.getD r 0 * (if j < n then M r j else 0) := by
  rw [← Jac.lcombS_id, Sup.coeff_lcombS_sum _ cs _ (by rw [hcs, matRows_length]),
    matRows_length]
  exact Finset.sum_congr rfl fun r hr ↦ by
    rw [matRows_entry M (Finset.mem_range.1 hr), RingHom.id_apply]

lemma coeff_toPoly_unitL (c j : ℕ) : (toPoly (unitL c : CPoly F)).coeff j =
    if j = c then 1 else 0 := by
  rw [toPoly_unitLF, coeff_X_pow]

/-- **What `leftInvL` returns is a left inverse.** -/
theorem leftInvL_sound (M : ℕ → ℕ → F) (R n : ℕ) {Lm : List (List F)}
    (h : leftInvL (matRows M R n) n = some Lm) : leftInvCheck Lm M R n = true := by
  have hrow := mapM_eq_some_getD _ [] _ _ h
  simp only [leftInvCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro i hi j hj
  have hs := hrow i (by simpa using hi)
  rw [List.getElem_range] at hs
  obtain ⟨hlen, hl⟩ := linSolve_sound _ _ _ hs
  rw [matRows_length] at hlen
  have := congrArg (fun p ↦ p.coeff j) hl
  simp only [coeff_lcomb_matRows M R n _ hlen, coeff_toPoly_unitL] at this
  calc ∑ r ∈ Finset.range R, (Lm.getD i []).getD r 0 * M r j
      = ∑ r ∈ Finset.range R, (Lm.getD i []).getD r 0 * (if j < n then M r j else 0) :=
        Finset.sum_congr rfl fun r _ ↦ by simp only [hj, ↓reduceIte]
    _ = if i = j then 1 else 0 := by
        rw [this]; exact if_congr ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩ rfl rfl

/-- **`leftInvL` finds a left inverse whenever one exists.** -/
theorem leftInvL_complete (M : ℕ → ℕ → F) (R n : ℕ) {Lm : List (List F)}
    (h : leftInvCheck Lm M R n = true) : (leftInvL (matRows M R n) n).isSome := by
  simp only [leftInvCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  rw [leftInvL, mapM_isSome_iff_all]
  intro c hc
  rw [List.mem_range] at hc
  rw [Option.isSome_iff_ne_none]
  refine linSolve_complete_map (RingHom.id F) _ _
    ((List.range R).map fun r ↦ (Lm.getD c []).getD r 0) (by simp [matRows_length]) ?_
  rw [Jac.lcombS_id, Polynomial.map_id]
  ext j
  rw [coeff_lcomb_matRows M R n _ (by simp), coeff_toPoly_unitL]
  split_ifs with hj hjc hjc
  · subst hjc
    have e := h j hc j hj
    simp only [↓reduceIte] at e
    refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans e
    rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map, List.getElem_range]
  · have e := h c hc j hj
    simp only [show c ≠ j from fun e ↦ hjc e.symm, ↓reduceIte] at e
    refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans e
    rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map, List.getElem_range]
  · exact absurd (hjc ▸ hc) hj
  · simp

end Curves
