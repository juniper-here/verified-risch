import VerifiedRisch.R2LogPartT
import VerifiedRisch.T3NormDet
import VerifiedRisch.R2LogHaltMap

/-!
# The code rows read in the constants (N7b, step 5)

For `ψ : F' → K` with `ψ ∘ emb = M.sem`, the code-level data of `globalOfR2` is Round 2's basis
read through `ψ`:

* `toB_cvB_psi`: `(toB (cvB emb r)).map ψ = rowB M k r` for a row supported below `k + 1`;
* `redD_mul`, `redBs_mul`: after dividing by `g = redG` the data multiplies back to the original,
  (on the rows other than the constant one), so the reduced fraction is the same function.
-/

open Polynomial Curves

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech CPoly Sup

section Rows

variable {α K : Type*} [Field K] [Differential K] {O : COps α} {M : CField α K O}
variable {F' : Type*} [Field F'] [DecidableEq F'] (ψ : F' →+* K) (emb : α → F')
  (hemb : ∀ a, ψ (emb a) = M.sem a)

include hemb in
lemma toPoly_cvP_psi (p : GPoly α) :
    (CPoly.toPoly (cvP emb p)).map ψ = GPoly.toPoly M p := by
  have := toPoly_cvP_map M emb ψ (RingHom.id K) (fun a ↦ by simpa using hemb a) p
  simpa using this

include hemb in
lemma toB_cvB_psi (k : ℕ) {r : Row α} (hr : rsem M r ∈ supp (k + 1)) :
    (toB (cvB emb r)).map (mapRingHom ψ) = rowB M k r := by
  ext i : 1
  rw [Polynomial.coeff_map, coeff_toB, coe_mapRingHom, rowB, Polynomial.finsetSum_coeff]
  have hrow : (cvB emb r).getD i [] = cvP emb (ent i r) := by
    unfold cvB ent
    by_cases hi : i < r.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
        List.getElem_map]
    · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by omega)]
      simp [cvP]
  rw [hrow, toPoly_cvP_psi ψ emb hemb]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hik : i < k + 1
  · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_range.2 hik) h)]
    simp [rsem]
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.1 hj
      simp [show i ≠ j by omega]]
    exact hr i (by omega)

end Rows

section Red

variable {α : Type*} {F : Type*} [Field F] [DecidableEq F] (emb : α → F) (o : Ord α)
  (es : List ℤ) (n : ℕ)

lemma getD_map_nil_hl {β γ : Type*} {f : List β → List γ} (hf : f [] = []) (L : List (List β))
    (j : ℕ) : (L.map f).getD j [] = f (L.getD j []) := by
  by_cases hj : j < L.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega), hf]

lemma cvB_nil : cvB emb ([] : Row α) = [] := rfl

lemma getD_rowsC (l : ℕ) : ((o.2.map (cvB emb)).getD l [] : BPoly F) = cvB emb (o.2.getD l []) :=
  getD_map_nil_hl rfl _ _

/-- `g` divides the denominator. -/
lemma redG_dvd_D : toPoly (redG emb o es n) ∣ toPoly (cvP emb o.1) :=
  (gcdAllC_inv _ _).1

/-- `g` divides the entries of the non-constant rows. -/
lemma redG_dvd_row {l : ℕ} (hl : l < n) (hl0 : l ≠ idx0Of es) (i : ℕ) :
    toPoly (redG emb o es n) ∣ toPoly (((cvB emb (o.2.getD l [])).getD i []) : CPoly F) := by
  by_cases hi : i < (cvB emb (o.2.getD l [])).length
  · refine (gcdAllC_inv _ _).2.1 _ ?_
    simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨l, ⟨hl, hl0⟩, by rw [getD_rowsC, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi⟩
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

end Red

end VerifiedRisch.R2
