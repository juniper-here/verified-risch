import VerifiedRisch.LdrPrePieces
import VerifiedRisch.LdrPreKrylov

/-!
# The pre-step: its pieces of evidence (DESIGN D7)

`PreHyp`: what the pre-step needs of its input (the combinations `B / R + c` of the basis, a
residue at each factor of `R` in the constants, and a complete root finder on the constants).
Under it, `ldrPre` answers (`ldrPre_some`), its vectors are combinations of the basis
(`ldrPre_out`), and the residue of a basis combination at a prime of a piece is the piece's
listed root (`pre_piece_res`).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {K : Type*} [Field K] [Differential K]

local notation "φ" => algebraMap K[X] (RatFunc K)

section Rows

variable {O : COps α} (M : CField α K O)

/-- **A row of `preRows`, applied**: `Σₗ Xₗ uₗ - X_{k+j}`. -/
lemma preRow_app [CharZero K] (pcs : List (GPoly α × List α)) (k j : ℕ)
    (hlen : (pcs.getD j ([], [])).2.length = k) (hj : j < pcs.length) (X : ℕ → ℚ) :
    ratApp (k + pcs.length) (((pcs.getD j ([], [])).2 ++ (List.range pcs.length).map
      fun i ↦ if i = j then O.neg O.one else O.zero).map M.sem) X =
      ∑ l ∈ Finset.range k, (X l : K) * M.sem ((pcs.getD j ([], [])).2.getD l O.zero) -
        (X (k + j) : K) := by
  unfold ratApp
  rw [Finset.sum_range_add, sub_eq_add_neg]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l hl ↦ ?_) ?_
  · rw [List.map_append, List.getD_append _ _ _ _ (by rw [List.length_map, hlen]; exact Finset.mem_range.mp hl),
      getD_map_sem M, mul_comm]
  · rw [Finset.sum_eq_single j]
    · rw [List.map_append, List.getD_append_right _ _ _ _ (by rw [List.length_map, hlen]; omega), List.length_map, hlen,
        Nat.add_sub_cancel_left, getD_map_sem M, List.getD_eq_getElem _ _ (by simpa using hj)]
      simp [M.sem_neg, M.sem_one]
    · intro i hi hij
      rw [List.map_append, List.getD_append_right _ _ _ _ (by rw [List.length_map, hlen]; omega), List.length_map, hlen,
        Nat.add_sub_cancel_left, getD_map_sem M,
        List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.mp hi)]
      simp [hij, M.sem_zero]
    · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'

lemma mem_preRows {pcs : List (GPoly α × List α)} {ρ : List K}
    (h : ρ ∈ (preRows O pcs).map (List.map M.sem)) :
    ∃ j < pcs.length, ρ = ((pcs.getD j ([], [])).2 ++ (List.range pcs.length).map
      fun i ↦ if i = j then O.neg O.one else O.zero).map M.sem := by
  simp only [preRows, List.map_map, List.mem_map, List.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨j, hj, rfl⟩

end Rows

lemma preOut_length (N : ℕ) (vs : List (List ℚ)) (ζ : List ℚ) : (preOut N vs ζ).length = N := by
  simp [preOut]

lemma preOut_getD (N : ℕ) (vs : List (List ℚ)) (ζ : List ℚ) {j : ℕ} (hj : j < N) :
    (preOut N vs ζ).getD j 0 =
      ∑ l ∈ Finset.range vs.length, ζ.getD l 0 * (vs.getD l []).getD j 0 := by
  rw [preOut, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

omit [Differential K] in
/-- A combination of combinations. -/
lemma sum_comb [CharZero K] (N k : ℕ) (ζ : ℕ → ℚ) (v : ℕ → ℕ → ℚ) (xx : ℕ → RatFunc K) :
    ∑ j ∈ Finset.range N, ((∑ l ∈ Finset.range k, ζ l * v l j : ℚ) : RatFunc K) * xx j =
      ∑ l ∈ Finset.range k, (ζ l : RatFunc K) *
        ∑ j ∈ Finset.range N, (v l j : RatFunc K) * xx j := by
  simp only [Finset.mul_sum, Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast; ring

variable [CharZero K] {P : RischOps α} (RF : RischField K P)

local notation "tp" => GPoly.toPoly RF.M

/-- **What the pre-step needs**: the basis combinations are `B / R + c` with `R` squarefree with
normal factors, every residue polynomial is constant modulo every factor of `R`, and the root
finder `cr` lists every constant root of a nonzero polynomial with constant coefficients. -/
structure PreHyp (cr : List α → List α) (w : GPoly α) (N : ℕ) (Bs : List (GPoly α))
    (Q R : GPoly α) (vs : List (List ℚ)) (xx : ℕ → RatFunc K) : Prop where
  hR0 : tp R ≠ 0
  hsq : Squarefree (tp R)
  hnorm : ∀ p : K[X], Irreducible p → p ∣ tp R → ¬p ∣ implicitDeriv (tp w) p
  hH : ∀ v ∈ vs, ∃ c : K, ∑ j ∈ Finset.range N, (v.getD j 0 : RatFunc K) * xx j =
    φ (tp (GPoly.divMod P.O (gcombo P.O (cutN N v) Bs) Q).1) / φ (tp R) + φ (C c)
  hcst : ∀ v ∈ vs, ∀ p : K[X], Irreducible p → p ∣ tp R →
    ∃ c : K, c′ = 0 ∧ p ∣ tp (preRes P w N Bs Q R v) - C c
  hcr : ∀ k : GPoly α, tp k ≠ 0 → (∀ a ∈ k, (RF.M.sem a)′ = 0) → ∀ c : K, c′ = 0 →
    (tp k).eval c = 0 → ∃ u ∈ cr k, RF.M.sem u = c

/-- **The pre-step answers.** -/
theorem ldrPre_some (cr : List α → List α) (w : GPoly α) (N : ℕ) (Bs : List (GPoly α))
    (Q R : GPoly α) (vs : List (List ℚ)) (hR0 : tp R ≠ 0)
    (hcst : ∀ v ∈ vs, ∀ p : K[X], Irreducible p → p ∣ tp R →
      ∃ c : K, c′ = 0 ∧ p ∣ tp (preRes P w N Bs Q R v) - C c) :
    ∃ vs', ldrPre P cr w N Bs Q R vs = some vs' := by
  obtain ⟨ks, hks⟩ := seqOpt_isSome
    (l := (vs.map (preRes P w N Bs Q R)).map fun r ↦ krylovPoly P.O r R) fun x hx ↦ by
      simp only [List.map_map, List.mem_map] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact krylovPoly_complete RF.M _ R hR0 (hcst v hv)
  unfold ldrPre
  dsimp only
  rw [hks]
  exact ⟨_, rfl⟩

/-- **The pre-step's vectors are combinations of the basis.** -/
theorem ldrPre_out (cr : List α → List α) (w : GPoly α) (N : ℕ) (Bs : List (GPoly α))
    (Q R : GPoly α) (vs vs' : List (List ℚ)) (e : ldrPre P cr w N Bs Q R vs = some vs') :
    ∀ v' ∈ vs', v'.length = N ∧ ∃ z : ℕ → ℚ, ∀ j < N,
      v'.getD j 0 = ∑ l ∈ Finset.range vs.length, z l * (vs.getD l []).getD j 0 := by
  unfold ldrPre at e
  dsimp only at e
  split at e
  · exact absurd e (by simp)
  · cases e
    intro v' hv'
    obtain ⟨ζ, -, rfl⟩ := List.mem_map.mp hv'
    exact ⟨preOut_length N vs ζ, fun l ↦ ζ.getD l 0, fun j hj ↦ preOut_getD N vs ζ hj⟩

/-- What an answer of the pre-step is made of. -/
theorem ldrPre_eq (cr : List α → List α) (w : GPoly α) (N : ℕ) (Bs : List (GPoly α))
    (Q R : GPoly α) (vs vs' : List (List ℚ)) (e : ldrPre P cr w N Bs Q R vs = some vs') :
    ∃ ks : List (GPoly α), ks.length = vs.length ∧
      (∀ l < vs.length, krylovPoly P.O (preRes P w N Bs Q R (vs.getD l [])) R =
        some (ks.getD l [])) ∧
      vs' = (P.ratNull (vs.length + (refineAll P.O R ((vs.map (preRes P w N Bs Q R)).zip
        (ks.map cr))).length) (preRows P.O (refineAll P.O R ((vs.map (preRes P w N Bs Q R)).zip
          (ks.map cr))))).map (preOut N vs) := by
  unfold ldrPre at e
  dsimp only at e
  split at e
  · exact absurd e (by simp)
  · rename_i ks hks
    cases e
    have h1 := seqOpt_eq_some hks
    have hlen : ks.length = vs.length := by
      simpa using (congrArg List.length h1).symm
    refine ⟨ks, hlen, fun l hl ↦ ?_, rfl⟩
    have h2 := congrArg (fun L ↦ L[l]?) h1
    simp only [List.map_map, List.getElem?_map] at h2
    rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem (hlen ▸ hl)] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ (hlen ▸ hl)]
    exact h2

end VerifiedRisch
