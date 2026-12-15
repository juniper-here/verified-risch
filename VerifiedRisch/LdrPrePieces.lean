import VerifiedRisch.LdrPreCode

/-!
# The pieces of the pre-step (DESIGN D7)

`refineAll R [(r₁, us₁), …, (r_k, us_k)]` splits `R` by successive gcds. Every piece `(g, u)`
divides `R` and every `rₗ - uₗ`, and has positive degree once one split was made
(`refineAll_inv`). Every irreducible `p ∣ R` that divides some `rₗ - u` with `u ∈ usₗ`, for every
`l`, divides some piece (`refineAll_cover`).
-/

open Polynomial

namespace VerifiedRisch

variable {α : Type*} {O : COps α} {K : Type*} [Field K] [Differential K] (M : CField α K O)

local notation "tp" => GPoly.toPoly M

/-- What every piece satisfies after the splits `done`. -/
def PiecesInv (R : GPoly α) (done pcs : List (GPoly α × List α)) : Prop :=
  ∀ x ∈ pcs, tp x.1 ∣ tp R ∧ x.2.length = done.length ∧
    (∀ l < done.length, tp x.1 ∣ tp (done.getD l ([], [])).1 - C (M.sem (x.2.getD l O.zero))) ∧
    (done ≠ [] → 0 < (tp x.1).natDegree)

/-- Every factor of `R` with a listed root of every split divides a piece. -/
def PiecesCover (R : GPoly α) (done pcs : List (GPoly α × List α)) : Prop :=
  ∀ p : K[X], Irreducible p → p ∣ tp R →
    (∀ l < done.length, ∃ u ∈ (done.getD l ([], [])).2,
      p ∣ tp (done.getD l ([], [])).1 - C (M.sem u)) →
    ∃ x ∈ pcs, p ∣ tp x.1

lemma toPoly_sub_const (r : GPoly α) (u : α) : tp (GPoly.sub O r [u]) = tp r - C (M.sem u) := by
  simp [GPoly.toPoly_sub]

lemma gcd_dvd_both (p q : GPoly α) : tp (GPoly.gcd O p q) ∣ tp p ∧ tp (GPoly.gcd O p q) ∣ tp q := by
  rw [GPoly.toPoly_gcd]; exact GPoly.egcd_dvd M p q

lemma two_le_length_trim (g : GPoly α) (h0 : tp g ≠ 0) (hd : 0 < (tp g).natDegree) :
    2 ≤ (GPoly.trim O g).length := by
  have hne : GPoly.trim O g ≠ [] := fun h ↦ h0 ((GPoly.trim_eq_nil_iff M g).mp h)
  rw [GPoly.length_trim M hne]; omega

lemma piecesInv_step (R : GPoly α) (done pcs : List (GPoly α × List α)) (r : GPoly α)
    (us : List α) (h : PiecesInv M R done pcs) :
    PiecesInv M R (done ++ [(r, us)]) (refineStep O r us pcs) := by
  intro y hy
  simp only [refineStep, List.mem_flatMap, List.mem_filterMap] at hy
  obtain ⟨x, hx, u, -, hu⟩ := hy
  split_ifs at hu with hlen
  cases hu
  obtain ⟨hR, hl, hd, -⟩ := h x hx
  have hg := gcd_dvd_both M x.1 (GPoly.sub O r [u])
  rw [toPoly_sub_const] at hg
  refine ⟨hg.1.trans hR, by simp [hl], fun l hl' ↦ ?_, fun _ ↦ ?_⟩
  · simp only [List.length_append, List.length_singleton] at hl'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl' with hlt | rfl
    · rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ (hl ▸ hlt)]
      exact hg.1.trans (hd l hlt)
    · have e : (x.2 ++ [u]).getD done.length O.zero = u := by rw [← hl]; simp
      simp only [e, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
      exact hg.2
  · have hne : GPoly.trim O (GPoly.gcd O x.1 (GPoly.sub O r [u])) ≠ [] := by
      intro h0; rw [h0] at hlen; simp at hlen
    have := GPoly.length_trim M hne
    dsimp only
    omega

lemma piecesCover_step (R : GPoly α) (hR0 : tp R ≠ 0) (done pcs : List (GPoly α × List α))
    (r : GPoly α) (us : List α) (hi : PiecesInv M R done pcs) (h : PiecesCover M R done pcs) :
    PiecesCover M R (done ++ [(r, us)]) (refineStep O r us pcs) := by
  intro p hp hpR hl
  obtain ⟨x, hx, hpx⟩ := h p hp hpR fun l hlt ↦ by
    have := hl l (by simp; omega)
    rwa [List.getD_append _ _ _ _ hlt] at this
  obtain ⟨u, hu, hpu⟩ := hl done.length (by simp)
  rw [List.getD_append_right _ _ _ _ le_rfl] at hu hpu
  simp only [Nat.sub_self, List.getD_cons_zero] at hu hpu
  have hg := gcd_dvd_both M x.1 (GPoly.sub O r [u])
  rw [toPoly_sub_const] at hg
  have hpg : p ∣ tp (GPoly.gcd O x.1 (GPoly.sub O r [u])) := by
    rw [GPoly.toPoly_gcd]
    exact GPoly.dvd_egcd M _ _ hpx (by rwa [toPoly_sub_const])
  have hg0 : tp (GPoly.gcd O x.1 (GPoly.sub O r [u])) ≠ 0 := fun h0 ↦
    hR0 (zero_dvd_iff.mp (h0 ▸ hg.1.trans (hi x hx).1))
  have hdeg := natDegree_le_of_dvd hpg hg0
  have hp1 := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  refine ⟨(GPoly.gcd O x.1 (GPoly.sub O r [u]), x.2 ++ [u]), List.mem_flatMap.mpr ⟨x, hx, List.mem_filterMap.mpr ⟨u, hu, ?_⟩⟩, hpg⟩
  simp only [two_le_length_trim M _ hg0 (by omega), ↓reduceIte]

lemma pieces_foldl (R : GPoly α) (hR0 : tp R ≠ 0) :
    ∀ (rus done pcs : List (GPoly α × List α)), PiecesInv M R done pcs →
      PiecesCover M R done pcs →
      PiecesInv M R (done ++ rus) (rus.foldl (fun pcs x ↦ refineStep O x.1 x.2 pcs) pcs) ∧
      PiecesCover M R (done ++ rus) (rus.foldl (fun pcs x ↦ refineStep O x.1 x.2 pcs) pcs)
  | [], done, pcs, hi, hc => by simpa using ⟨hi, hc⟩
  | x :: rus, done, pcs, hi, hc => by
    have := pieces_foldl R hR0 rus (done ++ [x]) _ (piecesInv_step M R done pcs x.1 x.2 hi)
      (piecesCover_step M R hR0 done pcs x.1 x.2 hi hc)
    simpa using this

/-- **The pieces of `refineAll`.** -/
theorem refineAll_spec (R : GPoly α) (hR0 : tp R ≠ 0) (rus : List (GPoly α × List α)) :
    PiecesInv M R rus (refineAll O R rus) ∧ PiecesCover M R rus (refineAll O R rus) := by
  have := pieces_foldl M R hR0 rus [] [(R, [])] (fun x hx ↦ by
      simp only [List.mem_singleton] at hx; subst hx; simp)
    (fun p _ hpR _ ↦ ⟨_, List.mem_singleton_self _, hpR⟩)
  simpa [refineAll] using this

end VerifiedRisch
