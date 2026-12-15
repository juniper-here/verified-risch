import VerifiedRisch.R2Vec

/-!
# Round 2: the triangular solve is exact (milestone 2, step 4b)

`solve_spec`: if the rows are triangular (`IsTri`) and `v` is a `K[t]`-combination of them, `solve`
returns its coefficients.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma _root_.VerifiedRisch.Ech.IsTri.low {n j : ℕ} {L : List (Row α)} (h : IsTri M n j L) :
    ∀ r ∈ L, ∀ i < j, rsem M r i = 0 := by
  induction L generalizing j with
  | nil => simp
  | cons r L ih =>
    obtain ⟨h1, -, h3⟩ := h
    intro s hs i hi
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h1 i hi
    · exact ih h3 s hs i (by omega)

lemma _root_.VerifiedRisch.Ech.IsTri.tail {n j : ℕ} {L : List (Row α)} (h : IsTri M n (j + 1) L) :
    IsTri M (n - 1) j (L.map List.tail) := by
  induction L generalizing j with
  | nil => simp only [IsTri] at h ⊢; simp only [List.map_nil, IsTri]; omega
  | cons r L ih =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun i hi ↦ ?_, ?_, ih h3⟩
    · rw [rsem_tail]; exact h1 _ (by omega)
    · rw [rsem_tail]; exact h2

lemma getD_map_tail (L : List (Row α)) (k : ℕ) :
    (L.map List.tail).getD k [] = (L.getD k []).tail := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[k]? <;> rfl

/-- **The triangular solve returns the coefficients.** -/
theorem solve_spec (L : List (Row α)) (n : ℕ) (v : Row α) (c : ℕ → K[X]) (hT : IsTri M n 0 L)
    (hv : rsem M v = ∑ k ∈ Finset.range L.length, c k • rsem M (L.getD k [])) :
    ∀ k < L.length, toPoly M (ent k (solve O L v)) = c k := by
  obtain ⟨N, hN⟩ : ∃ N, L.length = N := ⟨_, rfl⟩
  induction N generalizing L n v c with
  | zero => intro k hk; omega
  | succ N ih =>
    obtain _ | ⟨r, rs⟩ := L
    · simp at hN
    obtain ⟨-, hr0, hT'⟩ := hT
    have hlow := hT'.low M
    have hv0 : rsem M v 0 = c 0 * rsem M r 0 := by
      have h0 := congrFun hv 0
      rw [Finset.sum_apply, List.length_cons, Finset.sum_range_succ'] at h0
      rw [h0, Finset.sum_eq_zero]
      · simp
      · intro k hk
        have : rsem M (rs.getD k []) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD]
          cases h : rs[k]? with
          | none => simp [rsem, ent]
          | some s => exact hlow s (List.mem_of_getElem? h) 0 (by omega)
        simp only [List.getD_cons_succ, Pi.smul_apply, smul_eq_mul, this, mul_zero]
    set q := (divMod O (ent 0 v) (ent 0 r)).1 with hq
    have hq' : toPoly M q = c 0 := by
      have hd : toPoly M (ent 0 r) ∣ toPoly M (ent 0 v) :=
        ⟨c 0, by change rsem M v 0 = _; rw [hv0, mul_comm]; rfl⟩
      have := div_mul_of_dvd M (ent 0 v) (ent 0 r) hr0 hd
      change rsem M v 0 = toPoly M q * rsem M r 0 at this
      rw [hv0] at this
      exact (mul_right_cancel₀ hr0 this).symm
    intro k hk
    rw [solve]
    cases k with
    | zero => simp only [ent, List.getD_cons_zero]; exact hq'
    | succ k =>
      simp only [ent, List.getD_cons_succ]
      refine ih _ (n - 1) _ (fun k ↦ c (k + 1)) hT'.tail ?_ (by simpa using hN) k
        (by simpa using hk)
      funext j
      rw [rsem_tail, rsem_rAdd, rsem_rNeg, rsem_rSmul, hv, List.length_map,
        List.length_cons, Finset.sum_range_succ']
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        List.getD_cons_zero, List.getD_cons_succ, getD_map_tail, rsem_tail]
      rw [show toPoly M (divMod O (List.getD v 0 []) (List.getD r 0 [])).1 = c 0 from hq']
      ring

end VerifiedRisch.R2
