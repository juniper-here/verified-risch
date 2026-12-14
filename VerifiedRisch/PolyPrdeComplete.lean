import VerifiedRisch.PolyPrdeSpec

/-!
# The polynomial parametric Risch equation: completeness and soundness

`polyPrde_complete`: every solution `q` of `A q′ + B q = Σ cᵢ Gᵢ` with `deg q ≤ n` and constant
`cᵢ` comes from constant parameters that meet every linear condition.

`polyPrde_sound`: conversely, constant parameters meeting the conditions give a solution.
-/

universe u

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*} {K : Type u} [Field K] [Differential K] [CharZero K] {P : RischOps α}
  {R : RischField K P} {w0 w1 : α} {A B : GPoly α} {Gs : List (GPoly α)} {n : ℕ}

local notation "W" => C (R.M.sem w0) + C (R.M.sem w1) * X
local notation "tp" => GPoly.toPoly R.M

omit [CharZero K] in
lemma combo_range_map (M : CField α K P.O) (π : ℕ → K) (Rf : List α) (np : ℕ)
    (hR : Rf.length ≤ np) (z : α) :
    combo ((List.range np).map π)
      (((List.range np).map fun p ↦ P.O.neg (P.O.mul (Rf.getD p P.O.zero) z)).map M.sem) =
      -(M.sem z * ev M Rf π) := by
  rw [combo_eq_sum, ev_eq_sum M Rf π np hR, Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp only [List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_range] at hk
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk)]
  simp only [List.getElem_map, List.getElem_range, M.sem_neg, M.sem_mul]
  ring

omit [Differential K] [CharZero K] in
lemma getD_range_map (π : ℕ → K) (np p : ℕ) (hp : p < np) :
    ((List.range np).map π).getD p 0 = π p := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp)]; simp

/-- The lead coefficient of a trimmed nonzero code is not zero. -/
lemma coeff_last_ne (G : GPoly α) (hG : GPoly.trim P.O G = G) (h0 : G ≠ []) :
    (tp G).coeff (G.length - 1) ≠ 0 := by
  have := GPoly.natDegree_toPoly_of_trim_ne_nil R.M (g := G) (by rwa [hG])
  rw [hG] at this
  rw [this.2.1]; exact this.2.2

/-- **One step keeps the invariants.** -/
lemma step_inv (hA : GPoly.trim P.O A = A) (hB : GPoly.trim P.O B = B) (hA0 : tp A ≠ 0)
    (Q : K[X]) (cs : List K) (s : ℕ) (hs : s ≤ n) (st : PSt α)
    (hS : SInv Gs n (s + 1) st) (π : ℕ → K) (hπ : PSem R Gs Q cs (s + 1) st π)
    (heq : tp A * implicitDeriv W Q + tp B * Q = gSum R Gs fun i ↦ cs.getD i 0) :
    SInv Gs n s (pStep P w0 w1 A B Gs s st) ∧
      ∃ π', PSem R Gs Q cs s (pStep P w0 w1 A B Gs s st) π' := by
  have hpiv := pivot Q cs s st π hS hπ heq
  obtain ⟨hc, hcs, hq, hrows⟩ := hπ
  have hRlen := length_eForm_le (O := P.O) w0 w1 A B Gs st.qs st.np hS.qlen hS.mle
    (s + pDelta A B)
  have hsl : s < st.qs.length := by rw [hS.len]; omega
  simp only [pStep]
  split_ifs with hlt
  · -- `deg A < deg B`: the coefficient is found by a division
    have hBδ := coeff_last_ne (R := R) B hB (by rintro rfl; simp at hlt)
    have hδ : pDelta A B = B.length - 1 := by unfold pDelta; omega
    have hAδ : (tp A).coeff (pDelta A B) = 0 := coeff_toPoly_of_le R _ _ (by omega)
    rw [← hδ] at hBδ
    refine ⟨⟨by simp [hS.len], ?_, hS.rlen, hS.mle, fun l hl ↦ ?_⟩, π, hc, hcs, fun l hl ↦ ?_,
      hrows⟩
    · exact length_set_getD_le _ _ _ _ hS.qlen (by rw [length_fSmul]; exact hRlen)
    · rw [getD_set_ne _ _ _ _ _ (by omega)]; exact hS.low l (by omega)
    · rw [getD_set_of_lt _ _ _ _ _ hsl]
      split_ifs with h
      · subst h
        rw [ev_fSmul, R.M.sem_neg, R.M.sem_inv, ← coeff_toPoly_sem R.M]
        rw [hAδ, zero_mul, add_zero] at hpiv
        field_simp
        linear_combination -hpiv
      · exact hq l (by omega)
  · -- otherwise: a parametric Risch equation over `K`
    have hA1 : A ≠ [] := by rintro rfl; exact hA0 rfl
    have hδ : pDelta A B = A.length - 1 := by unfold pDelta; omega
    have hAδ := coeff_last_ne (R := R) A hA hA1
    rw [← hδ] at hAδ
    set Rf := eForm P.O w0 w1 A B Gs st.qs (s + pDelta A B)
    set f := P.O.add (P.O.mul (P.O.natCast s) w1)
      (P.O.mul (B.getD (pDelta A B) P.O.zero) (P.O.inv (A.getD (pDelta A B) P.O.zero)))
    set bs := (List.range st.np).map fun p ↦
      P.O.neg (P.O.mul (Rf.getD p P.O.zero) (P.O.inv (A.getD (pDelta A B) P.O.zero)))
    set cs0 := (List.range st.np).map π
    have hcs0 : cs0.length = st.np := by simp [cs0]
    have hc0 : ∀ c ∈ cs0, c′ = 0 := by
      intro c hc'; simp only [cs0, List.mem_map] at hc'; obtain ⟨p, -, rfl⟩ := hc'; exact hc p
    have hK : (Q.coeff s)′ + R.M.sem f * Q.coeff s = combo cs0 (bs.map R.M.sem) := by
      rw [combo_range_map R.M π Rf st.np hRlen]
      simp only [f, R.M.sem_add, R.M.sem_mul, R.M.sem_natCast, R.M.sem_inv]
      rw [← coeff_toPoly_sem R.M, ← coeff_toPoly_sem R.M]
      field_simp
      linear_combination hpiv
    obtain ⟨ds, hdl, hdc, hy, hrw⟩ := (R.prde_spec f bs (Q.coeff s) cs0
      (by simp [cs0, bs]) hc0).mp hK
    set hs' := (P.prde f bs).1
    set π' : ℕ → K := fun p ↦ (cs0 ++ ds).getD p 0
    have hagree : ∀ p < st.np, π p = π' p := fun p hp ↦ by
      simp only [π']; rw [List.getD_append _ _ _ _ (by omega), getD_range_map π _ _ hp]
    refine ⟨⟨by simp [hS.len], ?_, ?_, ?_, fun l hl ↦ ?_⟩, π', ?_, ?_, ?_, ?_⟩
    · exact length_set_getD_le _ _ _ _ (fun k ↦ (hS.qlen k).trans (by dsimp only; omega))
        (length_newForm_le _ _)
    · intro ρ hρ
      rcases List.mem_append.mp hρ with h | h
      · exact (hS.rlen ρ h).trans (by dsimp only; omega)
      · obtain ⟨ρ0, -, rfl⟩ := List.mem_map.mp h
        simp
    · exact hS.mle.trans (by dsimp only; omega)
    · rw [getD_set_ne _ _ _ _ _ (by omega)]; exact hS.low l (by omega)
    · refine deriv_getD_eq_zero _ fun v hv ↦ ?_
      rcases List.mem_append.mp hv with h | h
      · exact hc0 v h
      · exact hdc v h
    · intro i hi; rw [← hagree i (by have := hS.mle; omega)]; exact hcs i hi
    · intro l hl
      rw [getD_set_of_lt _ _ _ _ _ hsl]
      split_ifs with h
      · subst h; rw [ev_newForm R.M _ _ _ _ hcs0, hy]
      · rw [← ev_congr R.M _ π π' st.np (hS.qlen l) hagree]; exact hq l (by omega)
    · intro ρ hρ
      rcases List.mem_append.mp hρ with h | h
      · rw [← ev_congr R.M _ π π' st.np (hS.rlen ρ h) hagree]; exact hrows ρ h
      · obtain ⟨ρ0, hρ0, rfl⟩ := List.mem_map.mp h
        have hlen : st.np + hs'.length = (cs0 ++ ds).length := by
          simp only [List.length_append, hcs0, hdl, List.length_map, hs']
        rw [hlen, ev_take]
        exact hrw _ (List.mem_map_of_mem hρ0)

omit [CharZero K] in
lemma length_pRun (s : ℕ) (st : PSt α) :
    (pRun P w0 w1 A B Gs s st).qs.length = st.qs.length := by
  induction s generalizing st with
  | zero => rfl
  | succ s ih => rw [pRun, ih]; simp only [pStep]; split_ifs <;> simp

/-- The invariants through the whole loop. -/
lemma run_inv (hA : GPoly.trim P.O A = A) (hB : GPoly.trim P.O B = B) (hA0 : tp A ≠ 0)
    (Q : K[X]) (cs : List K)
    (heq : tp A * implicitDeriv W Q + tp B * Q = gSum R Gs fun i ↦ cs.getD i 0) :
    ∀ (s : ℕ) (st : PSt α), s ≤ n + 1 → SInv Gs n s st → (∃ π, PSem R Gs Q cs s st π) →
      SInv Gs n 0 (pRun P w0 w1 A B Gs s st) ∧
        ∃ π, PSem R Gs Q cs 0 (pRun P w0 w1 A B Gs s st) π
  | 0, _, _, hS, hπ => ⟨hS, hπ⟩
  | s + 1, st, hs, hS, ⟨π, hπ⟩ => by
    obtain ⟨hS', hπ'⟩ := step_inv hA hB hA0 Q cs s (by omega) st hS π hπ heq
    exact run_inv hA hB hA0 Q cs heq s _ (by omega) hS' hπ'

lemma polyPrde_qs : (polyPrde P w0 w1 A B Gs n).qs =
    (pRun P w0 w1 A B Gs (n + 1) ⟨List.replicate (n + 1) [], [], Gs.length⟩).qs := rfl

lemma polyPrde_rows : (polyPrde P w0 w1 A B Gs n).rows =
    (pRun P w0 w1 A B Gs (n + 1) ⟨List.replicate (n + 1) [], [], Gs.length⟩).rows ++
      (List.range (pBound A B Gs n)).map (eForm P.O w0 w1 A B Gs (polyPrde P w0 w1 A B Gs n).qs) :=
  rfl

omit [Differential K] [CharZero K] in
lemma getD_replicate_nil (r k : ℕ) : (List.replicate r ([] : List α)).getD k [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_getD_replicate_default_eq]

/-- **Completeness**: every solution of degree `≤ n` comes from parameters meeting the
conditions. -/
theorem polyPrde_complete (hA : GPoly.trim P.O A = A) (hB : GPoly.trim P.O B = B)
    (hA0 : tp A ≠ 0) (Q : K[X]) (hQ : Q.natDegree ≤ n) (cs : List K) (hcs : ∀ c ∈ cs, c′ = 0)
    (heq : tp A * implicitDeriv W Q + tp B * Q = gSum R Gs fun i ↦ cs.getD i 0) :
    ∃ π : ℕ → K, (∀ p, (π p)′ = 0) ∧ (∀ i < Gs.length, π i = cs.getD i 0) ∧
      polyOf R.M (polyPrde P w0 w1 A B Gs n).qs π = Q ∧
      ∀ ρ ∈ (polyPrde P w0 w1 A B Gs n).rows, ev R.M ρ π = 0 := by
  have hS0 : SInv Gs n (n + 1) (⟨List.replicate (n + 1) [], [], Gs.length⟩ : PSt α) :=
    ⟨by simp, fun k ↦ by simp, by simp, le_rfl,
      fun l _ ↦ getD_replicate_nil _ _⟩
  have hπ0 : ∃ π, PSem R Gs Q cs (n + 1) (⟨List.replicate (n + 1) [], [], Gs.length⟩ : PSt α) π :=
    ⟨fun p ↦ cs.getD p 0, deriv_getD_eq_zero cs hcs, fun _ _ ↦ rfl, fun l hl ↦ by
      dsimp only
      rw [getD_replicate_nil, ev_nil, coeff_eq_zero_of_natDegree_lt (by omega)], by simp⟩
  obtain ⟨-, π, hc, hπc, hq, hrows⟩ :=
    run_inv (w0 := w0) (w1 := w1) hA hB hA0 Q cs heq (n + 1) _ le_rfl hS0 hπ0
  have hpoly : polyOf R.M (polyPrde P w0 w1 A B Gs n).qs π = Q := by
    ext l; rw [coeff_polyOf]; exact hq l (Nat.zero_le _)
  refine ⟨π, hc, hπc, hpoly, fun ρ hρ ↦ ?_⟩
  rw [polyPrde_rows] at hρ
  rcases List.mem_append.mp hρ with h | h
  · exact hrows ρ h
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
    rw [ev_eForm R.M w0 w1 A B Gs _ π hc k, ← gSum, hpoly, gSum_congr π _ hπc, heq, sub_self,
      coeff_zero]

omit [CharZero K] in
lemma length_getD_le_sum (Gs : List (GPoly α)) (i : ℕ) :
    (Gs.getD i []).length ≤ (Gs.map List.length).sum := by
  rcases lt_or_ge i Gs.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ h]; simp

/-- **Soundness**: parameters meeting the conditions give a solution. -/
theorem polyPrde_sound (π : ℕ → K) (hc : ∀ p, (π p)′ = 0)
    (hrows : ∀ ρ ∈ (polyPrde P w0 w1 A B Gs n).rows, ev R.M ρ π = 0) :
    tp A * implicitDeriv W (polyOf R.M (polyPrde P w0 w1 A B Gs n).qs π) +
      tp B * polyOf R.M (polyPrde P w0 w1 A B Gs n).qs π = gSum R Gs π := by
  set q := polyOf R.M (polyPrde P w0 w1 A B Gs n).qs π
  have hlen : (polyPrde P w0 w1 A B Gs n).qs.length = n + 1 := by
    rw [polyPrde_qs, length_pRun]; simp
  have hq : ∀ l, n + 1 ≤ l → q.coeff l = 0 := fun l hl ↦ by
    rw [coeff_polyOf, List.getD_eq_default _ _ (by omega), ev_nil]
  have hDq : ∀ l, n + 1 ≤ l → (implicitDeriv W q).coeff l = 0 := fun l hl ↦ by
    rw [coeff_implicitDeriv_lin, hq l hl, hq (l + 1) (by omega)]; simp
  rw [← sub_eq_zero]
  ext k
  rw [coeff_zero]
  by_cases hk : k < pBound A B Gs n
  · have := hrows _ (by
      rw [polyPrde_rows]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    rwa [ev_eForm R.M w0 w1 A B Gs _ π hc k, ← gSum] at this
  · unfold pBound at hk
    rw [coeff_sub, coeff_add,
      coeff_mul_eq_zero_of_le _ _ A.length (n + 1) k (fun i hi ↦ coeff_toPoly_of_le R _ _ hi)
        hDq (by omega),
      coeff_mul_eq_zero_of_le _ _ B.length (n + 1) k (fun i hi ↦ coeff_toPoly_of_le R _ _ hi)
        hq (by omega), gSum, finsetSum_coeff, Finset.sum_eq_zero fun i _ ↦ ?_]
    · simp
    · rw [coeff_C_mul, coeff_toPoly_of_le R _ _ (by have := length_getD_le_sum Gs i; omega),
        mul_zero]

end VerifiedRisch
