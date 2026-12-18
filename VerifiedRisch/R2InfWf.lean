import VerifiedRisch.R2InfRun
import VerifiedRisch.R2InfRde

/-!
# The loop at infinity keeps the shape of its state (milestone H6)

`infPrde_wf`: in the final state of `infPrde` every coordinate form and every condition is a form
in the first `np` parameters (`IInv`), whatever the oracle returns and whatever the data are. The
shape is needed to read the parameters `μ₀ … μ_{np−1}` off the output.
-/

namespace VerifiedRisch.R2

open GPoly Ech

variable {α : Type*} {O : COps α} (n : ℕ)

lemma pivotFrom_lt (k q : ℕ) (ρ : List α) (h : pivotFrom O k ρ = some q) : q < ρ.length := by
  have hm := List.mem_of_getLast? h
  simp only [List.mem_filter, List.mem_range] at hm
  exact hm.1

/-- One elimination keeps the shape. -/
theorem elimOne_inv (Gs : List (Row α)) (k : ℕ) (hk : Gs.length ≤ k) (st st' : ISt α)
    (h : elimOne O k st = some st') (hI : IInv n Gs st) : IInv n Gs st' := by
  simp only [elimOne] at h
  split at h
  · exact absurd h (by simp)
  rename_i i hi
  have hiR := List.mem_range.1 (List.mem_of_find?_eq_some hi)
  set ρ := st.rows.getD i [] with hρ
  have hρm : ρ ∈ st.rows := by rw [hρ, List.getD_eq_getElem _ _ hiR]; exact List.getElem_mem _
  split at h
  · exact absurd h (by simp)
  rename_i q hq
  split at h
  · exact absurd h (by simp)
  rename_i r hr'
  have hkq : k ≤ q := by
    have hm := List.mem_of_getLast? hq
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.2.1
  have hqρ := pivotFrom_lt k q ρ hq
  have hrr := constRow_spec q ρ r hr'
  have hρn := hI.rlen ρ hρm
  have hrn : r.length ≤ st.np := by rw [hrr, length_fSmul]; exact hρn
  have hqN : q < st.np := by omega
  simp only [Option.some.injEq] at h; subst h
  have hys : ∀ i', (st.ys.map (·.map (substF O q r))).getD i' [] =
      (st.ys.getD i' []).map (substF O q r) := fun i' ↦ by
    by_cases hi' : i' < st.ys.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map,
        List.getD_eq_getElem _ _ hi']
    · rw [List.getD_eq_default _ _ (by simpa using hi'), List.getD_eq_default _ _ (by omega),
        List.map_nil]
  have hFL : ∀ (p : List (List α)), FL st.np p → FL (st.np - 1) (p.map (substF O q r)) :=
    fun p hp l ↦ by
      by_cases hl : l < p.length
      · rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
          ← List.getD_eq_getElem p [] hl]
        exact length_substF_le q st.np r _ hqN hrn (hp l)
      · rw [List.getD_eq_default _ _ (by simpa using hl)]; simp
  refine ⟨by simp [hI.ylen], fun i' ↦ ?_, fun ρ' h' ↦ ?_, show Gs.length ≤ st.np - 1 by omega⟩
  · rw [hys]; exact hFL _ (hI.qlen i')
  · obtain ⟨ρ0, h0, rfl⟩ := List.mem_map.1 (List.mem_filter.1 h').1
    exact length_substF_le q st.np r _ hqN hrn (hI.rlen ρ0 (List.mem_of_mem_eraseIdx h0))

theorem elimC_inv (Gs : List (Row α)) (k : ℕ) (hk : Gs.length ≤ k) :
    ∀ (m : ℕ) (st : ISt α), IInv n Gs st → IInv n Gs (elimC O k m st)
  | 0, st, hI => hI
  | m + 1, st, hI => by
    simp only [elimC]
    split
    · rename_i st' h
      exact elimC_inv Gs k hk m st' (elimOne_inv n Gs k hk st st' h hI)
    · exact hI

/-- One step of the loop keeps the shape. -/
theorem iStep_inv (prdeR : α → List (List α) → List (List α) × List (List α)) (w0 w1 : α)
    (EM : GPoly α × List (Row α)) (e : List ℤ) (a b : GPoly α) (Gs : List (Row α)) (j : ℤ)
    (st : ISt α) (hI : IInv n Gs st) : IInv n Gs (iStep O n prdeR w0 w1 EM e a b Gs j st) := by
  set δ := max a.length b.length - 1 with hδ
  set R := resid O n w0 w1 EM a b Gs st.ys
  have hR := FL_resid (O := O) n w0 w1 EM a b Gs st.ys hI.mle hI.qlen
  unfold iStep
  dsimp only
  split_ifs with hab
  · refine addV_inv n Gs e j _ st hI fun k ↦ ?_
    rw [getD_map_nil _ rfl, length_fSmul]
    by_cases hk : k < n
    · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
      exact length_coefInf_le _ _ _ _ _ (hR k)
    · rw [List.getD_eq_default _ _ (by simpa using hk)]; simp
  · refine addV_inv n Gs e j _ _ ?_ fun k ↦ ?_
    · refine ⟨hI.ylen, fun i l ↦ (hI.qlen i l).trans (Nat.le_add_right _ _), fun ρ hρ ↦ ?_,
        hI.mle.trans (Nat.le_add_right _ _)⟩
      rcases List.mem_append.1 hρ with h | h
      · exact (hI.rlen ρ h).trans (Nat.le_add_right _ _)
      · obtain ⟨ρ0, -, rfl⟩ := List.mem_map.1 h
        exact List.length_take_le _ _
    · by_cases hk : k < n
      · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
        refine length_fSum_le _ _ fun u hu ↦ ?_
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
        rw [length_fSmul, length_fUnit]
        exact Nat.add_lt_add_left (List.mem_range.1 hl) _
      · rw [List.getD_eq_default _ _ (by simpa using hk)]; simp

theorem iRun_inv (prdeR : α → List (List α) → List (List α) × List (List α)) (w0 w1 : α)
    (EM : GPoly α × List (Row α)) (e : List ℤ) (a b : GPoly α) (Gs : List (Row α)) :
    ∀ (s : ℕ) (N : ℤ) (st : ISt α), IInv n Gs st →
      IInv n Gs (iRun O n prdeR w0 w1 EM e a b Gs N s st)
  | 0, N, st, hI => hI
  | s + 1, N, st, hI => by
    have h1 := iStep_inv (O := O) n prdeR w0 w1 EM e a b Gs N st hI
    exact iRun_inv prdeR w0 w1 EM e a b Gs s (N - 1) _ (elimC_inv n Gs _ le_rfl _ _ h1)

/-- **The final state of `infPrde` has the shape**: forms in the first `np` parameters. -/
theorem infPrde_wf (prdeR : α → List (List α) → List (List α) × List (List α)) (w0 w1 : α)
    (EM : GPoly α × List (Row α)) (e : List ℤ) (a b : GPoly α) (Gs : List (Row α)) (N : ℤ) :
    (∀ i, FL (infPrde O n prdeR w0 w1 EM e a b Gs N).np
        ((infPrde O n prdeR w0 w1 EM e a b Gs N).ys.getD i [])) ∧
      (∀ ρ ∈ (infPrde O n prdeR w0 w1 EM e a b Gs N).rows,
        ρ.length ≤ (infPrde O n prdeR w0 w1 EM e a b Gs N).np) ∧
      Gs.length ≤ (infPrde O n prdeR w0 w1 EM e a b Gs N).np := by
  have hI0 : IInv n Gs (⟨List.replicate n [], [], Gs.length⟩ : ISt α) :=
    ⟨by simp, fun i ↦ by
      by_cases hi : i < n
      · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
        exact FL_nil _
      · rw [List.getD_eq_default _ _ (by simpa using hi)]; exact FL_nil _, by simp, le_rfl⟩
  have hI := iRun_inv (O := O) n prdeR w0 w1 EM e a b Gs
    (N - (e.map (fun x ↦ -x)).foldr min N + 1).toNat N _ hI0
  refine ⟨hI.qlen, fun ρ hρ ↦ ?_, hI.mle⟩
  rcases List.mem_append.1 hρ with h | h
  · exact hI.rlen ρ h
  · obtain ⟨L, hL, hρL⟩ := List.mem_flatten.1 h
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hL
    have hkn : k < n := by simpa [resid] using hk
    have := FL_resid (O := O) n w0 w1 EM a b Gs _ hI.mle hI.qlen k
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hρL
    have h2 := this l
    rwa [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hl] at h2

/-- **`rdeAuto` returns forms in the first `np` parameters.** -/
theorem rdeAuto_wf (fs : Row α) (P : RischOps α)
    (prdeR : α → List (List α) → List (List α) × List (List α)) (exp : Bool) (η : α) (o : Ord α)
    (e : List ℤ) (fr : GPoly α × GPoly α) (gs : List (El α)) :
    (∀ i, FL (rdeAuto n fs P prdeR exp η o e fr gs).2.np
        ((rdeAuto n fs P prdeR exp η o e fr gs).2.ys.getD i [])) ∧
      (∀ ρ ∈ (rdeAuto n fs P prdeR exp η o e fr gs).2.rows,
        ρ.length ≤ (rdeAuto n fs P prdeR exp η o e fr gs).2.np) ∧
      gs.length ≤ (rdeAuto n fs P prdeR exp η o e fr gs).2.np := by
  refine ⟨(infPrde_wf (O := P.O) n _ _ _ _ _ _ _ _ _).1,
    (infPrde_wf (O := P.O) n _ _ _ _ _ _ _ _ _).2.1,
    le_trans (le_of_eq ?_) (infPrde_wf (O := P.O) n _ _ _ _ _ _ _ _ _).2.2⟩
  simp

end VerifiedRisch.R2
