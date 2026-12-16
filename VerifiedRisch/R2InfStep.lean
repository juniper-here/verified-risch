import VerifiedRisch.R2InfStepInv

/-!
# The loop at infinity: one step is complete

`iStep_complete`: if the parameters `π` reproduce a true solution above weighted degree `j`, then
after the step at `j` some parameters `π'` (the old ones, plus the oracle's new ones) reproduce it
above `j − 1` and meet all conditions. It assumes that the derivation matrix has no pole at
infinity (`hM`, Seidenberg) and that the oracle meets `OSpec`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O) (n : ℕ)

local notation "tp" => GPoly.toPoly M

lemma getD_map_nil (f : List α → List α) (hf : f [] = []) (l : List (List α)) (k : ℕ) :
    (l.map f).getD k [] = f (l.getD k []) := by
  conv_lhs => rw [← hf]
  exact List.getD_map ..

/-- **One step of the loop at infinity keeps the solution.** -/
theorem iStep_complete (prdeR : α → List (List α) → List (List α) × List (List α))
    (w0 w1 : α) (EM : GPoly α × List (Row α)) (e : List ℤ) (a b : GPoly α) (Gs : List (Row α))
    (y : ℕ → K[X]) (c : ℕ → K)
    (hy : ∀ k < n, Lop (M.sem w0) (M.sem w1) (tp a) (tp b) (tp EM.1)
      (fun i k ↦ tp (mat EM.2 i k)) n y k =
        ∑ m ∈ Finset.range Gs.length, tp EM.1 * tp (Ech.ent k (Gs.getD m [])) * C (c m))
    (hE : tp EM.1 ≠ 0)
    (hM : ∀ i < n, ∀ k < n, DegLe (tp (mat EM.2 i k))
      ((tp EM.1).natDegree + e.getD k 0 - e.getD i 0))
    (ha : M.sem (a.getD (a.length - 1) O.zero) ≠ 0)
    (hb : b = [] ∨ M.sem (b.getD (b.length - 1) O.zero) ≠ 0)
    (hO : OSpec M n prdeR (dTop (M.sem w1) (tp EM.1) (fun i k ↦ tp (mat EM.2 i k)) e))
    (j : ℤ) (st : ISt α) (π : ℕ → K) (hI : IInv n Gs st) (hS : ISem M n Gs e y c j st π) :
    IInv n Gs (iStep O n prdeR w0 w1 EM e a b Gs j st) ∧
      ∃ π', ISem M n Gs e y c (j - 1) (iStep O n prdeR w0 w1 EM e a b Gs j st) π' := by
  obtain ⟨hπ, hc, hj, hr⟩ := hS
  set δ := max a.length b.length - 1 with hδ
  set R := resid O n w0 w1 EM a b Gs st.ys
  set S := (R.map List.length).foldr max 0 + (e.map Int.natAbs).foldr (· + ·) 0 + (j + δ).natAbs
  set Rf : ℕ → List α := fun k ↦ coefInf O (invSer O EM.1 S) ((GPoly.trim O EM.1).length - 1)
    (R.getD k []) (-e.getD k 0) (j + δ)
  set z : ℕ → K[X] := fun i ↦ y i - polyOf M (st.ys.getD i []) π
  have key : ∀ k < n, -VerifiedRisch.ev M (Rf k) π =
      M.sem (a.getD δ O.zero) * ((cz (z k) (j + e.getD k 0))′ + ((j : K) * M.sem w1) *
        cz (z k) (j + e.getD k 0) + ∑ i ∈ Finset.range n,
          dTop (M.sem w1) (tp EM.1) (fun i k ↦ tp (mat EM.2 i k)) e i k *
            cz (z i) (j + e.getD i 0)) + M.sem (b.getD δ O.zero) * cz (z k) (j + e.getD k 0) :=
    fun k hk ↦ ev_Rj M n w0 w1 EM e a b Gs st.ys π hπ y c hc hy hE hM j hj S k hk
  have hRl : ∀ k, (Rf k).length ≤ st.np := fun k ↦
    length_coefInf_le _ _ _ _ _ (FL_resid n w0 w1 EM a b Gs st.ys hI.mle hI.qlen k)
  have hRj : ∀ k < n, ((List.range n).map Rf).getD k [] = Rf k := fun k hk ↦ by
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  unfold iStep
  dsimp only
  split_ifs with hab
  · set Vs := ((List.range n).map Rf).map (fSmul O (O.neg (O.inv (b.getD δ O.zero))))
    change IInv n Gs (addV O n e j Vs st) ∧ ∃ π', ISem M n Gs e y c (j - 1) (addV O n e j Vs st) π'
    have hVg : ∀ k < n, Vs.getD k [] = fSmul O (O.neg (O.inv (b.getD δ O.zero))) (Rf k) :=
      fun k hk ↦ by rw [getD_map_nil _ rfl, hRj k hk]
    have hVl : ∀ k, (Vs.getD k []).length ≤ st.np := fun k ↦ by
      rw [getD_map_nil _ rfl, length_fSmul]
      by_cases hk : k < n
      · rw [hRj k hk]; exact hRl k
      · rw [List.getD_eq_default _ _ (by simpa using hk)]; simp
    have ha0 : M.sem (a.getD δ O.zero) = 0 := by
      rw [List.getD_eq_default _ _ (by omega), M.sem_zero]
    have hb0 : M.sem (b.getD δ O.zero) ≠ 0 := by
      rcases hb with rfl | h
      · simp at hab
      · rwa [hδ, show max a.length b.length - 1 = b.length - 1 by omega]
    refine ⟨addV_inv n Gs e j Vs st hI hVl, π, ?_⟩
    have hV : ∀ k < n, VerifiedRisch.ev M (Vs.getD k []) π = cz (z k) (j + e.getD k 0) := by
      intro k hk
      have := key k hk
      rw [ha0, zero_mul, zero_add] at this
      rw [hVg k hk, ev_fSmul, M.sem_neg, M.sem_inv, ← neg_neg (VerifiedRisch.ev M (Rf k) π), this]
      field_simp
    obtain ⟨h1, h2⟩ := addV_sem M n e j Vs st hI.ylen y π hj hV hr
    exact ⟨hπ, hc, h1, h2⟩
  · set ia := O.inv (a.getD δ O.zero)
    set f := O.add (O.mul (intC O j) w1) (O.mul (b.getD δ O.zero) ia)
    set hs := (List.range st.np).map fun p ↦ (List.range n).map fun i ↦
      O.neg (O.mul ((((List.range n).map Rf).getD i []).getD p O.zero) ia)
    set r := prdeR f hs
    set Vf := (List.range n).map fun i ↦ fSum O ((List.range r.1.length).map fun l ↦
      fSmul O ((r.1.getD l []).getD i O.zero) (fUnit O (st.np + l)))
    set st1 : ISt α :=
      ⟨st.ys, st.rows ++ r.2.map (fun ρ ↦ ρ.take (st.np + r.1.length)), st.np + r.1.length⟩
    change IInv n Gs (addV O n e j Vf st1) ∧
      ∃ π', ISem M n Gs e y c (j - 1) (addV O n e j Vf st1) π'
    have ha0 : M.sem (a.getD δ O.zero) ≠ 0 := by
      rwa [hδ, show max a.length b.length - 1 = a.length - 1 by omega]
    have hslen : hs.length = st.np := by simp [hs]
    have hsg : ∀ p < st.np, ∀ k < n, M.sem ((hs.getD p []).getD k O.zero) =
        -(M.sem ((Rf k).getD p O.zero) * (M.sem (a.getD δ O.zero))⁻¹) := fun p hp k hk ↦ by
      rw [List.getD_eq_getElem hs [] (by simpa [hs] using hp)]
      simp only [hs, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range,
        hRj k hk, M.sem_neg, M.sem_mul, M.sem_inv]
    have heq : ∀ k < n, (cz (z k) (j + e.getD k 0))′ + ∑ i ∈ Finset.range n,
        dTop (M.sem w1) (tp EM.1) (fun i k ↦ tp (mat EM.2 i k)) e i k * cz (z i) (j + e.getD i 0) +
        M.sem f * cz (z k) (j + e.getD k 0) =
        ∑ p ∈ Finset.range hs.length, π p * M.sem ((hs.getD p []).getD k O.zero) := by
      intro k hk
      have hR : ∑ p ∈ Finset.range hs.length, π p * M.sem ((hs.getD p []).getD k O.zero) =
          -VerifiedRisch.ev M (Rf k) π * (M.sem (a.getD δ O.zero))⁻¹ := by
        rw [hslen, ev_eq_sum M (Rf k) π st.np (hRl k), neg_mul, Finset.sum_mul,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [hsg p (Finset.mem_range.1 hp) k hk]; ring
      rw [hR, key k hk, M.sem_add, M.sem_mul, M.sem_mul, sem_intC, M.sem_inv]
      field_simp
      ring
    obtain ⟨μ, hμc, hμV, hμr⟩ := hO f hs π (fun k ↦ cz (z k) (j + e.getD k 0)) hπ heq
    set L := r.1.length
    set π' : ℕ → K := fun p ↦ if p < st.np then π p else μ (p - st.np)
    have hag : ∀ q < st.np, π q = π' q := fun q hq ↦ by simp [π', hq]
    have hFL : ∀ {N N' : ℕ} {p : List (List α)}, FL N p → N ≤ N' → FL N' p :=
      fun hp hN l ↦ (hp l).trans hN
    have hI1 : IInv n Gs st1 := by
      refine ⟨hI.ylen, fun i ↦ hFL (hI.qlen i) (Nat.le_add_right _ _), fun ρ hρ ↦ ?_,
        hI.mle.trans (Nat.le_add_right _ _)⟩
      rcases List.mem_append.1 hρ with h | h
      · exact (hI.rlen ρ h).trans (Nat.le_add_right _ _)
      · obtain ⟨ρ0, -, rfl⟩ := List.mem_map.1 h
        exact List.length_take_le _ _
    have hVg : ∀ k < n, Vf.getD k [] = fSum O ((List.range L).map fun l ↦
        fSmul O ((r.1.getD l []).getD k O.zero) (fUnit O (st.np + l))) := fun k hk ↦ by
      rw [List.getD_eq_getElem _ _ (by simpa [Vf] using hk)]
      simp [Vf]; rfl
    have hVl : ∀ k, (Vf.getD k []).length ≤ st1.np := fun k ↦ by
      by_cases hk : k < n
      · rw [hVg k hk]
        refine length_fSum_le _ _ fun u hu ↦ ?_
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
        rw [length_fSmul, length_fUnit]
        exact Nat.add_lt_add_left (List.mem_range.1 hl) _
      · rw [List.getD_eq_default _ _ (by simpa [Vf] using hk)]; simp
    have hpo : ∀ i, polyOf M (st1.ys.getD i []) π' = polyOf M (st.ys.getD i []) π := fun i ↦
      (polyOf_congr M _ (hI.qlen i) π π' hag).symm
    have hj1 : ∀ i < n, DegLe (y i - polyOf M (st1.ys.getD i []) π') (j + e.getD i 0) :=
      fun i hi ↦ by rw [hpo]; exact hj i hi
    have hV1 : ∀ k < n, VerifiedRisch.ev M (Vf.getD k []) π' =
        cz (y k - polyOf M (st1.ys.getD k []) π') (j + e.getD k 0) := fun k hk ↦ by
      rw [hpo, hμV k hk, hVg k hk, ev_fSum, List.map_map, sum_map_range]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Function.comp_apply, ev_fSmul, ev_fUnit, π']
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, mul_comm]
    have hr1 : ∀ ρ ∈ st1.rows, VerifiedRisch.ev M ρ π' = 0 := fun ρ hρ ↦ by
      rcases List.mem_append.1 hρ with h | h
      · rw [← ev_congr M ρ π π' st.np (hI.rlen ρ h) hag]; exact hr ρ h
      · obtain ⟨ρ0, hρ0, rfl⟩ := List.mem_map.1 h
        rw [ev_eq_sum M _ π' (st.np + L) (List.length_take_le _ _), Finset.sum_range_add,
          ← hμr ρ0 hρ0, hslen]
        congr 1
        · refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp := Finset.mem_range.1 hp
          rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
            ← List.getD_eq_getElem?_getD, ← hag p hp, mul_comm]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hl := Finset.mem_range.1 hl
          rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
            ← List.getD_eq_getElem?_getD, mul_comm]
          simp [π']
    obtain ⟨h1, h2⟩ := addV_sem M n e j Vf st1 hI.ylen y π' hj1 hV1 hr1
    refine ⟨addV_inv n Gs e j Vf st1 hI1 hVl, π', fun p ↦ ?_, fun m hm ↦ ?_, h1, h2⟩
    · simp only [π']; split_ifs; exacts [hπ p, hμc _]
    · rw [← hag m (by have := hI.mle; omega)]; exact hc m hm

end VerifiedRisch.R2
