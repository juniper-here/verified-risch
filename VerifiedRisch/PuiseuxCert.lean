import VerifiedRisch.PuiseuxShiftOk
import RischTragerBronstein.Torsion.CertExistPt

/-!
# Truncated roots pass RTB's branch check

If `G(a + Tᴺ, Y)` (`repEq`) is `∏_{r ∈ l} (Y − r)` over `K⟦T⟧` with simple roots, there is a
bound `B` such that, for `prec > B` and `L ≥ B + prec`, any list whose image is the multiset of
truncations of the roots modulo `Tᴸ` passes `certCheck` (`certCheck_of_trunc`). `B` bounds the
orders of `∂G/∂Y` at the roots and the first coefficients where two roots differ.
-/

open Polynomial

namespace Puis

open CPoly Sup Curves

set_option linter.unusedSectionVars false

/-- A common bound for finitely many monotone properties. -/
lemma exists_bound {α : Type*} (P : α → ℕ → Prop) (hmono : ∀ a B B', B ≤ B' → P a B → P a B') :
    ∀ l : List α, (∀ a ∈ l, ∃ B, P a B) → ∃ B, ∀ a ∈ l, P a B
  | [], _ => ⟨0, by simp⟩
  | a :: l, h => by
    obtain ⟨B1, h1⟩ := h a (List.mem_cons_self ..)
    obtain ⟨B2, h2⟩ := exists_bound P hmono l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    refine ⟨max B1 B2, fun b hb ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hmono _ _ _ (le_max_left _ _) h1
    · exact hmono _ _ _ (le_max_right _ _) (h2 b hb)

variable {F : Type*} [Field F] [DecidableEq F] {K : Type*} [Field K] (ψ : F →+* K)

lemma getD_of_trunc {y : CPoly F} {L : ℕ} {r : PowerSeries K} (h : y.map ψ = trunc L r) {i : ℕ}
    (hi : i < L) : ψ (y.getD i 0) = PowerSeries.coeff i r := by
  have hlen : y.length = L := by simpa [trunc] using congrArg List.length h
  have := congrArg (fun z : List K ↦ z.getD i 0) h
  rw [List.getD_eq_getElem _ _ (by simpa [hlen] using hi),
    List.getD_eq_getElem _ _ (by simpa [trunc] using hi)] at this
  rw [List.getD_eq_getElem _ _ (by omega)]
  simpa [trunc] using this

omit [DecidableEq F] in
/-- The bound of `certCheck_of_B`: the orders of `D` at the roots and where two roots differ. -/
lemma bound_K (l : List (PowerSeries K)) (D : PowerSeries K → PowerSeries K)
    (hder : ∀ r ∈ l, D r ≠ 0) :
    ∃ B, ∀ r ∈ l, (∃ d ≤ B, (∀ i < d, PowerSeries.coeff i (D r) = 0) ∧
      PowerSeries.coeff d (D r) ≠ 0) ∧
      ∀ r' ∈ l, r ≠ r' → ∃ i ≤ B, PowerSeries.coeff i r ≠ PowerSeries.coeff i r' := by
  classical
  exact exists_bound
    (fun r B ↦ (∃ d ≤ B, (∀ i < d, PowerSeries.coeff i (D r) = 0) ∧ PowerSeries.coeff d (D r) ≠ 0) ∧
      ∀ r' ∈ l, r ≠ r' → ∃ i ≤ B, PowerSeries.coeff i r ≠ PowerSeries.coeff i r')
    (fun r B B' hBB' h ↦ ⟨by obtain ⟨d, hd, h1⟩ := h.1; exact ⟨d, hd.trans hBB', h1⟩,
      fun r' hr' hne ↦ by obtain ⟨i, hi, h1⟩ := h.2 r' hr' hne; exact ⟨i, hi.trans hBB', h1⟩⟩) l
    (fun r hr ↦ by
      have hex : ∃ i, PowerSeries.coeff i (D r) ≠ 0 := by
        by_contra hc; push Not at hc
        exact hder r hr (PowerSeries.ext fun i ↦ by rw [hc i, map_zero])
      obtain ⟨B2, hB2⟩ := exists_bound
        (fun r' B ↦ r ≠ r' → ∃ i ≤ B, PowerSeries.coeff i r ≠ PowerSeries.coeff i r')
        (fun r' B B' hBB' h hne ↦ by obtain ⟨i, hi, h1⟩ := h hne; exact ⟨i, hi.trans hBB', h1⟩) l
        (fun r' _ ↦ by
          by_cases hrr : r = r'
          · exact ⟨0, fun h ↦ absurd hrr h⟩
          · have : ∃ i, PowerSeries.coeff i r ≠ PowerSeries.coeff i r' := by
              by_contra hc; push Not at hc; exact hrr (PowerSeries.ext hc)
            obtain ⟨i, hi⟩ := this
            exact ⟨i, fun _ ↦ ⟨i, le_rfl, hi⟩⟩)
      refine ⟨max (Nat.find hex) B2, ⟨Nat.find hex, le_max_left _ _, fun i hi ↦ ?_,
        Nat.find_spec hex⟩, fun r' hr' hne ↦ ?_⟩
      · by_contra h; exact Nat.find_min hex hi h
      · obtain ⟨i, hi, h1⟩ := hB2 r' hr' hne; exact ⟨i, hi.trans (le_max_right _ _), h1⟩)

/-- **Truncated roots pass the branch check**, beyond a bound `B` from `bound_K`. -/
theorem certCheck_of_B (Fc : BPoly F) (n : ℕ) (a : F) (N : ℕ) (hN : 0 < N)
    (l : List (PowerSeries K)) (hl : l.length = n)
    (hsplit : repEq ψ Fc a N = (l.map fun r ↦ X - Polynomial.C r).prod)
    (hder : ∀ r ∈ l, (derivative (repEq ψ Fc a N)).eval r ≠ 0) (B : ℕ)
    (hB : ∀ r ∈ l, (∃ d ≤ B, (∀ i < d, PowerSeries.coeff i ((derivative (repEq ψ Fc a N)).eval r) = 0) ∧
      PowerSeries.coeff d ((derivative (repEq ψ Fc a N)).eval r) ≠ 0) ∧
      ∀ r' ∈ l, r ≠ r' → ∃ i ≤ B, PowerSeries.coeff i r ≠ PowerSeries.coeff i r') :
    ∀ prec L, B < prec → B + prec ≤ L → ∀ ys : List (CPoly F),
      (↑(ys.map (List.map ψ)) : Multiset (List K)) = (↑l : Multiset _).map (trunc L) →
      certCheck Fc n a ⟨N, ys, prec⟩ = true := by
  classical
  have hnd : l.Nodup := nodup_of_derivative l fun r hr ↦ by rw [← hsplit]; exact hder r hr
  intro prec L hprec hL ys hys
  -- the root of each entry
  have hmem : ∀ y ∈ ys, ∃ r ∈ l, y.map ψ = trunc L r := fun y hy ↦ by
    have : y.map ψ ∈ (↑(ys.map (List.map ψ)) : Multiset (List K)) :=
      Multiset.mem_coe.mpr (List.mem_map_of_mem hy)
    rw [hys] at this
    obtain ⟨r, hr, e⟩ := Multiset.mem_map.mp this
    exact ⟨r, Multiset.mem_coe.mp hr, e.symm⟩
  have hlen : ys.length = n := by
    have := congrArg Multiset.card hys
    simpa [hl] using this
  -- the images are distinct
  have hinj : ∀ r ∈ l, ∀ r' ∈ l, trunc L r = trunc L r' → r = r' := fun r hr r' hr' e ↦ by
    by_contra hne
    obtain ⟨i, hi, h1⟩ := (hB r hr).2 r' hr' hne
    have := congrArg (fun z : List K ↦ z.getD i 0) e
    simp only [trunc] at this
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      at this
    simp at this
    exact h1 this
  have hnd2 : (ys.map (List.map ψ)).Nodup := by
    rw [← Multiset.coe_nodup, hys]
    exact Multiset.Nodup.map_on (fun r hr r' hr' e ↦ hinj r hr r' hr' e) (Multiset.coe_nodup.mpr hnd)
  simp only [certCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hN, hlen⟩, fun y hy ↦ ?_⟩, ?_⟩
  · obtain ⟨r, hr, e⟩ := hmem y hy
    obtain ⟨⟨d, hd, hd0, hd1⟩, -⟩ := hB r hr
    refine rootCheck_of_root ψ r (by rw [hsplit]; exact eval_prod_of_mem l r hr) d hd0 hd1
      (by omega) ?_
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [map_sub, coeff_thetaT, getD_of_trunc ψ e (by omega), sub_self]
  · simp only [sepCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true]
    intro k hk k' hk'
    by_cases hkk : k = k'
    · exact Or.inl hkk
    right
    have hk2 : k < ys.length := hk
    have hk2' : k' < ys.length := hk'
    obtain ⟨r, hr, e⟩ := hmem _ (List.getElem_mem hk2)
    obtain ⟨r', hr', e'⟩ := hmem _ (List.getElem_mem hk2')
    have hne : r ≠ r' := by
      rintro rfl
      have := (List.Nodup.getElem_inj_iff hnd2 (i := k) (j := k') (hi := by simpa using hk2)
        (hj := by simpa using hk2')).mp (by simp [e, e'])
      exact hkk this
    obtain ⟨i, hi, h1⟩ := (hB r hr).2 r' hr' hne
    refine ⟨i, by omega, fun h ↦ h1 ?_⟩
    rw [List.getD_eq_getElem _ _ hk2, List.getD_eq_getElem _ _ hk2'] at h
    rw [← getD_of_trunc ψ e (by omega), ← getD_of_trunc ψ e' (by omega), h]

/-- **Truncated roots pass the branch check.** -/
theorem certCheck_of_trunc (Fc : BPoly F) (n : ℕ) (a : F) (N : ℕ) (hN : 0 < N)
    (l : List (PowerSeries K)) (hl : l.length = n)
    (hsplit : repEq ψ Fc a N = (l.map fun r ↦ X - Polynomial.C r).prod)
    (hder : ∀ r ∈ l, (derivative (repEq ψ Fc a N)).eval r ≠ 0) :
    ∃ B, ∀ prec L, B < prec → B + prec ≤ L → ∀ ys : List (CPoly F),
      (↑(ys.map (List.map ψ)) : Multiset (List K)) = (↑l : Multiset _).map (trunc L) →
      certCheck Fc n a ⟨N, ys, prec⟩ = true := by
  obtain ⟨B, hB⟩ := bound_K l (fun r ↦ (derivative (repEq ψ Fc a N)).eval r) hder
  exact ⟨B, certCheck_of_B ψ Fc n a N hN l hl hsplit hder B hB⟩

end Puis
