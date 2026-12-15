import VerifiedRisch.PuiseuxShiftSpec

/-!
# `brE` returns the truncated roots

* `brE_ok`: if `W` maps to `U · ∏_{r ∈ S} (Y − r)` (`Inv`), an answer of `brE rm d W` is, as a
  multiset, the truncations of the `r ∈ S` modulo `Tᵈ`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace Puis

open CPoly Sup Curves

/-- Splitting a multiset by the values of `g`. -/
lemma sum_filter_eq {α β : Type*} [DecidableEq β] (g : α → β) :
    ∀ (vs : List β) (S : Multiset α), vs.Nodup → (∀ r ∈ S, g r ∈ vs) →
      (vs.map fun v ↦ S.filter (g · = v)).sum = S
  | [], S, _, hc => by
    simp only [List.map_nil, List.sum_nil]
    exact (Multiset.eq_zero_of_forall_notMem fun r hr ↦ by simpa using hc r hr).symm
  | v :: vs, S, hnd, hc => by
    rw [List.nodup_cons] at hnd
    have ih := sum_filter_eq g vs (S.filter (g · ≠ v)) hnd.2 fun r hr ↦ by
      have h1 := hc r (Multiset.mem_of_mem_filter hr)
      have h2 : g r ≠ v := Multiset.of_mem_filter (p := (g · ≠ v)) hr
      rcases List.mem_cons.mp h1 with h | h
      · exact absurd h h2
      · exact h
    rw [List.map_cons, List.sum_cons]
    conv_rhs => rw [← Multiset.filter_add_not (g · = v) S]
    congr 1
    rw [← ih]
    congr 1
    refine List.map_congr_left fun v' hv' ↦ ?_
    rw [Multiset.filter_filter]
    refine Multiset.filter_congr fun r _ ↦ ⟨fun h ↦ ⟨h, fun h' ↦ hnd.1 (by rw [← h', h]; exact hv')⟩,
      fun h ↦ h.1⟩

variable {F : Type*} [Field F] [DecidableEq F] {K : Type*} [Field K] (ψ : F →+* K)

/-- The count of `ψ c` among the roots listed with multiplicities. -/
lemma count_rep_sum [DecidableEq K] (L : List (F × ℕ)) (hnd : (L.map Prod.fst).Nodup)
    {c : F} {μ : ℕ} (hc : (c, μ) ∈ L) :
    ((L.map fun p ↦ Multiset.replicate p.2 (ψ p.1)).sum).count (ψ c) = μ := by
  induction L with
  | nil => simp at hc
  | cons q L ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, Multiset.count_add, Multiset.count_replicate]
    rcases List.mem_cons.mp hc with h | h
    · subst h
      have h0 : ((L.map fun p ↦ Multiset.replicate p.2 (ψ p.1)).sum).count (ψ c) = 0 := by
        clear ih hc
        induction L with
        | nil => simp
        | cons p L ih' =>
          rw [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
          rw [List.map_cons, List.sum_cons, Multiset.count_add, Multiset.count_replicate,
            ih' ⟨hnd.1.2, hnd.2.2⟩,
            ite_eq_right (fun e ↦ hnd.1.1 (ψ.injective e).symm)]
      simp [h0]
    · have hq : q.1 ≠ c := fun e ↦ hnd.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) h)
      rw [ih hnd.2 h, ite_eq_right (fun e ↦ hq (ψ.injective e))]
      simp

lemma mem_rep_sum (L : List (F × ℕ)) {v : K}
    (h : v ∈ (L.map fun p ↦ Multiset.replicate p.2 (ψ p.1)).sum) : ∃ p ∈ L, v = ψ p.1 := by
  induction L with
  | nil => simp at h
  | cons q L ih =>
    rw [List.map_cons, List.sum_cons, Multiset.mem_add] at h
    rcases h with h | h
    · exact ⟨q, List.mem_cons_self .., Multiset.eq_of_mem_replicate h⟩
    · obtain ⟨p, hp, e⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, e⟩

/-- The truncation modulo `Tᵈ`. -/
noncomputable def trunc (d : ℕ) (r : PowerSeries K) : List K :=
  (List.range d).map fun i ↦ PowerSeries.coeff i r

lemma trunc_succ (d : ℕ) (r : PowerSeries K) :
    trunc (d + 1) r = PowerSeries.constantCoeff r :: trunc d (tl r) := by
  simp only [trunc, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · exact PowerSeries.coeff_zero_eq_constantCoeff_apply r
  · exact List.map_congr_left fun i _ ↦ by simp [tl, PowerSeries.coeff_mk]

variable {rm : RootsM F} (hrm : RMSpec rm)
include hrm

open scoped Classical in
lemma card_thru {W : BPoly F} {S : Multiset (PowerSeries K)} (h : Inv ψ W S)
    {L : List (F × ℕ)} (hL : rm (at0 W) = some L) {c : F} {μ : ℕ} (hc : (c, μ) ∈ L) :
    (thru S (ψ c)).card = μ := by
  have e := roots_at0 ψ hrm W S h hL
  have e2 := congrArg (Multiset.count (ψ c)) e
  rw [count_rep_sum ψ L (hrm _ _ hL).1 hc, Multiset.count_map] at e2
  rw [← e2, thru]
  congr 1
  exact Multiset.filter_congr fun r _ ↦ eq_comm

open scoped Classical in
lemma sum_thru {W : BPoly F} {S : Multiset (PowerSeries K)} (h : Inv ψ W S)
    {L : List (F × ℕ)} (hL : rm (at0 W) = some L) :
    (L.map fun p ↦ thru S (ψ p.1)).sum = S := by
  have e := roots_at0 ψ hrm W S h hL
  have hnd : ((L.map Prod.fst).map ψ).Nodup := (hrm _ _ hL).1.map ψ.injective
  have := sum_filter_eq PowerSeries.constantCoeff ((L.map Prod.fst).map ψ) S hnd fun r hr ↦ by
    have hm : PowerSeries.constantCoeff r ∈ S.map PowerSeries.constantCoeff :=
      Multiset.mem_map_of_mem _ hr
    rw [e] at hm
    obtain ⟨p, hp, ep⟩ := mem_rep_sum ψ L hm
    rw [ep]
    exact List.mem_map_of_mem (List.mem_map_of_mem hp)
  conv_rhs => rw [← this]
  rw [List.map_map, List.map_map]
  rfl

open scoped Classical in
/-- **The answer of `brE` is the truncated roots.** -/
theorem brE_ok : ∀ (d : ℕ) (W : BPoly F) (S : Multiset (PowerSeries K)), Inv ψ W S →
    ∀ ys, brE rm d W = .ok ys → (↑(ys.map (List.map ψ)) : Multiset (List K)) = S.map (trunc d)
  | 0, W, S, h, ys, e => by
    simp only [brE, Except.ok.injEq] at e
    subst e
    have ht : trunc 0 = fun _ : PowerSeries K ↦ ([] : List K) := by funext r; simp [trunc]
    rw [card_eq_degT ψ W S h, List.map_replicate, ht, Multiset.map_const', List.map_nil,
      Multiset.coe_replicate]
  | d + 1, W, S, h, ys, e => by
    simp only [brE] at e
    split at e
    · cases e
    rename_i L hL
    -- every sublist of `L`
    have key : ∀ L' : List (F × ℕ), (∀ p ∈ L', p ∈ L) → ∀ ys,
        L'.foldr (brStep (brE rm d) W) (.ok []) = .ok ys →
        (↑(ys.map (List.map ψ)) : Multiset (List K)) =
          (L'.map fun p ↦ (thru S (ψ p.1)).map (trunc (d + 1))).sum := by
      intro L'
      induction L' with
      | nil => intro _ ys e; cases e; simp
      | cons p L' ih =>
        intro hsub ys e
        rw [List.foldr_cons] at e
        obtain ⟨-, b, a, hb, ha, rfl⟩ := brStep_ok e
        have hpL := hsub p (List.mem_cons_self ..)
        have hμ := card_thru ψ hrm h hL hpL
        obtain ⟨-, hinv⟩ := inv_step ψ W S h p.1
        rw [hμ] at hinv
        have eb := brE_ok d _ _ hinv b hb
        have ea := ih (fun q hq ↦ hsub q (List.mem_cons_of_mem _ hq)) a ha
        rw [List.map_cons, List.sum_cons, ← ea, List.map_append, ← Multiset.coe_add]
        congr 1
        rw [List.map_map, Multiset.map_map] at *
        have : (b.map (List.map ψ ∘ (p.1 :: ·))) = (b.map (List.map ψ)).map (ψ p.1 :: ·) := by
          rw [List.map_map]; rfl
        rw [this, ← Multiset.map_coe, eb, Multiset.map_map]
        refine Multiset.map_congr rfl fun r hr ↦ ?_
        rw [Function.comp_apply, Function.comp_apply, trunc_succ]
        congr 1
        unfold thru at hr
        exact (Multiset.of_mem_filter hr).symm
    rw [key L (fun _ h ↦ h) ys e]
    conv_rhs => rw [← sum_thru ψ hrm h hL]
    rw [show ∀ l : List (Multiset (PowerSeries K)), Multiset.map (trunc (d + 1)) l.sum =
      (l.map (Multiset.map (trunc (d + 1)))).sum from
        fun l ↦ map_list_sum (Multiset.mapAddMonoidHom (trunc (d + 1))) l, List.map_map]
    rfl

end Puis
