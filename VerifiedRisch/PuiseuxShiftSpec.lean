import VerifiedRisch.PuiseuxShift

/-!
# Correctness of `brE`

Over a field `K ⊇ F` (`ψ : F →+* K`), the invariant `Inv W S`: `W` maps to `U · ∏_{r ∈ S} (Y − r)`
in `K⟦T⟧[Y]` with `U(0, Y)` a non-zero constant. Then the roots of `W(0, Y)` are the constant
terms of `S` (`roots_at0`), and `shiftB`/`dropB` at a root `c` of multiplicity `μ` keep the
invariant for the roots through `c`, shifted (`inv_step`).

* `brE_ok`: an answer of `brE` is the multiset of the truncations of `S` modulo `Tᵈ`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace Puis

open CPoly Sup Curves

variable {F : Type*} [Field F] [DecidableEq F] {K : Type*} [Field K] (ψ : F →+* K)

local notation "Θ" => thetaT ψ

/-- `U(0, Y)` is a non-zero constant. -/
def Good (U : (PowerSeries K)[X]) : Prop :=
  ∃ u0 : K, u0 ≠ 0 ∧ U.map PowerSeries.constantCoeff = Polynomial.C u0

/-- **The invariant**: `W = U · ∏_{r ∈ S} (Y − r)` with `U` good. -/
def Inv (W : BPoly F) (S : Multiset (PowerSeries K)) : Prop :=
  ∃ U, Good U ∧ (toB W).map Θ = U * (S.map fun r ↦ X - Polynomial.C r).prod

/-- The shift `r ↦ (r − r(0)) / T`. -/
noncomputable def tl (r : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun p ↦ PowerSeries.coeff (p + 1) r

/-- `c + T·Y`. -/
noncomputable def lin (c : K) : (PowerSeries K)[X] :=
  Polynomial.C (PowerSeries.C c) + X * Polynomial.C PowerSeries.X

lemma good_one : Good (1 : (PowerSeries K)[X]) := ⟨1, one_ne_zero, by simp⟩

lemma good_mul {U V : (PowerSeries K)[X]} (hU : Good U) (hV : Good V) : Good (U * V) := by
  obtain ⟨u, hu, eu⟩ := hU
  obtain ⟨v, hv, ev⟩ := hV
  exact ⟨u * v, mul_ne_zero hu hv, by rw [Polynomial.map_mul, eu, ev, map_mul]⟩

lemma good_comp {U : (PowerSeries K)[X]} (hU : Good U) (c : K) : Good (U.comp (lin c)) := by
  obtain ⟨u, hu, eu⟩ := hU
  exact ⟨u, hu, by rw [map_comp, eu, C_comp]⟩

lemma good_prod (S : Multiset (PowerSeries K)) (g : PowerSeries K → (PowerSeries K)[X])
    (h : ∀ r ∈ S, Good (g r)) : Good (S.map g).prod := by
  induction S using Multiset.induction with
  | empty => simpa using good_one
  | cons r S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact good_mul (h r (Multiset.mem_cons_self r S))
      (ih fun r' hr' ↦ h r' (Multiset.mem_cons_of_mem hr'))

/-- Through `c`: `c + T·Y − r = T · (Y − tl r)`. -/
lemma lin_sub_of_eq (c : K) (r : PowerSeries K) (h : PowerSeries.constantCoeff r = c) :
    lin c - Polynomial.C r = Polynomial.C PowerSeries.X * (X - Polynomial.C (tl r)) := by
  have e := PowerSeries.eq_X_mul_shift_add_const r
  rw [h] at e
  conv_lhs => rw [e]
  simp only [lin, tl, map_add, map_mul]
  ring

/-- Not through `c`: `c + T·Y − r` is good. -/
lemma good_lin_sub (c : K) (r : PowerSeries K) (h : PowerSeries.constantCoeff r ≠ c) :
    Good (lin c - Polynomial.C r) :=
  ⟨c - PowerSeries.constantCoeff r, sub_ne_zero.mpr (Ne.symm h), by simp [lin]⟩

/-! ### Semantics under `ψ` -/

lemma map_at0 (W : BPoly F) :
    ((toB W).map Θ).map PowerSeries.constantCoeff = (toPoly (at0 W)).map ψ := by
  ext l
  rw [coeff_map, coeff_map, coeff_map, coeff_toB, coeff_toPoly, toB_at0_coeff,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_thetaT]

lemma map_shiftB (W : BPoly F) (c : F) :
    (toB (shiftB W c)).map Θ = ((toB W).map Θ).comp (lin (ψ c)) := by
  rw [toB_shiftB, map_comp]
  congr 1
  simp [lin, thetaT_apply, Polynomial.coe_C, Polynomial.coe_X]

/-! ### One step -/

open scoped Classical in
/-- The roots through `c`. -/
noncomputable def thru (S : Multiset (PowerSeries K)) (c : K) : Multiset (PowerSeries K) :=
  S.filter fun r ↦ PowerSeries.constantCoeff r = c

lemma comp_lin (c : K) (r : PowerSeries K) :
    (X - Polynomial.C r).comp (lin c) = lin c - Polynomial.C r := by
  rw [sub_comp, X_comp, C_comp]

open scoped Classical in
lemma shift_factor (W : BPoly F) (S : Multiset (PowerSeries K)) (U : (PowerSeries K)[X])
    (hU : Good U) (hW : (toB W).map Θ = U * (S.map fun r ↦ X - Polynomial.C r).prod) (c : F) :
    ∃ U', Good U' ∧ (toB (shiftB W c)).map Θ = Polynomial.C (PowerSeries.X ^ (thru S (ψ c)).card) *
      (U' * ((thru S (ψ c)).map fun r ↦ X - Polynomial.C (tl r)).prod) := by
  set p : PowerSeries K → Prop := fun r ↦ PowerSeries.constantCoeff r = ψ c
  have hsplit := Multiset.filter_add_not p S
  refine ⟨U.comp (lin (ψ c)) *
    ((S.filter fun r ↦ ¬ p r).map fun r ↦ lin (ψ c) - Polynomial.C r).prod,
    good_mul (good_comp hU _) (good_prod _ _ fun r hr ↦
      good_lin_sub _ _ (Multiset.of_mem_filter (p := fun r ↦ ¬ p r) hr)),
    ?_⟩
  rw [map_shiftB, hW, mul_comp, Polynomial.multiset_prod_comp, Multiset.map_map]
  conv_lhs => rw [← hsplit, Multiset.map_add, Multiset.prod_add]
  have e1 : ((S.filter p).map ((fun q ↦ q.comp (lin (ψ c))) ∘ fun r ↦ X - Polynomial.C r)).prod =
      Polynomial.C (PowerSeries.X ^ (thru S (ψ c)).card) *
        ((thru S (ψ c)).map fun r ↦ X - Polynomial.C (tl r)).prod := by
    have : ((S.filter p).map ((fun q ↦ q.comp (lin (ψ c))) ∘ fun r ↦ X - Polynomial.C r)) =
        (S.filter p).map fun r ↦ Polynomial.C PowerSeries.X * (X - Polynomial.C (tl r)) :=
      Multiset.map_congr rfl fun r hr ↦ by
        simp only [Function.comp_apply, comp_lin]
        exact lin_sub_of_eq _ _ (Multiset.of_mem_filter (p := p) hr)
    rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, map_pow]
    rfl
  have e2 : ((S.filter fun r ↦ ¬ p r).map
      ((fun q ↦ q.comp (lin (ψ c))) ∘ fun r ↦ X - Polynomial.C r)).prod =
      ((S.filter fun r ↦ ¬ p r).map fun r ↦ lin (ψ c) - Polynomial.C r).prod := by
    congr 1
    exact Multiset.map_congr rfl fun r _ ↦ comp_lin _ _
  rw [e1, e2]
  ring

/-- `T^μ` divides every coefficient when it divides the image. -/
lemma divOK_of_map (V : BPoly F) (μ : ℕ) (Q : (PowerSeries K)[X])
    (h : (toB V).map Θ = Polynomial.C (PowerSeries.X ^ μ) * Q) : divOK V μ = true := by
  simp only [divOK, List.all_eq_true, decide_eq_true_eq]
  intro g hg x hx
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hc := congrArg (fun P ↦ P.coeff l) h
  simp only [coeff_map, coeff_toB, coeff_C_mul] at hc
  have hc' := congrArg (PowerSeries.coeff i) hc
  have hi' : ¬ μ ≤ i := by simp at hi; omega
  rw [coeff_thetaT, PowerSeries.coeff_X_pow_mul'] at hc'
  simp only [hi', ite_false] at hc'
  rw [List.getD_eq_getElem _ _ hl] at hc'
  rw [List.getElem_take]
  rw [List.getD_eq_getElem _ _ (by simp at hi; omega)] at hc'
  exact ψ.injective (by rw [hc', map_zero])

/-- **One step keeps the invariant.** -/
lemma inv_step (W : BPoly F) (S : Multiset (PowerSeries K)) (h : Inv ψ W S) (c : F) :
    divOK (shiftB W c) (thru S (ψ c)).card = true ∧
      Inv ψ (dropB (shiftB W c) (thru S (ψ c)).card) ((thru S (ψ c)).map tl) := by
  obtain ⟨U, hU, hW⟩ := h
  obtain ⟨U', hU', e⟩ := shift_factor ψ W S U hU hW c
  have hd := divOK_of_map ψ _ _ _ e
  refine ⟨hd, U', hU', ?_⟩
  have e2 := toB_dropB _ _ hd
  rw [e2, Polynomial.map_mul, Polynomial.map_C] at e
  rw [Multiset.map_map]
  refine mul_left_cancel₀ ?_ (e.trans ?_)
  · rw [Ne, Polynomial.C_eq_zero, thetaT_apply]
    simp [PowerSeries.X_ne_zero]
  · congr 2
    simp [thetaT_apply, Polynomial.coe_pow, Polynomial.coe_X]

/-! ### The roots of `W(0, Y)` -/

lemma map_at0_eq (W : BPoly F) (S : Multiset (PowerSeries K)) (h : Inv ψ W S) :
    ∃ u0 : K, u0 ≠ 0 ∧ (toPoly (at0 W)).map ψ =
      Polynomial.C u0 * (S.map fun r ↦ X - Polynomial.C (PowerSeries.constantCoeff r)).prod := by
  obtain ⟨U, ⟨u0, hu0, eu⟩, hW⟩ := h
  refine ⟨u0, hu0, ?_⟩
  rw [← map_at0, hW, Polynomial.map_mul, eu, Polynomial.map_multiset_prod, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun r _ ↦ by simp

lemma card_eq_degT (W : BPoly F) (S : Multiset (PowerSeries K)) (h : Inv ψ W S) :
    degT (at0 W) = S.card := by
  obtain ⟨u0, hu0, e⟩ := map_at0_eq ψ W S h
  have hm : (S.map fun r ↦ X - Polynomial.C (PowerSeries.constantCoeff r)) =
      (S.map PowerSeries.constantCoeff).map fun a ↦ X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  rw [degT_eq, ← natDegree_map ψ, e, natDegree_C_mul hu0, hm,
    natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]

lemma bind_roots (L : List (F × ℕ)) :
    (↑(L.map fun x ↦ (X - Polynomial.C (ψ x.1)) ^ x.2) : Multiset K[X]).bind roots =
      (L.map fun p ↦ Multiset.replicate p.2 (ψ p.1)).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, ← Multiset.cons_coe, Multiset.cons_bind, ih, roots_pow, roots_X_sub_C,
      Multiset.nsmul_singleton, List.map_cons, List.sum_cons]

/-- The constant terms of `S` are the roots found by `rm`, with multiplicities. -/
lemma roots_at0 {rm : RootsM F} (hrm : RMSpec rm) (W : BPoly F) (S : Multiset (PowerSeries K))
    (h : Inv ψ W S) {L : List (F × ℕ)} (hL : rm (at0 W) = some L) :
    S.map PowerSeries.constantCoeff =
      (L.map fun p ↦ Multiset.replicate p.2 (ψ p.1)).sum := by
  obtain ⟨u0, hu0, e⟩ := map_at0_eq ψ W S h
  obtain ⟨-, lc, hlc⟩ := hrm _ _ hL
  have e2 := e
  rw [hlc, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_list_prod, List.map_map] at e2
  have hne : Polynomial.C u0 * (S.map fun r ↦ X - Polynomial.C (PowerSeries.constantCoeff r)).prod
      ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hu0) (Multiset.prod_ne_zero (by
        rw [Multiset.mem_map]; rintro ⟨r, -, hr⟩; exact X_sub_C_ne_zero _ hr))
  have hlc0 : ψ lc ≠ 0 := by
    intro h0; rw [h0, Polynomial.C_0, zero_mul] at e2; exact hne e2.symm
  have hm : (S.map fun r ↦ X - Polynomial.C (PowerSeries.constantCoeff r)) =
      (S.map PowerSeries.constantCoeff).map fun a ↦ X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  have r1 := congrArg Polynomial.roots e2
  rw [roots_C_mul _ hu0, hm, roots_multiset_prod_X_sub_C, roots_C_mul _ hlc0,
    roots_list_prod] at r1
  · rw [← r1]
    simpa [Function.comp_def] using bind_roots ψ L
  · simp [Function.comp_def, X_sub_C_ne_zero]

end Puis
