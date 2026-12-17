import VerifiedRisch.PuiseuxAt
import VerifiedRisch.RootsGood

/-!
# Where a missing root can come from

Over a field `K ⊇ F` (`ψ : F →+* K`), `errSet d Q` is the finite set of polynomials `Q'(0, Y)` over
the nodes `Q'` of the tree of `Q ∈ K⟦T⟧[Y]` to depth `d`: the children of a node are its shifts
`Q(T, c + T·Y) / T^μ` at the roots `c` of `Q(0, Y)` of multiplicity `μ`. The tree is defined over
`K` alone, whatever the field `F`.

* `errSet_finite`;
* `brE_err_mem`: a polynomial that `brE` reports as not splitting over `F` maps into `errSet`;
* `errSet_ne`: below a node with `Q(0, Y) ≠ 0`, no listed polynomial is zero;
* `certAt_err`: so does one that `certAt` reports, at an index no later than any index where the
  search stops.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace Puis

open CPoly Sup Curves

section Tree

variable {K : Type*} [Field K]

open scoped Classical in
/-- The children of a node: its shifts at the roots of `Q(0, Y)`, divided by `T^μ`. -/
noncomputable def kids (Q : (PowerSeries K)[X]) : Set (PowerSeries K)[X] :=
  {Q' | ∃ c ∈ (Q.map PowerSeries.constantCoeff).roots,
    Polynomial.C (PowerSeries.X ^ (Q.map PowerSeries.constantCoeff).rootMultiplicity c) * Q' =
      Q.comp (lin c)}

/-- The polynomials `Q'(0, Y)` over the tree of `Q` to depth `d`. -/
noncomputable def errSet : ℕ → (PowerSeries K)[X] → Set K[X]
  | 0, _ => ∅
  | d + 1, Q => insert (Q.map PowerSeries.constantCoeff) (⋃ Q' ∈ kids Q, errSet d Q')

lemma kids_finite (Q : (PowerSeries K)[X]) : (kids Q).Finite := by
  classical
  have : kids Q = ⋃ c ∈ (Q.map PowerSeries.constantCoeff).roots.toFinset,
      {Q' | Polynomial.C (PowerSeries.X ^ (Q.map PowerSeries.constantCoeff).rootMultiplicity c) * Q' =
        Q.comp (lin c)} := by
    ext Q'; simp [kids]
  rw [this]
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun c _ ↦ ?_
  refine Set.Subsingleton.finite fun Q₁ h₁ Q₂ h₂ ↦ ?_
  have h0 : Polynomial.C (PowerSeries.X ^ (Q.map PowerSeries.constantCoeff).rootMultiplicity c) ≠
      (0 : (PowerSeries K)[X]) :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero _ PowerSeries.X_ne_zero)
  exact mul_left_cancel₀ h0 (h₁.trans h₂.symm)

lemma errSet_finite : ∀ (d : ℕ) (Q : (PowerSeries K)[X]), (errSet d Q).Finite
  | 0, _ => Set.finite_empty
  | d + 1, Q => (Set.Finite.biUnion (kids_finite Q) fun Q' _ ↦ errSet_finite d Q').insert _

end Tree

variable {F : Type*} [Field F] [DecidableEq F] {K : Type*} [Field K] (ψ : F →+* K)

local notation "Θ" => thetaT ψ

lemma brStep_err_some {r : BPoly F → Except (Option (CPoly F)) (List (CPoly F))} {W : BPoly F}
    {p : F × ℕ} {acc : Except (Option (CPoly F)) (List (CPoly F))} {g : CPoly F}
    (h : brStep r W p acc = .error (some g)) : divOK (shiftB W p.1) p.2 = true ∧
      (r (dropB (shiftB W p.1) p.2) = .error (some g) ∨ acc = .error (some g)) := by
  unfold brStep at h
  split_ifs at h with hd
  · refine ⟨hd, ?_⟩
    rcases h1 : r (dropB (shiftB W p.1) p.2) with e | b <;> rcases h2 : acc with e' | a <;>
      simp only [h1, h2, reduceCtorEq, Except.error.injEq] at h
    · exact Or.inl (by rw [h])
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  · cases h

/-- The roots of `W(0, Y)` with multiplicities, under `ψ`. -/
lemma roots_map_at0 {rm : RootsM F} (hrm : RMSpec rm) (hg : RMGood rm) (W : BPoly F)
    {L : List (F × ℕ)} (hL : rm (at0 W) = some L) :
    ((toPoly (at0 W)).map ψ).roots = (L.map fun p ↦ Multiset.replicate p.2 (ψ p.1)).sum := by
  obtain ⟨-, lc, hlc⟩ := hrm _ _ hL
  have hne := (hg _ _ hL).1
  have hlc0 : ψ lc ≠ 0 := by
    rw [_root_.map_ne_zero]; rintro rfl; rw [Polynomial.C_0, zero_mul] at hlc; exact hne hlc
  rw [hlc, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_list_prod, List.map_map,
    roots_C_mul _ hlc0, roots_list_prod]
  · simpa [Function.comp_def] using bind_roots ψ L
  · simp [Function.comp_def, X_sub_C_ne_zero]

/-- **A reported polynomial comes from the tree over `K`.** -/
theorem brE_err_mem {rm : RootsM F} (hrm : RMSpec rm) (hg : RMGood rm) :
    ∀ (d : ℕ) (W : BPoly F) (g : CPoly F), brE rm d W = .error (some g) →
      (toPoly g).map ψ ∈ errSet d ((toB W).map Θ)
  | 0, W, g, h => by simp [brE] at h
  | d + 1, W, g, h => by
    classical
    simp only [brE] at h
    split at h
    · cases h
      rw [errSet, map_at0]; exact Set.mem_insert _ _
    rename_i L hL
    rw [errSet]
    refine Set.mem_insert_of_mem _ ?_
    have hroots := roots_map_at0 ψ hrm hg W hL
    have hnd := (hrm _ _ hL).1
    have key : ∀ L' : List (F × ℕ), (∀ p ∈ L', p ∈ L) →
        L'.foldr (brStep (brE rm d) W) (.ok []) = .error (some g) →
        (toPoly g).map ψ ∈ ⋃ Q' ∈ kids ((toB W).map Θ), errSet d Q' := by
      intro L'
      induction L' with
      | nil => intro _ h; cases h
      | cons p L' ih =>
        intro hsub h
        rw [List.foldr_cons] at h
        obtain ⟨hd, h1 | h1⟩ := brStep_err_some h
        · have hp := hsub p (List.mem_cons_self ..)
          refine Set.mem_biUnion (x := (toB (dropB (shiftB W p.1) p.2)).map Θ) ?_
            (brE_err_mem hrm hg d _ g h1)
          refine ⟨ψ p.1, ?_, ?_⟩
          · rw [map_at0, hroots]
            obtain ⟨-, hpos⟩ := hg _ _ hL
            have := count_rep_sum ψ L hnd hp
            rw [← Multiset.count_pos, this]; exact hpos p hp
          · rw [map_at0, ← count_roots, hroots, count_rep_sum ψ L hnd hp, ← map_shiftB,
              toB_dropB _ _ hd, Polynomial.map_mul, Polynomial.map_C, map_pow]
            congr 1
            simp [thetaT_apply]
        · exact ih (fun q hq ↦ hsub q (List.mem_cons_of_mem _ hq)) h1
    exact key L (fun _ h ↦ h) h

/-- **A polynomial reported by `certAt`** comes from the tree at an index `k ≤ k'` for every `k'`
where the search stops. -/
theorem certAt_err {rm : RootsM F} (hrm : RMSpec rm) (hg : RMGood rm) {Fc : BPoly F} {n : ℕ}
    {a : F} {pmin : ℕ → ℕ} {h : ∃ k, stopAt rm Fc n a pmin k = true} {g : CPoly F}
    (he : certAt rm Fc n a pmin h = .error g) :
    ∃ k, (∀ k', stopAt rm Fc n a pmin k' = true → k ≤ k') ∧
      (toPoly g).map ψ ∈ errSet (pAt n pmin k).2.2 (repEq ψ Fc a (pAt n pmin k).1) := by
  refine ⟨Nat.find h, fun k' hk' ↦ Nat.find_min' h hk', ?_⟩
  have hs := Nat.find_spec h
  unfold certAt at he
  generalize Nat.find h = k at he hs ⊢
  unfold stopAt at hs
  rw [← map_atPt]
  split at he
  · rename_i g' e
    cases he
    exact brE_err_mem ψ hrm hg _ _ _ e
  · rename_i e
    rw [e] at hs; cases hs
  · cases he


section TreeNe

variable {K : Type*} [Field K]

lemma kids_ne {Q Q' : (PowerSeries K)[X]} (hQ : Q.map PowerSeries.constantCoeff ≠ 0)
    (h : Q' ∈ kids Q) : Q'.map PowerSeries.constantCoeff ≠ 0 := by
  obtain ⟨c, -, hc⟩ := h
  set Q0 := Q.map PowerSeries.constantCoeff
  set μ := Q0.rootMultiplicity c
  set P := Q.comp (X + Polynomial.C (PowerSeries.C c))
  have hlin : lin c = (X + Polynomial.C (PowerSeries.C c)).comp (Polynomial.C PowerSeries.X * X) := by
    simp [lin]; ring
  have e1 : Q'.coeff μ = P.coeff μ := by
    have := congrArg (fun R ↦ R.coeff μ) hc
    simp only [coeff_C_mul, hlin, ← comp_assoc, comp_C_mul_X_coeff] at this
    rw [mul_comm (P.coeff μ)] at this
    exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) this
  have e2 : P.map PowerSeries.constantCoeff = Q0.comp (X + Polynomial.C c) := by
    simp [P, Q0, Polynomial.map_comp]
  have hne : Q0.comp (X + Polynomial.C c) ≠ 0 := by
    rwa [Ne, comp_X_add_C_eq_zero_iff]
  intro h0
  have h1 := congrArg (fun R ↦ R.coeff μ) h0
  simp only [coeff_map, coeff_zero, e1] at h1
  rw [← coeff_map, e2, show μ = (Q0.comp (X + Polynomial.C c)).natTrailingDegree from
    rootMultiplicity_eq_natTrailingDegree] at h1
  exact hne (trailingCoeff_eq_zero.mp h1)

lemma errSet_ne : ∀ (d : ℕ) (Q : (PowerSeries K)[X]), Q.map PowerSeries.constantCoeff ≠ 0 →
    ∀ p ∈ errSet d Q, p ≠ 0
  | 0, _, _, p, hp => by simp [errSet] at hp
  | d + 1, Q, hQ, p, hp => by
    rw [errSet] at hp
    rcases hp with rfl | hp
    · exact hQ
    · simp only [Set.mem_iUnion] at hp
      obtain ⟨Q', hQ', hp⟩ := hp
      exact errSet_ne d Q' (kids_ne hQ hQ') p hp

end TreeNe

end Puis
