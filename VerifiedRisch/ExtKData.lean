import VerifiedRisch.ExtBound
import VerifiedRisch.CurveMob

/-!
# The finite set for a problem and all its base changes

For a curve problem `P0` over `F0` and an embedding `ι0 : F0 →+* K` into an algebraically closed
`K`, one finite `Ω ⊆ K` holds every root of every polynomial that `certsOf` reports for a base
change `P0.baseChange φ` along `φ : F0 →+* F`, read through any `ψ : F →+* K` with `ψ ∘ φ = ι0`.
The reported polynomial is also one on which the root finder failed.

* `brE_err_rm`, `certAt_err_rm`, `certsOf_err_rm`: a reported polynomial has no root list;
* **`err_bound_bc`**.
-/

open Polynomial

namespace Puis

open CPoly Sup NFC Curves

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [DecidableEq F]

theorem brE_err_rm {rm : RootsM F} : ∀ (d : ℕ) (W : BPoly F) (g : CPoly F),
    brE rm d W = .error (some g) → rm g = none
  | 0, W, g, h => by simp [brE] at h
  | d + 1, W, g, h => by
    simp only [brE] at h
    split at h
    · rename_i e; cases h; exact e
    rename_i L hL
    have key : ∀ L' : List (F × ℕ), L'.foldr (brStep (brE rm d) W) (.ok []) = .error (some g) →
        rm g = none := by
      intro L'
      induction L' with
      | nil => intro h; cases h
      | cons p L' ih =>
        intro h
        rw [List.foldr_cons] at h
        obtain ⟨-, h1 | h1⟩ := brStep_err_some h
        · exact brE_err_rm d _ g h1
        · exact ih h1
    exact key L h

theorem certAt_err_rm {rm : RootsM F} {Fc : BPoly F} {n : ℕ} {a : F} {pmin : ℕ → ℕ}
    {h : ∃ k, stopAt rm Fc n a pmin k = true} {g : CPoly F}
    (he : certAt rm Fc n a pmin h = .error g) : rm g = none := by
  have hs := Nat.find_spec h
  unfold certAt at he
  generalize Nat.find h = k at he hs
  unfold stopAt at hs
  split at he
  · rename_i g' e
    cases he
    exact brE_err_rm _ _ _ e
  · rename_i e
    rw [e] at hs; cases hs
  · cases he

theorem certsOf_err_rm [CharZero F] {rm : RootsM F} {P : CurveProb F} {hS : P.shapeOK = true}
    {hrm : RMSpec rm} {g : CPoly F} (h : certsOf rm P hS hrm = .error g) : rm g = none := by
  unfold certsOf at h
  rcases hL : rm (mul P.D (discRC P.Fc P.n P.k)) with _ | L <;>
    simp only [hL, Except.error.injEq] at h
  · subst h; exact hL
  rcases hp : ptsOf (fun a ↦ certAt rm P.Fc P.n a (pminFin P a) (hexFin P hS hrm a))
      (L.map Prod.fst) with e | pts <;>
    rcases hi : certAt rm (invB P.Fc P.k (P.k * P.n)) P.n 0 (pminInf P) (hexInf P hS hrm) with
      e' | inf <;> simp only [hp, hi, reduceCtorEq, Except.error.injEq] at h <;> subst h
  · obtain ⟨a, -, he⟩ := ptsOf_err _ _ _ hp; exact certAt_err_rm he
  · obtain ⟨a, -, he⟩ := ptsOf_err _ _ _ hp; exact certAt_err_rm he
  · exact certAt_err_rm hi

/-- A Bézout identity, mapped. -/
lemma bezout_mapK {A0 B0 : Type*} [Field A0] [Field B0] (ι : A0 →+* B0) (W : A0[X][X]) (R : A0[X])
    (A B : A0[X][X]) (hAB : Polynomial.C R = A * W + B * derivative W) :
    Polynomial.C (R.map ι) = A.map (mapRingHom ι) * W.map (mapRingHom ι) +
      B.map (mapRingHom ι) * derivative (W.map (mapRingHom ι)) := by
  have := congrArg (Polynomial.map (mapRingHom ι)) hAB
  simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using this

/-- **One finite set for all base changes.** -/
theorem err_bound_bc {F0 : Type*} [Field F0] [DecidableEq F0] [CharZero F0] (P0 : CurveProb F0)
    (hS : P0.shapeOK = true) {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (ι0 : F0 →+* K) :
    ∃ Ω : Set K, Ω.Finite ∧ ∀ {F : Type} [Field F] [DecidableEq F] [CharZero F] (φ : F0 →+* F)
      (ψ : F →+* K), ψ.comp φ = ι0 → ∀ (rm : RootsM F) (hrm : RMSpec rm), RMGood rm →
      ∀ pts inf g, certsOf rm (P0.baseChange φ P0.k pts inf) (shapeOK_baseChange φ P0 hS pts inf)
        hrm = .error g → toPoly g ≠ 0 ∧ rm g = none ∧ ∀ z, ((toPoly g).map ψ).IsRoot z → z ∈ Ω := by
  obtain ⟨-, ⟨hmon, hn, hk⟩, ⟨hmonI, hnI⟩, -, hΔ⟩ := CurveNF.shapeFacts P0 hS
  obtain ⟨R, A, B, hR, hAB⟩ := CurveNF.sep_of_shape P0 hS
  obtain ⟨RI, AI, BI, hRI, hABI⟩ := CurveNF.sepInf_of_shape P0 hS
  have hinj := ι0.injective
  obtain ⟨Ω, hfin, hΩ⟩ := err_bound P0.n (P0.DWb + P0.DA + 1) ((toB P0.Fc).map (mapRingHom ι0))
    ((toB (invB P0.Fc P0.k (P0.k * P0.n))).map (mapRingHom ι0))
    ((toPoly (mul P0.D (discRC P0.Fc P0.n P0.k))).map ι0) ((toPoly P0.R0).map ι0)
    ((toPoly P0.D).map ι0) ((Polynomial.map_ne_zero_iff hinj).mpr hΔ) (hmon.map _)
    (by rw [hmon.natDegree_map, hn]) (R.map ι0) ((Polynomial.map_ne_zero_iff hinj).mpr hR) _ _
    (bezout_mapK ι0 _ R A B hAB) (hmonI.map _) (by rw [hmonI.natDegree_map, hnI]) (RI.map ι0)
    ((Polynomial.map_ne_zero_iff hinj).mpr hRI) _ _ (bezout_mapK ι0 _ RI AI BI hABI)
  refine ⟨Ω, hfin, fun {F} _ _ _ φ ψ hc rm hrm hg pts inf g h ↦ ?_⟩
  have hmm : ∀ p : F0[X], (p.map φ).map ψ = p.map ι0 := fun p ↦ by rw [Polynomial.map_map, hc]
  have hmmB : ∀ W : F0[X][X], (W.map (mapRingHom φ)).map (mapRingHom ψ) = W.map (mapRingHom ι0) :=
    fun W ↦ by rw [Polynomial.map_map, mapRingHom_comp, hc]
  obtain ⟨h0, hroots⟩ := hΩ ψ rm hrm hg _ _ rfl
    (by simp only [CurveProb.baseChange]; rw [toB_mapL, hmmB])
    (by simp only [CurveProb.baseChange]; rw [invB_map, toB_mapL, hmmB])
    (by simp only [CurveProb.baseChange]
        rw [CPoly.toPoly_mul, toPoly_mapHom, toPoly_discRC_map φ P0.Fc P0.n P0.k hmon hn hk,
          ← Polynomial.map_mul, ← CPoly.toPoly_mul, hmm])
    (by rw [toPoly_R0_baseChange φ P0 hS pts inf, hmm])
    (by simp only [CurveProb.baseChange]; rw [toPoly_mapHom, hmm])
    (by rw [DWb_baseChange, DA_baseChange]) g h
  exact ⟨h0, certsOf_err_rm h, hroots⟩

end Puis
