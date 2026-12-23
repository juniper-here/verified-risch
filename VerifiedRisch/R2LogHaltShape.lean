import VerifiedRisch.R2CurveProb

/-!
# N7b halting, step 1: the shape of `probR2`

**`shapeOK_probR2`**: R2's curve problem passes RTB's shape check (`CurveProb.shapeOK`, the part of
`valid` that does not involve the branch certificates) when the weight `kd` bounds the lengths of
the curve's coefficients, `n > 0`, the denominator is nonzero and the curve's discriminant is
nonzero. **`discRC_fcOf_ne_zero`**: the discriminant is nonzero for every curve that some
`CurveData` (in characteristic `0`) reads as `(toB Fc).map ψ`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Curves CPoly Sup

section InvB

variable {F : Type*} [Field F] [DecidableEq F]

lemma length_invBAux (k D : ℕ) : ∀ (i : ℕ) (W : BPoly F), (invBAux k D i W).length = W.length
  | _, [] => rfl
  | i, c :: W => by rw [invBAux, List.length_cons, List.length_cons, length_invBAux k D (i + 1) W]

lemma getD_invBAux (k D : ℕ) : ∀ (i : ℕ) (W : BPoly F) (j : ℕ), j < W.length →
    (invBAux k D i W).getD j [] = reflectC (D - k * (i + j)) (W.getD j [])
  | _, [], _, h => absurd h (by simp)
  | i, c :: W, 0, _ => by simp [invBAux]
  | i, c :: W, j + 1, h => by
    rw [invBAux, List.getD_cons_succ, List.getD_cons_succ,
      getD_invBAux k D (i + 1) W j (by simpa using h)]
    congr 2
    ring

lemma length_invB (W : BPoly F) (k D : ℕ) : (invB W k D).length = W.length :=
  length_invBAux k D 0 W

lemma getD_invB (W : BPoly F) (k D j : ℕ) (hj : j < W.length) :
    (invB W k D).getD j [] = reflectC (D - k * j) (W.getD j []) := by
  rw [invB, getD_invBAux k D 0 W j hj, zero_add]

end InvB

section Shape

variable {α : Type*} {F : Type*} [Field F] [DecidableEq F] (cv : α → F)

lemma le_DA (P : CurveProb F) (j : ℕ) (hj : j < P.A.length) :
    degT (P.A.getD j []) + P.k * j ≤ P.DA := by
  unfold CurveProb.DA
  have key : ∀ (l : List ℕ) (m : ℕ), j ∈ l →
      degT (P.A.getD j []) + P.k * j ≤
        l.foldr (fun i m ↦ max m (degT (P.A.getD i []) + P.k * i)) m := by
    intro l m hl
    induction l with
    | nil => cases hl
    | cons a l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.1 hl with rfl | hl
      · exact le_max_right _ _
      · exact (ih hl).trans (le_max_left _ _)
  exact key _ _ (List.mem_range.2 hj)

/-- **The shape check passes for R2's problem.** -/
theorem shapeOK_probR2 (n kd : ℕ) (fs : Row α) (e : El α) (hn : 0 < n)
    (hkd : ∀ j < n, (cvP cv (ent j fs)).length ≤ kd) (hD : CPoly.toPoly (cvP cv e.1) ≠ 0)
    (hdisc : CPoly.toPoly (discRC (fcOf cv n fs) n kd) ≠ 0) :
    (probR2 cv n kd fs e).shapeOK = true := by
  set P := probR2 cv n kd fs e with hP
  have hFc : P.Fc = fcOf cv n fs := rfl
  have hPn : P.n = n := rfl
  have hPk : P.k = kd := rfl
  have hPD : P.D = cvP cv e.1 := rfl
  have hPA : P.A = (cvB cv e.2).map CPoly.trim := rfl
  have hlen : P.Fc.length = n + 1 := length_fcOf cv n fs
  have hlast : P.Fc.getD n [] = [1] := by
    rw [hFc, getD_fcOf]; simp
  simp only [CurveProb.shapeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true']
  rw [hPn, hPk]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hlen⟩, hlast⟩, ?_⟩, ?_⟩, fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    fun j hj ↦ ?_⟩
  · rw [length_invB, hlen]
  · rw [getD_invB _ _ _ _ (by omega), hlast, Nat.sub_self]
    rfl
  · rw [hlen] at hj
    rw [hFc, getD_fcOf]
    split_ifs with h1 h2
    · have h3 := hkd j h1
      have h4 : kd * j + kd ≤ kd * n := by
        have := Nat.mul_le_mul_left kd (show j + 1 ≤ n by omega)
        rw [Nat.mul_succ] at this; exact this
      omega
    · subst h2; simp only [List.length_singleton]; omega
    · omega
  · rw [hlen] at hj
    rw [hFc, getD_fcOf]
    split_ifs with h1 h2
    · exact (hkd j h1).trans (Nat.le_succ _)
    · simp
    · simp
  · refine Bool.eq_false_iff.2 fun h0 ↦ ?_
    exact hD (by rw [← hPD]; exact (CPoly.isZero_iff _).1 h0)
  · have h0 : CPoly.toPoly P.R0 ≠ 0 := by
      simp only [CurveProb.R0, CPoly.toPoly_trim, CPoly.toPoly_mul, hFc, hPn, hPk, hPD]
      exact mul_ne_zero hdisc hD
    refine Nat.pos_of_ne_zero fun h ↦ h0 ?_
    exact (CPoly.trim_eq_nil_iff P.R0).1 (List.length_eq_zero_iff.1 h)
  · refine Nat.pos_of_ne_zero fun h ↦ hD ?_
    rw [← hPD]
    exact (CPoly.trim_eq_nil_iff P.D).1 (List.length_eq_zero_iff.1 h)
  · have hle := le_DA P j hj
    rw [hPk] at hle
    have hj' : j < (cvB cv e.2).length := by rw [hPA, List.length_map] at hj; exact hj
    rw [hPA, List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map] at hle ⊢
    have : (CPoly.trim ((cvB cv e.2)[j]'hj')).length ≤ degT (CPoly.trim ((cvB cv e.2)[j]'hj')) + 1 := by
      rw [degT, CPoly.trim_trim]; omega
    omega

/-- **The discriminant is nonzero** for a curve that some `CurveData` in characteristic `0`
reads as `(toB Fc).map ψ`. -/
theorem discRC_ne_zero_of_curve {C L : Type*} [Field C] [Field L] [Algebra C L] [CharZero C]
    (S : CurveData C L) (ψ : F →+* C) (Fc : BPoly F) (n k : ℕ) (hl : Fc.length = n + 1)
    (hlead : Fc.getD n [] = [1]) (hk : ∀ j < Fc.length, (Fc.getD j []).length ≤ k + 1)
    (hSF : S.F = (toB Fc).map (mapRingHom ψ)) : CPoly.toPoly (discRC Fc n k) ≠ 0 := by
  have : CharZero F := ψ.charZero
  obtain ⟨hmon, hn, hk'⟩ := shape_monic Fc n k hl hlead hk
  intro h0
  apply S.discR_ne_zero
  have hdeg : S.F.natDegree = n := by rw [hSF, hmon.natDegree_map, hn]
  rw [CurveData.discR, hdeg, hSF, Polynomial.derivative_map, resultant_map_map,
    ← toPoly_discRC Fc n k hmon hn hk', h0, map_zero]

end Shape

end VerifiedRisch.R2
