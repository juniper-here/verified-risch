import VerifiedRisch.ExtZeta

/-!
# The field-extension loop with roots of unity

`extLoopN` is `extLoop` with one more requirement on the field: it contains a primitive `N`-th root
of unity, `N` the least common multiple of the ramification indices of the branch data found
there. When it does not, the loop adjoins a root of `cycFac N` (`ExtZeta`) and carries the root `r`
of `f` into the new field, as `extLoop` does for a polynomial that does not split.

**`extLoopN_valid`**: an answer is valid branch data over a field with a primitive `N`-th root of
unity, `N > 0` a common multiple of the ramification indices of the points.
-/

open Polynomial

namespace Puis

open CPoly Sup NFC Curves

set_option linter.unusedSectionVars false

/-- The least common multiple of the ramification indices of the points. -/
def nLcm {F : Type*} (pts : List (F × BranchCert F)) : ℕ :=
  pts.foldl (fun a ac ↦ Nat.lcm a ac.2.N) 1

lemma dvd_foldl_lcm {F : Type*} (pts : List (F × BranchCert F)) :
    ∀ a : ℕ, a ∣ pts.foldl (fun a ac ↦ Nat.lcm a ac.2.N) a ∧
      ∀ ac ∈ pts, ac.2.N ∣ pts.foldl (fun a ac ↦ Nat.lcm a ac.2.N) a := by
  induction pts with
  | nil => intro a; exact ⟨dvd_rfl, by simp⟩
  | cons b l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (Nat.lcm a b.2.N)
    refine ⟨(Nat.dvd_lcm_left _ _).trans h1, ?_⟩
    intro ac hac
    rcases List.mem_cons.mp hac with rfl | hac
    · exact (Nat.dvd_lcm_right _ _).trans h1
    · exact h2 ac hac

lemma dvd_nLcm {F : Type*} {pts : List (F × BranchCert F)} {ac : F × BranchCert F}
    (h : ac ∈ pts) : ac.2.N ∣ nLcm pts := (dvd_foldl_lcm pts 1).2 ac h

lemma nLcm_dvd {F : Type*} {pts : List (F × BranchCert F)} {L : ℕ}
    (h : ∀ ac ∈ pts, ac.2.N ∣ L) : nLcm pts ∣ L := by
  have key : ∀ (pts : List (F × BranchCert F)) (a : ℕ), a ∣ L → (∀ ac ∈ pts, ac.2.N ∣ L) →
      pts.foldl (fun a ac ↦ Nat.lcm a ac.2.N) a ∣ L := by
    intro pts
    induction pts with
    | nil => intro a ha _; exact ha
    | cons b l ih =>
      intro a ha hb
      exact ih _ (Nat.lcm_dvd ha (hb b (List.mem_cons_self ..)))
        (fun ac hac ↦ hb ac (List.mem_cons_of_mem _ hac))
  exact key pts 1 (one_dvd _) h

section Loop

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- The answer: a field `ℚ[γ]/(M)`, a root of `f` in it, branch data, and a root of unity. -/
abbrev ExtAnsN := Σ M : CPoly ℚ, Σ' _ : Kron.irredQ M = true,
  NF M × List (NF M × BranchCert (NF M)) × BranchCert (NF M) × NF M

/-- **The loop with roots of unity** (fuel first). -/
def extLoopN (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) :
    ℕ → (M : CPoly ℚ) → Kron.irredQ M = true → NF M → Option ExtAnsN
  | 0, _, _, _ => none
  | fuel + 1, M, hM, r =>
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    if hr : EllQuad.evalQK f r = 0 then
      match certsOf (rmNF M) (P0.baseChange (CurveNF.embC f M (r := r)
          (by rwa [EllQuad.evalQK_eq] at hr)) P0.k [] dfltCert)
          (shapeOK_baseChange _ P0 hS _ _) (rmNF_spec M) with
      | .ok (pts, inf) =>
        match cycFac (nLcm pts) with
        | none => none
        | some Q =>
          match (rootsF M (EllQuad.liftK (K := NF M) Q)).getD [] with
          | ζ :: _ => if 0 < nLcm pts then some ⟨M, hM, r, pts, inf, ζ⟩ else none
          | [] =>
            match NFC.extStep M (EllQuad.liftK (K := NF M) Q) with
            | none => none
            | some ⟨M', hM'⟩ =>
              haveI : Fact (Irreducible (toPoly M')) := ⟨Kron.irredQ_sound M' hM'⟩
              match nextRoot M M' (EllQuad.liftK (K := NF M) Q) r with
              | none => none
              | some r' => extLoopN P0 hS fuel M' hM' r'
      | .error g =>
        match NFC.extStep M (remK (rootsF M) g) with
        | none => none
        | some ⟨M', hM'⟩ =>
          haveI : Fact (Irreducible (toPoly M')) := ⟨Kron.irredQ_sound M' hM'⟩
          match nextRoot M M' (remK (rootsF M) g) r with
          | none => none
          | some r' => extLoopN P0 hS fuel M' hM' r'
    else none

/-- **The loop's answer is valid branch data over a field with the roots of unity.** -/
theorem extLoopN_valid (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) :
    ∀ (fuel : ℕ) (M : CPoly ℚ) (hM : Kron.irredQ M = true) (r : NF M) (a : ExtAnsN),
      extLoopN f P0 hS fuel M hM r = some a →
      haveI : Fact (Irreducible (toPoly a.1)) := ⟨Kron.irredQ_sound _ a.2.1⟩
      ∃ hr : aeval a.2.2.1 (toPoly f) = 0,
        (P0.baseChange (CurveNF.embC f a.1 hr) P0.k a.2.2.2.1 a.2.2.2.2.1).valid = true ∧
        0 < nLcm a.2.2.2.1 ∧ IsPrimitiveRoot a.2.2.2.2.2 (nLcm a.2.2.2.1)
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, M, hM, r, a, h => by
    have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    unfold extLoopN at h
    split_ifs at h with hr
    split at h
    · rename_i pts inf hc
      split at h
      · cases h
      · rename_i Q hQ
        split at h
        · rename_i ζ l hl
          split_ifs at h with hpos
          obtain rfl := (Option.some.inj h).symm
          have hv := certsOf_valid (rmNF_spec M) hc
          refine ⟨(by rwa [EllQuad.evalQK_eq] at hr), hv, hpos, ?_⟩
          have hζl : ζ ∈ (rootsF M (EllQuad.liftK (K := NF M) Q)).getD [] := by
            rw [hl]; exact List.mem_cons_self
          rcases e : rootsF M (EllQuad.liftK (K := NF M) Q) with _ | rs
          · rw [e] at hζl; simp at hζl
          · rw [e, Option.getD_some] at hζl
            have := rootsF_sound M _ e ζ hζl
            rw [EllQuad.toPoly_liftK, eval_map_algebraMap] at this
            exact isPrimitiveRoot_of_cycFac hpos hQ ζ this
        · split at h
          · cases h
          · split at h
            · cases h
            · exact extLoopN_valid P0 hS fuel _ _ _ a h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact extLoopN_valid P0 hS fuel _ _ _ a h

/-- **The ramification lcm is bounded**: for every answer, `nLcm` divides `lcm(1, …, n)`, `n` the
degree of the curve (the branch search tries only such ramification indices). -/
theorem extLoopN_nLcm_dvd (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) :
    ∀ (fuel : ℕ) (M : CPoly ℚ) (hM : Kron.irredQ M = true) (r : NF M) (a : ExtAnsN),
      extLoopN f P0 hS fuel M hM r = some a →
      nLcm a.2.2.2.1 ∣ VerifiedRisch.R2.lcmUpTo P0.n
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, M, hM, r, a, h => by
    have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    unfold extLoopN at h
    split_ifs at h with hr
    split at h
    · rename_i pts inf hc
      split at h
      · cases h
      · rename_i Q hQ
        split at h
        · rename_i ζ l hl
          split_ifs at h with hpos
          obtain rfl := (Option.some.inj h).symm
          exact nLcm_dvd (certsOf_N_dvd (rmNF_spec M) hc).1
        · split at h
          · cases h
          · split at h
            · cases h
            · exact extLoopN_nLcm_dvd P0 hS fuel _ _ _ a h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact extLoopN_nLcm_dvd P0 hS fuel _ _ _ a h

end Loop

end Puis
