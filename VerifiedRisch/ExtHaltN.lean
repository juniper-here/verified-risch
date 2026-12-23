import VerifiedRisch.ExtHalt
import VerifiedRisch.ExtLoopN

/-!
# The loop with roots of unity halts (N5)

The argument of `ExtHalt` with one more finite set. Every field of `extLoopN` embeds into `ℚ̄`
compatibly with the previous one, and each round adds to the image of the field a new element of

  `Ω' = Ω ∪ {z | z ^ L = 1}`,   `L = lcm(1, …, n)`,

where `Ω` is `err_bound_bc`'s finite set: either a root of a polynomial that `certsOf` reported
(as in `extLoop`), or a primitive `nLcm pts`-th root of unity, which is an `L`-th root of unity
because `nLcm pts ∣ L` (`certsOf_N_dvd`, the N5 search change). So the loop answers within
`|Ω'| + 1` rounds.

* `nLcm_pos_of_dvd`: `nLcm pts > 0` when every `N` divides a positive number;
* `extLoopN_isSome`: the loop answers once its fuel exceeds the part of `Ω'` outside the field;
* `extRunN`, **`extRunN_halts`**, `extRunN_valid`; **`extLoopN_halts`**.
-/

open Polynomial

namespace Puis

open CPoly Sup NFC Curves

set_option linter.unusedSectionVars false

lemma nLcm_pos_of_dvd {F : Type*} {pts : List (F × BranchCert F)} {L : ℕ} (hL : 0 < L)
    (h : ∀ ac ∈ pts, ac.2.N ∣ L) : 0 < nLcm pts := by
    have key : ∀ (pts : List (F × BranchCert F)) (a : ℕ), 0 < a → (∀ ac ∈ pts, ac.2.N ∣ L) →
        0 < pts.foldl (fun a ac ↦ Nat.lcm a ac.2.N) a := by
      intro pts
      induction pts with
      | nil => intro a ha _; exact ha
      | cons b l ih =>
        intro a ha hb
        exact ih _ (Nat.lcm_pos ha (Nat.pos_of_dvd_of_pos (hb b (List.mem_cons_self ..)) hL))
          (fun ac hac ↦ hb ac (List.mem_cons_of_mem _ hac))
    exact key pts 1 one_pos h

section Halt

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

local notation "QB" => AlgebraicClosure ℚ

/-- The roots of `cycFac` are `L`-th roots of unity when the order divides `L`. -/
lemma pow_eq_one_of_cycFac {n L : ℕ} (hn : 0 < n) (hnL : n ∣ L) {Q : CPoly ℚ}
    (h : cycFac n = some Q) {K : Type*} [Field K] [CharZero K] (ζ : K)
    (hζ : aeval ζ (toPoly Q) = 0) : ζ ^ L = 1 :=
  ((isPrimitiveRoot_of_cycFac hn h ζ hζ).pow_eq_one_iff_dvd L).mpr hnL

/-- **The loop with roots of unity answers** once its fuel exceeds the part of
`Ω ∪ {z | z ^ lcm(1..n) = 1}` outside the current field. -/
theorem extLoopN_isSome (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) (ι0 : NF f →+* QB) :
    ∃ m, ∀ fuel, m ≤ fuel → ∀ (M : CPoly ℚ) (hM : Kron.irredQ M = true) (r : NF M),
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      ∀ (hr : aeval r (toPoly f) = 0) (ψ : NF M →+* QB), ψ.comp (CurveNF.embC f M hr) = ι0 →
        (extLoopN f P0 hS fuel M hM r).isSome := by
  classical
  obtain ⟨Ω0, hfin0, hΩ⟩ := err_bound_bc P0 hS ι0
  set L := VerifiedRisch.R2.lcmUpTo P0.n with hLdef
  have hL : 0 < L := VerifiedRisch.R2.lcmUpTo_pos _
  set Ω : Set QB := Ω0 ∪ {z | z ^ L = 1} with hΩdef
  have hfin : Ω.Finite := by
    refine hfin0.union ?_
    have hne : ((X : QB[X]) ^ L - 1) ≠ 0 := X_pow_sub_C_ne_zero hL 1
    refine (finite_setOfPred_isRoot hne).subset fun z hz ↦ ?_
    simp only [Set.mem_ofPred_eq] at hz ⊢
    simp [IsRoot, hz]
  have key : ∀ fuel (M : CPoly ℚ) (hM : Kron.irredQ M = true) (r : NF M),
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      ∀ (hr : aeval r (toPoly f) = 0) (ψ : NF M →+* QB), ψ.comp (CurveNF.embC f M hr) = ι0 →
        Ω.ncard < (Ω ∩ Set.range ψ).ncard + fuel → (extLoopN f P0 hS fuel M hM r).isSome := by
    intro fuel
    induction fuel with
    | zero =>
      intro M hM r hr ψ _ hlt
      have := Set.ncard_le_ncard (Set.inter_subset_left (s := Ω) (t := Set.range ψ)) hfin
      omega
    | succ fuel ih =>
      intro M hM r
      have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      intro hr ψ hcomp hlt
      have hr' : EllQuad.evalQK f r = 0 := by rw [EllQuad.evalQK_eq]; exact hr
      have hs : ∀ Q rs, rootsF M Q = some rs → ∀ x ∈ rs, (toPoly Q).eval x = 0 :=
        fun Q rs h ↦ rootsF_sound M Q h
      have hcm := rootsF_complete M
      -- one step: adjoining a root of a squarefree `h` with no root in `NF M`, whose roots (read
      -- in `ℚ̄`) lie in `Ω`, makes progress
      have step : ∀ h : CPoly (NF M), Squarefree (toPoly h) → 0 < (toPoly h).natDegree →
          (∀ b : NF M, (toPoly h).eval b ≠ 0) →
          (∀ z, ((toPoly h).map ψ).IsRoot z → z ∈ Ω) →
          (match NFC.extStep M h with
            | none => none
            | some ⟨M', hM'⟩ =>
              haveI : Fact (Irreducible (toPoly M')) := ⟨Kron.irredQ_sound M' hM'⟩
              match nextRoot M M' h r with
              | none => none
              | some r' => extLoopN f P0 hS fuel M' hM' r').isSome := by
        intro h hsq hpos hno hroots
        obtain ⟨M', hM', hext, hprop⟩ := extStep_spec M h hsq hpos
        rw [hext]
        have : Fact (Irreducible (toPoly M')) := ⟨Kron.irredQ_sound M' hM'⟩
        obtain ⟨θ', hθ', α', hα'⟩ := hprop
        obtain ⟨r', hr'n⟩ := Option.ne_none_iff_exists'.mp (nextRoot_ne_none M M' hsq r hθ' hα')
        simp only [hr'n]
        obtain ⟨θ, hθ, α, hα, hr'eq⟩ := nextRoot_sound M M' hr'n
        have hr'' : aeval r' (toPoly f) = 0 := by rw [hr'eq, ← ringHom_aeval, hr, map_zero]
        obtain ⟨ψ', hψ'⟩ := exists_ext (emb M M' hθ) ψ
        have he : CurveNF.embC f M' hr'' = (emb M M' hθ).comp (CurveNF.embC f M hr) :=
          CurveNF.ringHom_ext_gen f _ _ (by
            rw [RingHom.comp_apply, CurveNF.embC_gen, CurveNF.embC_gen, hr'eq])
        have hcomp' : ψ'.comp (CurveNF.embC f M' hr'') = ι0 := by
          rw [he, ← RingHom.comp_assoc, hψ', hcomp]
        have hsub : Set.range ψ ⊆ Set.range ψ' := by
          rintro _ ⟨b, rfl⟩; exact ⟨emb M M' hθ b, by rw [← RingHom.comp_apply, hψ']⟩
        have hnew : ψ' α ∉ Set.range ψ := by
          rintro ⟨b, hb⟩
          have hb' : emb M M' hθ b = α := ψ'.injective (by rw [← hb, ← RingHom.comp_apply, hψ'])
          rw [← hb', eval_map, eval₂_at_apply, map_eq_zero_iff _ (emb M M' hθ).injective] at hα
          exact hno b hα
        have hroot : ((toPoly h).map ψ).eval (ψ' α) = 0 := by
          rw [eval_map, ← hψ', ← hom_eval₂, ← eval_map, hα, map_zero]
        have hgrow := ncard_grow hfin hsub (hroots _ hroot) ⟨α, rfl⟩ hnew
        exact ih M' hM' r' hr'' ψ' hcomp' (by omega)
      unfold extLoopN
      simp only [hr', ↓reduceDIte]
      split
      · -- branch data found: roots of unity
        rename_i pts inf hc
        have hNd := (certsOf_N_dvd (rmNF_spec M) hc).1
        have hpos : 0 < nLcm pts := nLcm_pos_of_dvd hL hNd
        have hdvd : nLcm pts ∣ L := nLcm_dvd hNd
        obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp (cycFac_isSome hpos)
        rw [hQ]
        simp only
        have hQi := (cycFac_spec hpos hQ).1
        have : Fact (Irreducible (toPoly Q)) := ⟨Kron.irredQ_sound Q hQi⟩
        obtain ⟨rs, hrs, hrsc⟩ := rootsF_complete M _ (squarefree_liftK Q M)
        rw [hrs, Option.getD_some]
        rcases rs with _ | ⟨ζ, rs'⟩
        · simp only
          apply step
          · exact squarefree_liftK Q M
          · rw [EllQuad.toPoly_liftK, natDegree_map]
            exact (Fact.out : Irreducible (toPoly Q)).natDegree_pos
          · intro b hb; exact List.not_mem_nil (hrsc b hb)
          · intro z hz
            right
            simp only [Set.mem_ofPred_eq]
            refine pow_eq_one_of_cycFac hpos hdvd hQ z ?_
            rw [IsRoot, EllQuad.toPoly_liftK, Polynomial.map_map,
              RingHom.ext_rat (ψ.comp (algebraMap ℚ (NF M))) (algebraMap ℚ QB),
              eval_map_algebraMap] at hz
            exact hz
        · simp [hpos]
      · -- a polynomial did not split
        rename_i g hc
        obtain ⟨hg0, hnone, hroots⟩ :=
          hΩ _ ψ hcomp (rmNF M) (rmNF_spec M) (rmNF_good M) [] dfltCert g hc
        have hns : (toPoly g).roots.card ≠ (toPoly g).natDegree := fun h ↦ by
          have := rmNF_some M g hg0 h; rw [hnone] at this; simp at this
        apply step
        · exact remK_squarefree _ hs hcm g hg0
        · exact remK_pos _ hs hcm g hg0 hns
        · exact remK_no_root _ hs hcm g hg0
        · intro z hz
          left
          exact hroots _ (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
            (Polynomial.map_dvd ψ (remK_dvd _ hs hcm g hg0)) hz)
  exact ⟨Ω.ncard + 1, fun fuel hm M hM r hr ψ hc ↦ key fuel M hM r hr ψ hc (by omega)⟩

/-- **The loop with roots of unity halts** from any field that contains a root of `f`. -/
theorem extLoopN_halts (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) (M : CPoly ℚ)
    (hM : Kron.irredQ M = true) (r : NF M)
    (hr : haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      aeval r (toPoly f) = 0) :
    ∃ fuel, (extLoopN f P0 hS fuel M hM r).isSome := by
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  obtain ⟨ψ0⟩ := exists_emb (K := QB) M
  obtain ⟨m, hm⟩ := extLoopN_isSome f P0 hS (ψ0.comp (CurveNF.embC f M hr))
  exact ⟨m, hm m le_rfl M hM r hr ψ0 rfl⟩

/-- The loop with roots of unity from the first field. -/
def extRunN (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) (fuel : ℕ) : Option ExtAnsN :=
  (extStart f).bind fun s ↦ extLoopN f P0 hS fuel s.1 s.2.1 s.2.2

/-- **The run with roots of unity halts.** -/
theorem extRunN_halts (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) :
    ∃ fuel, (extRunN f P0 hS fuel).isSome := by
  obtain ⟨⟨M, hM, r⟩, hs, hr⟩ := extStart_spec f
  obtain ⟨fuel, h⟩ := extLoopN_halts f P0 hS M hM r hr
  refine ⟨fuel, ?_⟩
  unfold extRunN
  rw [hs, Option.bind_some]
  exact h

/-- The run's answer is valid branch data over a field with a primitive `nLcm`-th root of unity,
and `nLcm` divides `lcm(1, …, n)`. -/
theorem extRunN_valid (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) {fuel : ℕ} {a : ExtAnsN}
    (h : extRunN f P0 hS fuel = some a) :
    haveI : Fact (Irreducible (toPoly a.1)) := ⟨Kron.irredQ_sound _ a.2.1⟩
    (∃ hr : aeval a.2.2.1 (toPoly f) = 0,
      (P0.baseChange (CurveNF.embC f a.1 hr) P0.k a.2.2.2.1 a.2.2.2.2.1).valid = true ∧
      0 < nLcm a.2.2.2.1 ∧ IsPrimitiveRoot a.2.2.2.2.2 (nLcm a.2.2.2.1)) ∧
    nLcm a.2.2.2.1 ∣ VerifiedRisch.R2.lcmUpTo P0.n := by
  obtain ⟨s, -, hs⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨extLoopN_valid f P0 hS _ _ _ _ a hs, extLoopN_nLcm_dvd f P0 hS _ _ _ _ a hs⟩

end Halt

end Puis
