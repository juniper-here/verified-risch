import VerifiedRisch.ExtKData
import VerifiedRisch.ExtLoop

/-!
# The field-extension loop halts

Fix an embedding `ι0` of `K = ℚ[θ]/(f)` into `ℚ̄`. Every field of the loop embeds into `ℚ̄`
compatibly with `ι0` and with the previous field (`exists_ext`), so the polynomials the loop meets
have their roots in one finite set `Ω` (`err_bound_bc`). Each round adds to the image of the field
a new element of `Ω`: a root of the adjoined polynomial, which has no root in the old field. So
the loop answers within `|Ω| + 1` rounds.

* `exists_ext`: an embedding into `ℚ̄` extends along a field extension;
* `extLoop_isSome`, `extStart_spec`;
* **`extRun_halts`**: for some fuel, the loop answers.
-/

open Polynomial

namespace Puis

open CPoly Sup NFC Curves

set_option linter.unusedSectionVars false

lemma isAlgebraic_NF (M : CPoly ℚ) [Fact (Irreducible (toPoly M))] (x : NF M) :
    IsAlgebraic ℚ x := by
  have hM : toPoly M ≠ 0 := (Fact.out : Irreducible (toPoly M)).ne_zero
  have : Module.Finite ℚ (AdjoinRoot (toPoly M)) := (AdjoinRoot.powerBasis hM).finite
  have h1 : IsAlgebraic ℚ (toARHom M x) := IsAlgebraic.of_finite ℚ _
  exact (isAlgebraic_algHom_iff (toARHom M).toRatAlgHom (toAR_injective M)).mp h1

/-- **Embeddings into an algebraically closed field extend.** -/
theorem exists_ext {K : Type*} [Field K] [IsAlgClosed K] {f M : CPoly ℚ}
    [Fact (Irreducible (toPoly f))] [Fact (Irreducible (toPoly M))] (e : NF f →+* NF M)
    (ψ : NF f →+* K) : ∃ ψ' : NF M →+* K, ψ'.comp e = ψ := by
  let _ : Algebra (NF f) (NF M) := e.toAlgebra
  let _ : Algebra (NF f) K := ψ.toAlgebra
  have : IsScalarTower ℚ (NF f) (NF M) := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic (NF f) (NF M) := ⟨fun x ↦ (isAlgebraic_NF M x).tower_top (NF f)⟩
  refine ⟨(IsAlgClosed.lift : NF M →ₐ[NF f] K).toRingHom, ?_⟩
  ext x
  exact (IsAlgClosed.lift : NF M →ₐ[NF f] K).commutes x

lemma exists_emb {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] (M : CPoly ℚ)
    [Fact (Irreducible (toPoly M))] : Nonempty (NF M →+* K) := by
  have : Algebra.IsAlgebraic ℚ (NF M) := ⟨isAlgebraic_NF M⟩
  exact ⟨(IsAlgClosed.lift : NF M →ₐ[ℚ] K).toRingHom⟩

/-- A larger share of a finite set. -/
lemma ncard_grow {K : Type*} {Ω A B : Set K} (hfin : Ω.Finite) (hAB : A ⊆ B) {w : K}
    (hwΩ : w ∈ Ω) (hwB : w ∈ B) (hwA : w ∉ A) : (Ω ∩ A).ncard < (Ω ∩ B).ncard :=
  Set.ncard_lt_ncard ⟨Set.inter_subset_inter_right _ hAB, fun h ↦ hwA (h ⟨hwΩ, hwB⟩).2⟩
    (hfin.subset Set.inter_subset_left)

section Halt

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

local notation "QB" => AlgebraicClosure ℚ

lemma ringHom_aeval {A B : Type*} [Field A] [Field B] [CharZero A] [CharZero B] (e : A →+* B)
    (p : ℚ[X]) (x : A) : e (aeval x p) = aeval (e x) p :=
  (Polynomial.aeval_algHom_apply e.toRatAlgHom x p).symm

/-- **The loop answers** once its fuel exceeds the part of `Ω` outside the current field. -/
theorem extLoop_isSome (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) (ι0 : NF f →+* QB) :
    ∃ m, ∀ fuel, m ≤ fuel → ∀ (M : CPoly ℚ) (hM : Kron.irredQ M = true) (r : NF M),
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      ∀ (hr : aeval r (toPoly f) = 0) (ψ : NF M →+* QB), ψ.comp (CurveNF.embC f M hr) = ι0 →
        (extLoop f P0 hS fuel M hM r).isSome := by
  classical
  obtain ⟨Ω, hfin, hΩ⟩ := err_bound_bc P0 hS ι0
  have key : ∀ fuel (M : CPoly ℚ) (hM : Kron.irredQ M = true) (r : NF M),
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      ∀ (hr : aeval r (toPoly f) = 0) (ψ : NF M →+* QB), ψ.comp (CurveNF.embC f M hr) = ι0 →
        Ω.ncard < (Ω ∩ Set.range ψ).ncard + fuel → (extLoop f P0 hS fuel M hM r).isSome := by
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
      unfold extLoop
      simp only [hr', ↓reduceDIte]
      split
      · rfl
      rename_i g hc
      obtain ⟨hg0, hnone, hroots⟩ := hΩ _ ψ hcomp (rmNF M) (rmNF_spec M) (rmNF_good M) [] dfltCert g hc
      have hs : ∀ Q rs, rootsIn M Q = some rs → ∀ x ∈ rs, (toPoly Q).eval x = 0 :=
        fun Q rs h ↦ rootsIn_sound M Q h
      have hcm := rootsIn_complete M
      have hns : (toPoly g).roots.card ≠ (toPoly g).natDegree := fun h ↦ by
        have := rmNF_some M g hg0 h; rw [hnone] at this; simp at this
      set h := remK (rootsIn M) g with hh
      have hsq : Squarefree (toPoly h) := remK_squarefree _ hs hcm g hg0
      have hpos : 0 < (toPoly h).natDegree := remK_pos _ hs hcm g hg0 hns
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
        exact remK_no_root _ hs hcm g hg0 b hα
      have hroot : ((toPoly h).map ψ).eval (ψ' α) = 0 := by
        rw [eval_map, ← hψ', ← hom_eval₂, ← eval_map, hα, map_zero]
      have hΩw : ψ' α ∈ Ω := hroots _ (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
        (Polynomial.map_dvd ψ (remK_dvd _ hs hcm g hg0)) hroot)
      have hgrow := ncard_grow hfin hsub hΩw ⟨α, rfl⟩ hnew
      exact ih M' hM' r' hr'' ψ' hcomp' (by omega)
  exact ⟨Ω.ncard + 1, fun fuel hm M hM r hr ψ hc ↦ key fuel M hM r hr ψ hc (by omega)⟩

/-- **The first field contains a root of `f`.** -/
theorem extStart_spec : ∃ s, extStart f = some s ∧
    haveI : Fact (Irreducible (toPoly s.1)) := ⟨Kron.irredQ_sound _ s.2.1⟩
    aeval s.2.2 (toPoly f) = 0 := by
  have hirr : Irreducible (toPoly f) := Fact.out
  unfold extStart
  split_ifs with hf
  · exact ⟨_, rfl, CurveNF.aeval_gen_self f⟩
  have hsq := squarefree_liftK f ([0, 1] : CPoly ℚ)
  have hpos : 0 < (toPoly (EllQuad.liftK (K := NF [0, 1]) f)).natDegree := by
    rw [EllQuad.toPoly_liftK, natDegree_map]; exact hirr.natDegree_pos
  obtain ⟨M, hM, hext, θ', hθ', α', hα'⟩ := extStep_spec [0, 1] _ hsq hpos
  rw [hext]
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  obtain ⟨rs, hrs, hc⟩ := rootsIn_complete M _ (squarefree_liftK f M)
  have hα : (toPoly (EllQuad.liftK (K := NF M) f)).eval α' = 0 := by
    rw [EllQuad.toPoly_liftK, ← RingHom.ext_rat ((emb [0, 1] M hθ').comp (algebraMap ℚ _))
      (algebraMap ℚ (NF M)), ← Polynomial.map_map, ← EllQuad.toPoly_liftK]
    exact hα'
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs (List.ne_nil_of_mem (hc α' hα))
  rcases e : rs with _ | ⟨r0, rs'⟩
  · simp [e] at hr
  refine ⟨⟨M, hM, r0⟩, by simp [hrs, e], ?_⟩
  have := rootsIn_sound M _ hrs r0 (by simp [e])
  rwa [EllQuad.toPoly_liftK, eval_map_algebraMap] at this

/-- **The loop halts**: for some fuel it answers. -/
theorem extRun_halts (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true) :
    ∃ fuel, (extRun f P0 hS fuel).isSome := by
  obtain ⟨⟨M, hM, r⟩, hs, hr⟩ := extStart_spec f
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  obtain ⟨ψ0⟩ := exists_emb (K := QB) M
  obtain ⟨m, hm⟩ := extLoop_isSome f P0 hS (ψ0.comp (CurveNF.embC f M hr))
  refine ⟨m, ?_⟩
  unfold extRun
  rw [hs, Option.bind_some]
  exact hm m le_rfl M hM r hr ψ0 rfl

end Halt

end Puis
