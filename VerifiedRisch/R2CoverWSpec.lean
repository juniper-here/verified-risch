import VerifiedRisch.R2CoverResCl

/-!
# The weighted codes `wJs` meet the hypotheses of `covers_g0_weighted`

**`wJs_spec`**: for the integral closure `Ō` with its computed basis, `wJs` lists one entry for each place over `e` and
then each place at infinity, enumerated by `pl`; the first place at infinity is `s₀` (one exists, `exists_prime_X`); the
degrees `dg` and the residue bases of `codesOverP_spec` give `PlcResD` (`val_span_of_B`, `val_indep_of_B`); and each
entry codes `wRel i = deg(s₀) Pᵢ − deg(Pᵢ) s₀`, at the finite places (`hIv`) and at infinity (`hJv`), by `divCode_iter`.
A prime over `e` contains one of the distinct factors `dedupP (fac e)` (`exists_dedupP_mem`).
-/

open Polynomial IsDedekindDomain WithZero

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech Round2

section Spec

variable (T : CodeField) {L : Type} [Field L] [Differential L] [Algebra T.K[X] L] [Algebra T.K L]
  [DifferentialAlgebra T.K L]
  [FaithfulSMul T.K[X] L] [NoZeroSMulDivisors T.K[X] L] [IsScalarTower T.K T.K[X] L]
  [Algebra (RatFunc T.K) L] [IsScalarTower T.K[X] (RatFunc T.K) L] [FiniteDimensional (RatFunc T.K) L]
  [IsDedekindDomain (integralClosure T.K[X] L)] [IsFractionRing (integralClosure T.K[X] L) L]
  [IsDedekindDomain (integralClosure T.K[X] (AtInf L))]
  [IsFractionRing (integralClosure T.K[X] (AtInf L)) (AtInf L)]
  [Module.Finite T.K[X] (integralClosure T.K[X] (AtInf L))] {θ : L} {k : ℕ} {fs : Row T.α}

local notation "tp" => GPoly.toPoly T.M
local notation "Bc" => integralClosure T.K[X] L
local notation "BI" => integralClosure T.K[X] (AtInf L)

attribute [local instance] algKL towerKL

open scoped Classical in
lemma finPart_wRel_inl {e : GPoly T.α} {p : ℕ} (pl : Fin p ≃ Plc T.K L (tp e)) (dg : Plc T.K L (tp e) → ℕ)
    {s0 : Plc T.K L (tp e)} (hs0 : s0.isRight) {i : ℕ} (hi : i < p) {v : PlcF T.K L (tp e)}
    (hv : pl ⟨i, hi⟩ = .inl v) :
    finPart (wRel pl dg s0 i) = (dg s0) • fun w ↦ if w = v.1 then (1 : ℤ) else 0 := by
  funext w
  rw [wRel_of_lt pl dg s0 hi, hv]
  by_cases hw : algebraMap T.K[X] Bc (tp e) ∈ w.asIdeal
  · simp only [finPart, dif_pos hw, Pi.smul_apply, smul_eq_mul, Sum.inl.injEq]
    have : ¬ (Sum.inl ⟨w, hw⟩ : Plc T.K L (tp e)) = s0 := fun h ↦ by rw [← h] at hs0; simp at hs0
    by_cases h : w = v.1
    · subst h; simp [this]
    · rw [if_neg fun h' ↦ h (congrArg Subtype.val h'), if_neg h, if_neg this]; ring
  · simp only [finPart, dif_neg hw, Pi.smul_apply, smul_eq_mul]
    rw [if_neg]; · ring
    rintro rfl; exact hw v.2

open scoped Classical in
lemma finPart_wRel_inr {e : GPoly T.α} {p : ℕ} (pl : Fin p ≃ Plc T.K L (tp e)) (dg : Plc T.K L (tp e) → ℕ)
    {s0 : Plc T.K L (tp e)} (hs0 : s0.isRight) {i : ℕ} (hi : i < p) (hv : (pl ⟨i, hi⟩).isRight) :
    finPart (wRel pl dg s0 i) = 0 := by
  funext w
  rw [wRel_of_lt pl dg s0 hi]
  simp only [finPart, Pi.zero_apply]
  split_ifs with h1 h2 h3 h3 <;> first | rfl | (rw [← h2] at hv; simp at hv) | (rw [← h3] at hs0; simp at hs0)

open scoped Classical in
lemma rInf_wRel_inl {e : GPoly T.α} {p : ℕ} (pl : Fin p ≃ Plc T.K L (tp e)) (dg : Plc T.K L (tp e) → ℕ) (s0 : PlcI T.K L)
    {i : ℕ} (hi : i < p) {v : PlcF T.K L (tp e)} (hv : pl ⟨i, hi⟩ = .inl v) :
    rInf (wRel pl dg (.inr s0) i) = 0 - (dg (pl ⟨i, hi⟩)) • fun w ↦ if w = s0.1 then (1 : ℤ) else 0 := by
  funext w
  rw [wRel_of_lt pl dg _ hi, hv]
  by_cases hw : AtZ w
  · simp only [rInf, dif_pos hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, reduceCtorEq, if_false, Sum.inr.injEq,
      Pi.zero_apply]
    by_cases h : w = s0.1
    · subst h; simp
    · rw [if_neg fun h' ↦ h (congrArg Subtype.val h'), if_neg h]; ring
  · simp only [rInf, dif_neg hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [if_neg]; · ring
    rintro rfl; exact hw s0.2

open scoped Classical in
lemma rInf_wRel_inr {e : GPoly T.α} {p : ℕ} (pl : Fin p ≃ Plc T.K L (tp e)) (dg : Plc T.K L (tp e) → ℕ) (s0 : PlcI T.K L)
    {i : ℕ} (hi : i < p) {v : PlcI T.K L} (hv : pl ⟨i, hi⟩ = .inr v) :
    rInf (wRel pl dg (.inr s0) i) = (0 + (dg (.inr s0)) • fun w ↦ if w = v.1 then (1 : ℤ) else 0) -
      (dg (pl ⟨i, hi⟩)) • fun w ↦ if w = s0.1 then (1 : ℤ) else 0 := by
  funext w
  rw [wRel_of_lt pl dg _ hi, hv]
  by_cases hw : AtZ w
  · simp only [rInf, dif_pos hw, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.inr.injEq,
      Pi.zero_apply, zero_add]
    have e1 : ((⟨w, hw⟩ : PlcI T.K L) = v) ↔ w = v.1 := ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext h⟩
    have e2 : ((⟨w, hw⟩ : PlcI T.K L) = s0) ↔ w = s0.1 := ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext h⟩
    simp only [e1, e2, nsmul_eq_mul]
  · simp only [rInf, dif_neg hw, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add]
    rw [if_neg, if_neg]; · ring
    · rintro rfl; exact hw s0.2
    · rintro rfl; exact hw v.2


omit [Differential L] [DifferentialAlgebra T.K L] [FiniteDimensional (RatFunc T.K) L] [IsDedekindDomain (integralClosure T.K[X] (AtInf L))]
  [IsFractionRing (integralClosure T.K[X] (AtInf L)) (AtInf L)] [Module.Finite T.K[X] (integralClosure T.K[X] (AtInf L))] in
/-- **Residue bases of `B / v` give `ResD` at the finite places.** -/
lemma resB_fin {v : HeightOneSpectrum Bc} {d : ℕ} (rB : Fin d → Bc)
    (hsp : ∀ x : Bc, ∃ c : Fin d → T.K, x - ∑ l, algebraMap T.K[X] Bc (C (c l)) * rB l ∈ v.asIdeal)
    (hind : ∀ c : Fin d → T.K, ∑ l, algebraMap T.K[X] Bc (C (c l)) * rB l ∈ v.asIdeal → c = 0) :
    (∀ x : L, v.valuation L x ≤ 1 → ∃ c : Fin d → T.K, v.valuation L (x - ∑ j, c j • (rB j : L)) < 1) ∧
      ∀ c : Fin d → T.K, v.valuation L (∑ j, c j • (rB j : L)) < 1 → c = 0 := by
  have hconv : ∀ c : Fin d → T.K, algebraMap Bc L (∑ j, ((algebraMap T.K[X] Bc).comp C) (c j) * rB j) =
      ∑ j, c j • (rB j : L) := fun c ↦ by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply T.K T.K[X] L]; rfl
  refine ⟨fun x hx ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨c, hc⟩ := val_span_of_B ((algebraMap T.K[X] Bc).comp C) v rB hsp hx
    exact ⟨c, by rwa [← hconv]⟩
  · exact val_indep_of_B ((algebraMap T.K[X] Bc).comp C) v rB hind c (by rwa [hconv])

open scoped Classical in
/-- **The codes `wJs` meet the hypotheses of `covers_g0_weighted`.** -/
theorem wJs_spec (S : Setup T.M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc T.K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (e : GPoly T.α) (he : tp e ≠ 0) {oW : Ord T.α} (G : Good T.M k oW)
    (Ob : Subalgebra T.K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf T.M θ k oW)
    (hOb : ∀ x, x ∈ Ob ↔ IsIntegral T.K[X] x) {fac : GPoly T.α → List (GPoly T.α)} (hfac : FacCl T.M fac) :
    (∀ J ∈ wJs T.O (k + 1) fac fs oW e, RelCodeOk T k J) ∧
    ∃ (dg : Plc T.K L (tp e) → ℕ) (r : (s : Plc T.K L (tp e)) → Fin (dg s) → L)
      (pl : Fin (wJs T.O (k + 1) fac fs oW e).length ≃ Plc T.K L (tp e)) (s0 : Plc T.K L (tp e)),
      PlcResD T.K L (tp e) dg r ∧
      (∀ i (hi : i < (wJs T.O (k + 1) fac fs oW e).length), ∀ x,
        x ∈ fracI T.M S G Ob hO (wJs T.O (k + 1) fac fs oW e)[i].1 ↔
        ∀ v : HeightOneSpectrum (integralClosure T.K[X] L), v.valuation L x ≤ exp (-finPart (wRel pl dg s0 i) v)) ∧
      ∀ i (hi : i < (wJs T.O (k + 1) fac fs oW e).length), ∀ c : Fin (k + 1) → RatFunc T.K,
        InfBound (wRel pl dg s0 i)
          (∑ j, algebraMap (RatFunc T.K) L (c j) *
            vInf (M := T.M) (θ := θ) (k := k) (fs := fs) (wJs T.O (k + 1) fac fs oW e)[i].2 j) ↔
          ∀ j, c j ∈ infRing T.K (RatFunc T.K) := by
  have : NzUnit T.K L := nzUnit_field
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap T.K L).injective
  have : CharZero (AtInf L) := inferInstanceAs (CharZero L)
  obtain rfl : Ob = integralClosure T.K[X] L :=
    Subalgebra.ext fun x ↦ (hOb x).trans (mem_integralClosure_iff T.K[X] L).symm
  have hO' : ∀ x, x ∈ integralClosure T.K[X] L ↔ x ∈ ordOf T.M θ k oW := hO
  -- the places over `e`
  set qs := ResF.dedupP T.O (fac e)
  obtain ⟨φF, hφF⟩ := codesOverP_spec S G hO' hfac qs
    (fun q hq ↦ ⟨hfac.monic e q (ResF.dedupP_subset _ q hq), hfac.irr e q (ResF.dedupP_subset _ q hq)⟩)
    (ResF.dedupP_pairwise T.M _) (fun v ↦ algebraMap T.K[X] Bc (tp e) ∈ v.asIdeal)
    (fun v ↦ ⟨fun hv ↦ exists_dedupP_mem hfac he v hv, fun ⟨q, hq, hqv⟩ ↦ by
      obtain ⟨c, hc⟩ := hfac.dvd e q (ResF.dedupP_subset _ q hq)
      rw [hc, map_mul]; exact v.asIdeal.mul_mem_right _ hqv⟩)
  generalize hFLd : codesOverP T.O (k + 1) fac fs oW qs = FL at φF hφF
  have hFL : finW T.O (k + 1) fac fs oW e = FL := hFLd
  -- the places at infinity
  set S' := setupInf T.M (RatFunc T.K) S
  obtain ⟨oB, hoB, GB, hOB⟩ := intBasisT_spec (AtInf (RatFunc T.K)) S' (span_inf T.M (RatFunc T.K) S hsp)
  have hoB' : oBInf T.O (k + 1) fs = oB := by rw [oBInf, hoB]; rfl
  have hOI : ∀ x, x ∈ BI ↔ x ∈ ordOf T.M (etaInf T.K θ (mC (k + 1) fs)) k oB :=
    fun x ↦ (mem_integralClosure_iff T.K[X] (AtInf L)).trans (hOB x).symm
  have hOBi : ∀ x, x ∈ BI ↔ IsIntegral T.K[X] x := fun x ↦ mem_integralClosure_iff T.K[X] (AtInf L)
  have hX : tp [T.O.zero, T.O.one] = X := by simp [GPoly.toPoly_cons, T.M.sem_zero, T.M.sem_one]
  obtain ⟨φI, hφI⟩ := codesOverP_spec S' GB hOI hfac [[T.O.zero, T.O.one]]
    (fun q hq ↦ by rw [List.mem_singleton.1 hq, hX]; exact ⟨monic_X, irreducible_X⟩)
    (List.pairwise_singleton _ _) AtZ
    (fun v ↦ (atZ_iff v).trans (by simp only [List.mem_singleton, exists_eq_left, hX]))
  generalize hILd : codesOverP T.O (k + 1) fac (infFs T.O (k + 1) fs) oB [[T.O.zero, T.O.one]] = IL at φI hφI
  have hIL : infW T.O (k + 1) fac fs = IL := by rw [infW, hoB', hILd]
  have hn2 : 0 < IL.length := by
    obtain ⟨w, hw⟩ := exists_prime_X S' GB hOI
    exact (φI.symm ⟨w, (atZ_iff w).2 hw⟩).pos
  -- the enumeration
  have hlen : (wJs T.O (k + 1) fac fs oW e).length = FL.length + IL.length := by
    simp [wJs, hFL, hIL]
  let pl : Fin (wJs T.O (k + 1) fac fs oW e).length ≃ Plc T.K L (tp e) :=
    (finCongr hlen).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr φF φI))
  have hpl1 : ∀ i (h : i < FL.length), pl ⟨i, by omega⟩ = .inl (φF ⟨i, h⟩) := fun i h ↦ by
    simp only [pl, Equiv.trans_apply, finCongr_apply, Fin.cast_mk]
    rw [show (⟨i, by omega⟩ : Fin (FL.length + IL.length)) = Fin.castAdd IL.length ⟨i, h⟩ from rfl,
      finSumFinEquiv_symm_apply_castAdd]; rfl
  have hpl2 : ∀ i (h : i < IL.length), pl ⟨FL.length + i, by omega⟩ = .inr (φI ⟨i, h⟩) := fun i h ↦ by
    simp only [pl, Equiv.trans_apply, finCongr_apply, Fin.cast_mk]
    rw [show (⟨FL.length + i, by omega⟩ : Fin (FL.length + IL.length)) = Fin.natAdd FL.length ⟨i, h⟩ from rfl,
      finSumFinEquiv_symm_apply_natAdd]; rfl
  set s0' := φI ⟨0, hn2⟩
  -- degrees and residue bases
  let dg : Plc T.K L (tp e) → ℕ := Sum.elim (fun v ↦ (FL.get (φF.symm v)).2) (fun v ↦ (IL.get (φI.symm v)).2)
  choose rF hrF using fun i ↦ (hφF i).2.2
  choose rI hrI using fun i ↦ (hφI i).2.2
  let r : (s : Plc T.K L (tp e)) → Fin (dg s) → L := fun s ↦ match s with
    | .inl v => fun l ↦ (rF (φF.symm v) l : L)
    | .inr v => fun l ↦ ofInf (rI (φI.symm v) l : AtInf L)
  have hconvI : ∀ {d : ℕ} (rB : Fin d → BI) (c : Fin d → T.K) (y : L),
      algebraMap BI (AtInf L) (∑ j, ((algebraMap T.K[X] BI).comp C) (c j) * rB j) = toInf (∑ j, c j • ofInf (rB j : AtInf L)) ∧
      toInf y - algebraMap BI (AtInf L) (∑ j, ((algebraMap T.K[X] BI).comp C) (c j) * rB j) =
        toInf (y - ∑ j, c j • ofInf (rB j : AtInf L)) := by
    intro d rB c y
    have h1 : algebraMap BI (AtInf L) (∑ j, ((algebraMap T.K[X] BI).comp C) (c j) * rB j) =
        toInf (∑ j, c j • ofInf (rB j : AtInf L)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, algebraMap_atInf, zMap_C,
        Algebra.smul_def, IsScalarTower.algebraMap_apply T.K T.K[X] L]; rfl
    exact ⟨h1, by rw [h1]; rfl⟩
  have hI : ∀ (w : PlcI T.K L) {d : ℕ} (rB : Fin d → BI),
      (∀ x : BI, ∃ c : Fin d → T.K, x - ∑ l, algebraMap T.K[X] BI (C (c l)) * rB l ∈ w.1.asIdeal) →
      (∀ c : Fin d → T.K, ∑ l, algebraMap T.K[X] BI (C (c l)) * rB l ∈ w.1.asIdeal → c = 0) →
      (∀ x : L, plcVal T.K L (tp e) (.inr w) x ≤ 1 → ∃ c : Fin d → T.K,
        plcVal T.K L (tp e) (.inr w) (x - ∑ j, c j • ofInf (rB j : AtInf L)) < 1) ∧
      ∀ c : Fin d → T.K, plcVal T.K L (tp e) (.inr w) (∑ j, c j • ofInf (rB j : AtInf L)) < 1 → c = 0 := by
    intro w d rB h1 h2
    refine ⟨fun x hx ↦ ?_, fun c hc ↦ ?_⟩
    · obtain ⟨c, hc⟩ := val_span_of_B ((algebraMap T.K[X] BI).comp C) w.1 rB h1 (x := toInf x) hx
      exact ⟨c, by rwa [(hconvI rB c x).2] at hc⟩
    · have hc2 : w.1.valuation (AtInf L) (toInf (∑ j, c j • ofInf (rB j : AtInf L))) < 1 := hc
      exact val_indep_of_B (L := AtInf L) ((algebraMap T.K[X] BI).comp C) w.1 rB h2 c
        ((congrArg (w.1.valuation (AtInf L)) (hconvI rB c 0).1).trans_lt hc2)
  have hR : PlcResD T.K L (tp e) dg r := by
    refine ⟨⟨fun s a ha ↦ plcVal_algebraMap T.K L (tp e) s a ha, fun s j ↦ ?_, fun s x hx ↦ ?_, fun s c hc ↦ ?_⟩,
      fun s j ↦ ?_⟩
    · rcases s with v | v
      · exact v.1.valuation_le_one (K := L) _
      · exact v.1.valuation_le_one (K := AtInf L) _
    · rcases s with v | v
      · have h := hrF (φF.symm v)
        rw [Equiv.apply_symm_apply] at h
        exact (resB_fin T _ h.1 h.2).1 x hx
      · have h := hrI (φI.symm v)
        rw [Equiv.apply_symm_apply] at h
        exact (hI _ _ h.1 h.2).1 x hx
    · rcases s with v | v
      · have h := hrF (φF.symm v)
        rw [Equiv.apply_symm_apply] at h
        exact (resB_fin T _ h.1 h.2).2 c hc
      · have h := hrI (φI.symm v)
        rw [Equiv.apply_symm_apply] at h
        exact (hI _ _ h.1 h.2).2 c hc
    · rcases s with v | v
      · exact (mem_integralClosure_iff _ _).1 (rF (φF.symm v) j).2
      · exact intInf_of_isIntegral ((mem_integralClosure_iff _ _).1 (rI (φI.symm v) j).2)
  -- the entries of `wJs`
  set P0 := IL.get ⟨0, hn2⟩ with hP0d
  have hP0 : (infW T.O (k + 1) fac fs).getD 0 (idOne T.O (k + 1), 1) = P0 := by rw [hIL, List.getD_eq_getElem _ _ hn2]; rfl
  set TI := table T.O (k + 1) (infFs T.O (k + 1) fs) oB
  have hJ1 : ∀ i (h : i < FL.length), (wJs T.O (k + 1) fac fs oW e)[i]'(by omega) =
      ((addCode T.O (k + 1) (table T.O (k + 1) fs oW) (FL.get ⟨i, h⟩).1)^[P0.2] (idOne T.O (k + 1)),
        idLat T.O (k + 1) oB ((subCode T.O (k + 1) TI P0.1)^[(FL.get ⟨i, h⟩).2] (idOne T.O (k + 1)))) := by
    intro i h
    simp only [wJs, hP0, hoB']
    rw [List.getElem_append_left (by simpa [hFL] using h)]
    simp only [List.getElem_map, hFL, List.get_eq_getElem]
    rfl
  have hJ2 : ∀ i (h : i < IL.length), (wJs T.O (k + 1) fac fs oW e)[FL.length + i]'(by omega) =
      (idOne T.O (k + 1), idLat T.O (k + 1) oB ((subCode T.O (k + 1) TI P0.1)^[(IL.get ⟨i, h⟩).2]
        ((addCode T.O (k + 1) TI (IL.get ⟨i, h⟩).1)^[P0.2] (idOne T.O (k + 1))))) := by
    intro i h
    simp only [wJs, hP0, hoB']
    rw [List.getElem_append_right (by simp [hFL])]
    simp only [List.getElem_map, hFL, hIL, List.length_map, Nat.add_sub_cancel_left, List.get_eq_getElem]
    rfl
  have hs0 : (Sum.inr s0' : Plc T.K L (tp e)).isRight := rfl
  have hdg0 : dg (.inr s0') = P0.2 := by
    simp only [dg, Sum.elim_inr, s0', Equiv.symm_apply_apply, P0]
  have hdg1 : ∀ i (h : i < FL.length), dg (pl ⟨i, by omega⟩) = (FL.get ⟨i, h⟩).2 := fun i h ↦ by
    rw [hpl1 i h]
    simp only [dg, Sum.elim_inl, Equiv.symm_apply_apply]
  have hdg2 : ∀ i (h : i < IL.length), dg (pl ⟨FL.length + i, by omega⟩) = (IL.get ⟨i, h⟩).2 := fun i h ↦ by
    rw [hpl2 i h]
    simp only [dg, Sum.elim_inr, Equiv.symm_apply_apply]
  -- the codes of the places
  have hBc : ∀ x, x ∈ integralClosure T.K[X] L ↔ IsIntegral T.K[X] x := fun x ↦ mem_integralClosure_iff _ _
  have hδF : ∀ i, DivCode S G _ hO' (fun w ↦ if w = (φF i).1 then 1 else 0) (FL.get i).1 := fun i ↦
    divCode_of_prime S G _ hO' hBc _ (hφF i).2.1
  have hδI : ∀ i, DivCode S' GB _ hOI (fun w ↦ if w = (φI i).1 then 1 else 0) (IL.get i).1 := fun i ↦
    divCode_of_prime S' GB _ hOI hOBi _ (hφI i).2.1
  have hsF : ∀ i, SuppE (L := L) (tp e) (fun w ↦ if w = (φF i).1 then 1 else 0) := fun i w hw ↦ by
    dsimp only; rw [if_neg]; rintro rfl; exact hw (φF i).2
  have hsI : ∀ i, SuppE (L := AtInf L) X (fun w ↦ if w = (φI i).1 then 1 else 0) := fun i w hw ↦ by
    dsimp only; rw [if_neg]; rintro rfl; exact hw ((atZ_iff _).1 (φI i).2)
  have hs00 : ∀ {L' : Type} [Field L'] [Algebra T.K[X] L'] [IsDedekindDomain (integralClosure T.K[X] L')]
      (q : T.K[X]), SuppE (L := L') q 0 := fun _ _ _ ↦ rfl
  have key : ∀ i (hi : i < (wJs T.O (k + 1) fac fs oW e).length),
      IdlOk (M := T.M) (k := k) (wJs T.O (k + 1) fac fs oW e)[i].1 ∧
        DivCode S G _ hO' (finPart (wRel pl dg (.inr s0') i)) (wJs T.O (k + 1) fac fs oW e)[i].1 ∧
        ∃ D, (wJs T.O (k + 1) fac fs oW e)[i].2 = idLat T.O (k + 1) oB D ∧ IdlOk (M := T.M) (k := k) D ∧
          DivCode S' GB _ hOI (rInf (wRel pl dg (.inr s0') i)) D := by
    intro i hi
    rcases lt_or_ge i FL.length with h | h
    · rw [hJ1 i h]
      obtain ⟨h1, h2⟩ := (divCode_iter S G _ hO' hBc he (hsF ⟨i, h⟩) (hφF ⟨i, h⟩).1 (hδF ⟨i, h⟩) P0.2).1
        (hs00 _) idOne_idlOk (divCode_idOne S G _ hO' hBc)
      obtain ⟨h3, h4⟩ := (divCode_iter (L := AtInf L) S' GB _ hOI hOBi X_ne_zero (hsI ⟨0, hn2⟩) (hφI ⟨0, hn2⟩).1
        (hδI ⟨0, hn2⟩) (FL.get ⟨i, h⟩).2).2 (hs00 _) idOne_idlOk (divCode_idOne S' GB _ hOI hOBi)
      refine ⟨h1, DivCode.of_eq (fun w ↦ ?_) h2, _, rfl, h3, DivCode.of_eq (fun w ↦ ?_) h4⟩
      · rw [finPart_wRel_inl T pl dg hs0 hi (hpl1 i h), hdg0]; simp
      · rw [rInf_wRel_inl T pl dg s0' hi (hpl1 i h), hdg1 i h]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have hj : j < IL.length := by omega
      rw [hJ2 j hj]
      obtain ⟨h1, h2⟩ := (divCode_iter (L := AtInf L) S' GB _ hOI hOBi X_ne_zero (hsI ⟨j, hj⟩) (hφI ⟨j, hj⟩).1
        (hδI ⟨j, hj⟩) P0.2).1 (hs00 _) idOne_idlOk (divCode_idOne S' GB _ hOI hOBi)
      obtain ⟨h3, h4⟩ := (divCode_iter (L := AtInf L) S' GB _ hOI hOBi X_ne_zero (hsI ⟨0, hn2⟩) (hφI ⟨0, hn2⟩).1
        (hδI ⟨0, hn2⟩) (IL.get ⟨j, hj⟩).2).2 ((hs00 _).add ((hsI ⟨j, hj⟩).nsmul _)) h1 h2
      refine ⟨idOne_idlOk, DivCode.of_eq (fun w ↦ ?_) (divCode_idOne S G _ hO' hBc), _, rfl, h3,
        DivCode.of_eq (fun w ↦ ?_) h4⟩
      · rw [finPart_wRel_inr T pl dg hs0 hi (by rw [hpl2 j hj]; rfl)]
      · rw [rInf_wRel_inr T pl dg s0' hi (hpl2 j hj), hdg2 j hj, hdg0]
  refine ⟨fun J hJ ↦ ?_, dg, r, pl, .inr s0', hR, fun i hi x ↦ (key i hi).2.1 x, fun i hi c ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hJ
    obtain ⟨hok, -, D, hD, hDok, -⟩ := key i hi
    exact ⟨hok.1, hok.2.1, hok.2.2.1, by rw [← toPoly_detL]; exact hok.2.2.2,
      by rw [hD, idLat, toPoly_mul]; exact mul_ne_zero hDok.2.2.1 GB.d0⟩
  · obtain ⟨-, -, D, hD, hok, hdc⟩ := key i hi
    rw [hD]
    refine infBound_coord_iff (RatFunc T.K) _ _ ?_ (fun y ↦ ?_) c
    · exact li_idLat S' GB _ hOI hok.1 hok.2.2.1 (by rw [← toPoly_detL]; exact hok.2.2.2)
    · rw [ordOf_idLat S' GB _ hOI _ hok.2.1]
      exact (hdc y).symm

end Spec

end VerifiedRisch.R2
