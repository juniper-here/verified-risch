import VerifiedRisch.R2LogPartTSpec
import VerifiedRisch.R2LogHaltCoord
import VerifiedRisch.R2LogHaltPts
import VerifiedRisch.R2ResPolyNe
import VerifiedRisch.T3MmHalts

/-!
# N7b: `logPartT` halts

**`logPartT_halts`**: under the hypotheses of `logPartT_spec` (a Round 2 setup over algebraically
closed constants, the codes read through `ψ'`), with `D` trimmed and squarefree, `cr` finding every
root of the residue polynomial in `K`, and no residues above infinity (`NoResInf`), there are
`fuel` and `Bmax` for which `logPartT` returns an answer.
-/

open Polynomial HahnSeries Curves Differential IntermediateField

namespace VerifiedRisch.R2

set_option linter.unusedSectionVars false

open GPoly Ech Round2 CPoly Sup EllQuad.QCoords

variable {α K : Type*} [Field K] [CharZero K] [Differential K] {O : COps α} {M : CField α K O}
variable {L : Type*} [Field L] [CharZero L] [Algebra K[X] L] [FaithfulSMul K[X] L]
  [NoZeroSMulDivisors K[X] L] [Algebra K L] [IsScalarTower K K[X] L] {θ : L} {k : ℕ}
  {fs : Row α}

local notation "QK" => AlgebraicClosure K

variable [IsAlgClosed K] (S : Setup M θ k fs) {oW : Ord α} (G : Good M k oW)
  (Ob : Subalgebra K[X] L) (hO : ∀ x, x ∈ Ob ↔ x ∈ ordOf M θ k oW)
  (hOF : ∀ x ∈ Ob, x ∈ K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)
variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Algebra F L]
  [IsScalarTower K[X] F L] [Algebra.IsSeparable F L]

set_option maxHeartbeats 3200000 in
include G Ob hO hOF in
/-- **`logPartT` halts.** -/
theorem logPartT_halts (hsp : ⊤ ≤ Submodule.span F (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (hreg : ∀ v : K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯, (v : L) ∈ Ob ↔ RegAll (AlgebraicClosure K) v)
    {oI : Ord α} {one : Row α} (D : GPoly α)
    (hlen : (GPoly.trim O D).length = D.length)
    (hc : IsCoprime (toPoly M D) (derivative (toPoly M D))) (Gr : Row α)
    (f : CPoly ℚ) [Fact (Irreducible (CPoly.toPoly f))] (cv : α → NFC.NF f)
    (ψ' : NFC.NF f →+* K) (hcv : ∀ a, ψ' (cv a) = M.sem a) (cr : List α → List α)
    (hcr : ∀ z : K, (toPoly M (resPoly O (k + 1) (table O (k + 1) fs oW) D Gr)).IsRoot z →
      ∃ r ∈ cr (resPoly O (k + 1) (table O (k + 1) fs oW) D Gr), M.sem r = z)
    (kd : ℕ) (hkd : ∀ j < k + 1, (cvP cv (ent j fs)).length ≤ kd)
    (hno : Puis.NoResInf f (probR2 cv (k + 1) kd fs (ofW O oW (D, Gr)))) :
    ∃ fuel Bmax, ∃ ans : LogAnsT α,
      logPartT O (k + 1) f cv cr fs oW oI (table O (k + 1) fs oW) D Gr one kd fuel Bmax =
        some ans := by
  classical
  have hD : toPoly M D ≠ 0 := by
    intro h0; rw [h0, derivative_zero] at hc; exact not_isCoprime_zero_zero hc
  have hdeg : (toPoly M D).natDegree = D.length - 1 := by
    have htr : GPoly.trim O D ≠ [] := by
      intro h0
      apply hD
      rw [← GPoly.toPoly_trim M D, h0]
      rfl
    rw [(natDegree_toPoly_of_trim_ne_nil (M := M) htr).1, hlen]
  have hR : toPoly M (resPoly O (k + 1) (table O (k + 1) fs oW) D Gr) ≠ 0 :=
    resPoly_ne_zero M k _ D Gr hD hdeg hc
  obtain ⟨o, es, hNB, ho1, hesl, hrows, hO', hli, hnorm⟩ := normBasis_spec F S hsp
  set P0 := probR2 cv (k + 1) kd fs (ofW O oW (D, Gr)) with hP0
  have hSF0 : (S.curve fs).F = (toB P0.Fc).map (mapRingHom ψ') :=
    Setup.curve_F_probR2' cv ψ' hcv S kd _
  have hS : P0.shapeOK = true := by
    refine shapeOK_probR2 cv (k + 1) kd fs _ (Nat.succ_pos k) hkd ?_ ?_
    · have hok := ofW_ok M k oW G.supp G.d0 D Gr hD
      have hcv' : ∀ a, ψ' (cv a) = RingHom.id K (M.sem a) := fun a ↦ by rw [hcv]; rfl
      have hmap := toPoly_cvP_map M cv ψ' (RingHom.id K) hcv' (ofW O oW (D, Gr)).1
      simp only [Polynomial.map_id] at hmap
      intro h0
      rw [h0, Polynomial.map_zero] at hmap
      exact hok.1 hmap.symm
    · refine discRC_ne_zero_of_curve (S.curve fs) ψ' (fcOf cv (k + 1) fs) (k + 1) kd
        (length_fcOf cv (k + 1) fs) (by rw [getD_fcOf]; simp) (fun j hj ↦ ?_) hSF0
      rw [length_fcOf] at hj
      rw [getD_fcOf]
      split_ifs with h1
      · exact (hkd j h1).trans (Nat.le_succ _)
      · simp
      · simp
  have hguard : (!GPoly.isZero O D && (GPoly.trim O D).length == D.length &&
      !GPoly.isZero O (resPoly O (k + 1) (table O (k + 1) fs oW) D Gr)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
    refine ⟨⟨?_, hlen⟩, ?_⟩
    · rw [Bool.eq_false_iff]
      intro h0; exact hD ((GPoly.isZero_iff M D).1 h0)
    · rw [Bool.eq_false_iff]
      intro h0; exact hR ((GPoly.isZero_iff M _).1 h0)
  obtain ⟨fuel, hfuel⟩ := Puis.extRunN_halts f P0 hS
  obtain ⟨⟨M', hM', r, pts, inf, ζ⟩, hrun⟩ := Option.isSome_iff_exists.1 hfuel
  haveI : Fact (Irreducible (CPoly.toPoly M')) := ⟨by open CPoly Sup NFC in exact Kron.irredQ_sound M' hM'⟩
  obtain ⟨⟨hr', hv, hpos, hζ⟩, -⟩ := Puis.extRunN_valid f P0 hS hrun
  have hr : EllQuad.evalQK f r = 0 := by rw [EllQuad.evalQK_eq]; exact hr'
  set φ := CurveNF.embC f M' (r := r) hr' with hφ
  obtain ⟨ψ, hψ⟩ := Puis.exists_ext (K := K) φ ψ'
  have hemb : ∀ a, ψ (φ (cv a)) = M.sem a := fun a ↦ by
    rw [← RingHom.comp_apply, hψ, hcv]
  set P := liftMargin (P0.baseChange φ P0.k pts inf) with hPdef
  have hVb : P.valid = true := liftP_valid_bool hv _
  have hV : P.ValidFacts := P.valid_spec hVb
  have hSF : (S.curve fs).F = (toB P.Fc).map (mapRingHom ψ) := by
    rw [hPdef, liftMargin_Fc, hSF0]
    simp only [CurveProb.baseChange]
    rw [toB_mapL, Polynomial.map_map, Polynomial.mapRingHom_comp, hψ]
  have hfE : (S.curve fs).fE P ψ =
      toFF S Ob hOF (elt S G Ob hO (rsem M Gr)) *
        (⟨aeval (S.curve fs).x (toPoly M D), (S.curve fs).aeval_mem _⟩ :
          K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)⁻¹ := by
    rw [hPdef, fE_liftMargin, CurveData.fE_baseChange, hψ]
    exact Setup.fE_probR2_ofW cv ψ' hcv S G Ob hO hOF kd D hD Gr
  have hptsOK := Puis.ptsOK_run f P0 hS hno hrun hr'
  set emb : α → NFC.NF M' := fun a ↦ φ (cv a) with hembdef
  set ζf : NFC.NF M' × BranchCert (NFC.NF M') → NFC.NF M' := fun ac ↦ ζ ^ (Puis.nLcm pts / ac.2.N)
    with hζf
  have hz : PlCert.ZetaOK ζf := fun ac ac' _ hN ↦ by simp only [hζf, hN]
  set Tg := globalOfR2 emb o es P with hTgdef
  have hTg : Tg.globalCheck = true :=
    globalOfR2_check fs S F o es hO' hnorm hli ψ emb hemb ho1 hesl hrows.2 P hVb hSF
  set rs := resL O (k + 1) cr (table O (k + 1) fs oW) D Gr with hrsdef
  have hemb' : ∀ a, ψ (emb a) = RingHom.id K (M.sem a) := fun a ↦ by rw [hembdef]; exact hemb a
  have hroot : ∀ β : Br (S.curve fs) QK, evA β.a (toPoly M D) = 0 →
      evA (bev S Ob hOF hreg β (elt S G Ob hO (rsem M Gr)) /
        evA β.a (derivative (toPoly M D)))
        (toPoly M (resPoly O (k + 1) (table O (k + 1) fs oW) D Gr)) = 0 := fun β hDa ↦
    resPoly_root S Ob hOF hreg β G hO D hD hdeg hDa
      (deriv_ne_of_coprime hc (algebraMap K QK) β.a hDa) Gr
  have hrsc : ∀ ρ : NFC.NF M', ρ ≠ 0 →
      (toPoly M (resPoly O (k + 1) (table O (k + 1) fs oW) D Gr)).IsRoot (ψ ρ) →
      ∃ r ∈ rs, ρ = emb r := by
    intro ρ hρ hroot'
    obtain ⟨r₀, hr₀, hsem⟩ := hcr _ hroot'
    have hne : M.sem r₀ ≠ 0 := by rw [hsem]; exact (map_ne_zero ψ).2 hρ
    have hmem : r₀ ∈ (cr (resPoly O (k + 1) (table O (k + 1) fs oW) D Gr)).filter
        fun r ↦ !O.isZero r := by
      rw [List.mem_filter]
      refine ⟨hr₀, ?_⟩
      rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, M.isZero_iff]
      exact hne
    obtain ⟨r, hr, hsr⟩ := dedupO_complete M hmem
    refine ⟨r, hr, ψ.injective ?_⟩
    rw [hemb r, hsr, hsem]
  have hPD : P.D = cvP emb (ofW O oW (D, Gr)).1 := by
    show ((probR2 cv (k + 1) kd fs (ofW O oW (D, Gr))).D).map φ = _
    simp only [probR2, cvP, hembdef, List.map_map]
    rfl
  have hcert : ∀ (j₀ : Fin (dim (NFC.NF M'))) (t : ℕ), certOK D rs emb (liftP P t) Tg
      (PlCert.cert (liftP P t) ζf j₀)
      ((liftP P t).pts.map (PlCert.eLP (liftP P t) ζf j₀)) (PlCert.sP (liftP P t) ζf j₀) j₀ =
      true := by
    intro j₀ t
    have hV' := liftP_valid hV t
    refine certOK_true (S.curve fs) P hSF hVb hV ζf hz hptsOK t j₀ D rs emb Tg rfl rfl ?_ ?_
    · intro hPc hTR
      have hSF' : (S.curve fs).F = (toB (liftP P t).Fc).map (mapRingHom ψ) := by
        rw [liftP_Fc]; exact hSF
      have hfE' : (S.curve fs).fE (liftP P t) ψ =
          toFF S Ob hOF (elt S G Ob hO (rsem M Gr)) *
            (⟨aeval (S.curve fs).x (toPoly M D), (S.curve fs).aeval_mem _⟩ :
              K⟮(S.curve fs).x⟯⟮(S.curve fs).y⟯)⁻¹ := by
        rw [fE_liftP]; exact hfE
      exact hres_of_roots S G Ob hO hOF hreg D Gr
        (toPoly M (resPoly O (k + 1) (table O (k + 1) fs oW) D Gr)) hc hroot (liftP P t) ψ
        hSF' hV' hfE' hPc hTR rs emb hrsc
    · have hαs : ∀ Q : CurveProb (NFC.NF M'), (PlCert.cert Q ζf j₀).αs = Q.pts.map Prod.fst :=
        fun Q ↦ by
          simp [PlCert.cert, assemble, PlaceCert.αs, PlCert.locs, PlCert.locP, PlComp.locR,
            PlComp.locOf]
      rw [hαs, liftP_fst]
      have hmapD := toPoly_cvP_map M emb ψ (RingHom.id K) hemb' D
      simp only [Polynomial.map_id] at hmapD
      have hmapE := toPoly_cvP_map M emb ψ (RingHom.id K) hemb' (ofW O oW (D, Gr)).1
      simp only [Polynomial.map_id] at hmapE
      have hne : CPoly.toPoly (cvP emb D) ≠ 0 := by
        intro h0; rw [h0, Polynomial.map_zero] at hmapD; exact hD hmapD.symm
      refine coverCheck_complete (cvP emb D) _ hne ψ (fun z hz ↦ ?_)
      refine coverCheck_spec (CPoly.mul P.D (discRC P.Fc P.n P.k)) _ hV.cover ψ z ?_
      rw [CPoly.toPoly_mul, Polynomial.map_mul, eval_mul, hPD, hmapE]
      rw [show (ofW O oW (D, Gr)).1 = GPoly.mul O D oW.1 from rfl, GPoly.toPoly_mul, eval_mul]
      rw [hmapD] at hz
      rw [hz]; simp
  have hB : ∀ j₀ : Fin (dim (NFC.NF M')), ∃ B, (mmSearch Tg P ζf j₀ B).isSome := by
    intro j₀
    by_cases hg : genusZero Tg = true
    · exact ⟨0, by simp [mmSearch, hg]⟩
    · have hgn : ¬ (∑ j ∈ Finset.range Tg.n, Tg.I.δL.getD j 0) + 1 = Tg.n := by
        simpa [genusZero] using hg
      have hpos := pos_baseGenus Tg (globalCheck_spec hTg).norm hgn
      obtain ⟨z, hzr, hψz⟩ := CurveNF.exists_root_comp M' ψ
      have hSFz : (S.curve fs).F = (toB P.Fc).map
          (mapRingHom ((liftK (Kc := K)).comp (NFC.rho M' hzr))) := by
        rw [← hψz]; exact hSF
      obtain ⟨B, hBs⟩ := CurveNF.mmLift_halts' hzr (S.curve fs) P hSFz hV ζf j₀ hptsOK hz Tg hTg
        rfl rfl rfl rfl hpos
      exact ⟨B, by simp [mmSearch, hg, hBs]⟩
  choose Bj hBj using hB
  refine ⟨fuel, Finset.univ.sup Bj + 1, ?_⟩
  suffices key : (logPartT O (k + 1) f cv cr fs oW oI (table O (k + 1) fs oW) D Gr one kd fuel
      (Finset.univ.sup Bj + 1)).isSome from Option.isSome_iff_exists.1 key
  unfold logPartT
  dsimp only
  rw [hNB]
  dsimp only
  rw [if_pos hguard, dite_cond_eq_true (eq_true hS)]
  split
  · rename_i h
    have h' : Puis.extRunN f P0 hS fuel = none := h
    rw [hrun] at h'
    cases h'
  · rename_i a M'₁ hM'₁ r₁ pts₁ inf₁ ζ₁ h
    have h' : Puis.extRunN f P0 hS fuel = some ⟨M'₁, hM'₁, r₁, pts₁, inf₁, ζ₁⟩ := h
    rw [hrun] at h'
    cases h'
    split_ifs with h1
    · rw [Option.isSome_map]
      refine mapM_isSome fun j₀ _ ↦ ?_
      exact coordT_isSome O (k + 1) fs oW oI (table O (k + 1) fs oW) D _ rs emb P Tg ζf _ j₀
        ⟨Bj j₀, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j₀)), hBj j₀⟩ (hcert j₀)
    all_goals first
      | exact absurd hTg ‹_›
      | exact absurd hr ‹_›

end VerifiedRisch.R2
