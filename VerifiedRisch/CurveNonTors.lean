import VerifiedRisch.CurveTors
import RischTragerBronstein.Torsion.NonTorsFinal

/-!
# Certificates exist for a curve over a number field (no residues at infinity)

`certExistsK_of_inf0` is RTB's `certExistsN_of_inf0` for a problem over `K = ℚ[θ]/(f)`, embedded
in the constants by `θ ↦ z` (`z ∈ ℚ̄`) followed by `ℚ̄ → Kc`:

* a first number field gives an integral basis and non-special base fibres over `Kc` with
  integer abscissas (`exists_basepointsR`); their ordinates are algebraic (`rootK_pre`);
* a second number field `ℚ[γ]/(M)` contains them, the roots of unity and the branch data
  (`exists_valid_nf`);
* if every residue coordinate is torsion, `certExistsK_of_tors`; otherwise the genus is
  positive and RTB's non-torsion witness exists (`exists_torsOKP_of_base`, `hbase_of_C`).
-/

open Polynomial IntermediateField EllQuad.QCoords

namespace CurveNF

open CPoly Sup NFC Curves

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]
variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [CharZero Kc] [IsAlgClosed Kc]

/-- The ordinates above an integer abscissa are algebraic. -/
lemma rootK_pre (Fc : BPoly (NF f)) (hmon : (toB Fc).Monic) {z : QB}
    (hz : aeval z (toPoly f) = 0) (m : ℕ) (y : Kc)
    (hy : evalW ((toB Fc).map (mapRingHom ((liftK (Kc := Kc)).comp (rho f hz)))) (m : Kc) y = 0) :
    ∃ w : QB, liftK w = y := by
  set H := ((toB Fc).map (mapRingHom (rho f hz))).map (evalRingHom (m : QB)) with hH
  have hH0 : H ≠ 0 := ((hmon.map _).map _).ne_zero
  have hmap : H.map (liftK (Kc := Kc)) =
      ((toB Fc).map (mapRingHom ((liftK (Kc := Kc)).comp (rho f hz)))).map
        (evalRingHom (m : Kc)) := by
    rw [hH, Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun P ↦ ?_
    simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_mapRingHom]
    rw [eval_map, ← map_natCast (liftK (Kc := Kc)) m, Polynomial.hom_eval₂, eval_map]
  have hne : H.map (liftK (Kc := Kc)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (liftK (Kc := Kc)).injective).mpr hH0
  have hmem : y ∈ (H.map (liftK (Kc := Kc))).roots := by
    rw [mem_roots hne, IsRoot.def, hmap]; exact hy
  rw [(IsAlgClosed.splits H).roots_map] at hmem
  obtain ⟨w, -, hw⟩ := Multiset.mem_map.mp hmem
  exact ⟨w, hw⟩

/-- **Certificates exist when the residues above infinity vanish**, for a curve over `K`. -/
theorem certExistsK_of_inf0 (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true)
    {z : QB} (hz : aeval z (toPoly f) = 0)
    (hsep : ∃ (R : (NF f)[X]) (A B : (NF f)[X][X]), R ≠ 0 ∧
      Polynomial.C R = A * toB P0.Fc + B * derivative (toB P0.Fc))
    (hsepI : ∃ (R : (NF f)[X]) (A B : (NF f)[X][X]), R ≠ 0 ∧ Polynomial.C R =
      A * toB (invB P0.Fc P0.k (P0.k * P0.n)) +
        B * derivative (toB (invB P0.Fc P0.k (P0.k * P0.n))))
    (S : CurveData Kc E)
    (hSF : S.F = (toB P0.Fc).map (mapRingHom ((liftK (Kc := Kc)).comp (rho f hz))))
    (hinf0 : ∀ (M : CPoly ℚ) (hM : Kron.irredQ M = true),
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      ∀ (r : NF M) (hr : aeval r (toPoly f) = 0) (pts : List (NF M × BranchCert (NF M)))
        (inf : BranchCert (NF M)), (P0.baseChange (embC f M hr) P0.k pts inf).valid = true →
        ∀ wt ∈ inf.ys, (P0.baseChange (embC f M hr) P0.k pts inf).resInf wt = 0) :
    CertExistsKN f P0 := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Kc E).injective
  obtain ⟨h1, ⟨hmon, hn, -⟩, -, -, hQ0⟩ := shapeFacts P0 hS
  have hSn : S.F.natDegree = P0.n := by rw [hSF, hmon.natDegree_map, hn]
  have hn0 : 0 < S.F.natDegree := by rw [hSn]; exact h1
  ------------------------------------------------------------------
  -- a first number field: an integral basis over the constants
  obtain ⟨M0, hM0, -, γ0, hγ0, -, r0, hr0, hc0, pts0, inf0, hvalid0, hnd0, -, -⟩ :=
    exists_valid_nf f P0 hS hz hsep hsepI ∅
  have : Fact (Irreducible (toPoly M0)) := ⟨Kron.irredQ_sound M0 hM0⟩
  set ψ0 : NF M0 →+* Kc := (liftK (Kc := Kc)).comp (rho M0 hγ0) with hψ0
  set P00 := P0.baseChange (embC f M0 hr0) P0.k pts0 inf0 with hP00
  have hV0 := P00.valid_spec hvalid0
  have hψ0q : ψ0.comp (embC f M0 hr0) = (liftK (Kc := Kc)).comp (rho f hz) := by
    rw [hψ0, RingHom.comp_assoc, hc0]
  have hSF0 : S.F = (toB P00.Fc).map (mapRingHom ψ0) := by
    rw [hSF, hP00, CurveProb.baseChange, toB_mapL, Polynomial.map_map, mapRingHom_comp, hψ0q]
  let _ : Algebra (NF M0) E := ((algebraMap Kc E).comp ψ0).toAlgebra
  set SF0 := S.restrict ψ0 (fun _ ↦ rfl) (toB P00.Fc) hSF0 hV0.mon with hSF0def
  obtain ⟨T0, hT0, hT0F, hT0n, -, -, -⟩ := exists_globalCert P00 hvalid0 hV0 hnd0 SF0 rfl
  have hT0f := globalCheck_spec hT0
  have hSF0' : S.F = (toB T0.Fc).map (mapRingHom ψ0) := by rw [hT0F]; exact hSF0
  have hnT0 : T0.n = S.F.natDegree := by rw [hT0n, hSn]; rfl
  have hB0 := ibCheckR_spec (K := Kc) S T0.Fc ψ0 hSF0' T0.n T0.k hnT0 T0.I T0.G hT0f.ib
    (dvd_of_eq hT0f.G_eq.symm)
  set B0 : Fin S.F.natDegree → Kc[X][X] := fun j ↦ (toB (T0.I.Bc.getD j [])).map (mapRingHom ψ0)
  set D0 : Kc[X] := (toPoly T0.I.Dc).map ψ0
  set δ0 : Fin S.F.natDegree → ℕ := fun j ↦ T0.I.δL.getD j 0
  have hnorm0 := hT0f.norm
  simp only [normCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hnorm0
  obtain ⟨⟨hBn0, hδn0⟩, hδs0⟩ := hnorm0
  have hB00 : B0 ⟨0, hn0⟩ = Polynomial.C D0 := by
    simp only [B0, D0, hBn0]
    rw [toB_cons, toB_nil, mul_zero, add_zero, Polynomial.map_C]; rfl
  have hδ00 : δ0 ⟨0, hn0⟩ = 0 := hδn0
  have hδ0 : ∀ j, j ≠ ⟨0, hn0⟩ → 1 ≤ δ0 j := fun j hj ↦ by
    rcases hδs0 j (by rw [hnT0]; exact j.2) with h | h
    · exact absurd (Fin.ext h) hj
    · exact h
  have hsumge : S.F.natDegree ≤ ∑ j, δ0 j + 1 := by
    have hle : ∀ j ∈ Finset.univ.erase (⟨0, hn0⟩ : Fin S.F.natDegree), 1 ≤ δ0 j := fun j hj ↦
      hδ0 j (Finset.ne_of_mem_erase hj)
    have h' : (Finset.univ.erase (⟨0, hn0⟩ : Fin S.F.natDegree)).card ≤
        ∑ j ∈ Finset.univ.erase (⟨0, hn0⟩ : Fin S.F.natDegree), δ0 j := by
      simpa using Finset.card_nsmul_le_sum _ _ 1 hle
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h'
    have h'' : ∑ j ∈ Finset.univ.erase (⟨0, hn0⟩ : Fin S.F.natDegree), δ0 j ≤ ∑ j, δ0 j :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega
  set g := ∑ j, δ0 j + 1 - S.F.natDegree with hg
  have hsum : ∑ j, δ0 j = g + S.F.natDegree - 1 := by omega
  have hsum0 : ∑ j, δ0 j + 1 = g + S.F.natDegree := by omega
  ------------------------------------------------------------------
  -- base fibres over the constants, with integer abscissas
  set Q0 := toPoly (mul P0.D (discRC P0.Fc P0.n P0.k)) with hQ0def
  set Z : Finset Kc := (Q0.map ((liftK (Kc := Kc)).comp (rho f hz))).roots.toFinset with hZ
  have hRn : ∀ s : Finset Kc, ∃ x, x ∉ s ∧ ∃ m : ℕ, (m : Kc) = x := fun s ↦ by
    obtain ⟨m, hm⟩ :=
      (Set.infinite_range_of_injective (Nat.cast_injective (R := Kc))).exists_notMem_finset s
    obtain ⟨m', rfl⟩ := hm.1
    exact ⟨_, hm.2, m', rfl⟩
  obtain ⟨f0, hinj0, hbad0, hD0x, hroot0, hsimple0, hns0, hRm⟩ :=
    exists_basepointsR (fun x ↦ ∃ m : ℕ, (m : Kc) = x) hRn S.F S.monic rfl hn0 B0 hB0.deg D0
      hB0.hD S.discR_ne_zero hB0.det δ0 hδ00 hδ0 hsum Z
  choose mx hmx using hRm
  have hpre_y : ∀ l k, ∃ w : QB, liftK w = (f0 l).ys k := fun l k ↦ by
    refine rootK_pre f P0.Fc hmon hz (mx l) _ ?_
    rw [← hSF, hmx]; exact hroot0 l k
  choose zy hzy using hpre_y
  set extra : Finset QB := (Finset.univ.image fun l : Fin g ↦ ((mx l : ℕ) : QB)) ∪
    (Finset.univ.image fun lk : Fin g × Fin S.F.natDegree ↦ zy lk.1 lk.2) with hextra
  ------------------------------------------------------------------
  -- the number field
  obtain ⟨M, hM, hMint, γ, hγ, hex, r, hr, hc, pts, inf, hvalid, hnd, hroots, hζQ⟩ :=
    exists_valid_nf f P0 hS hz hsep hsepI extra
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  set ψ : NF M →+* Kc := (liftK (Kc := Kc)).comp (rho M hγ) with hψ
  set P := P0.baseChange (embC f M hr) P0.k pts inf with hP
  have hV := P.valid_spec hvalid
  have hψq : ψ.comp (embC f M hr) = (liftK (Kc := Kc)).comp (rho f hz) := by
    rw [hψ, RingHom.comp_assoc, hc]
  have hSFP : S.F = (toB P.Fc).map (mapRingHom ψ) := by
    rw [hSF, hP, CurveProb.baseChange, toB_mapL, Polynomial.map_map, mapRingHom_comp, hψq]
  have hζ : ∀ ac ∈ P.pts, ∃ ζF : NF M, IsPrimitiveRoot (ψ ζF) ac.2.N := fun ac hac ↦ by
    obtain ⟨ζF, hζF⟩ := hζQ ac hac
    exact ⟨ζF, hζF.map_of_injective (liftK (Kc := Kc)).injective⟩
  have hinfP : ∀ wt ∈ P.inf.ys, P.resInf wt = 0 := hinf0 M hM r hr pts inf hvalid
  have hxF : ∀ l, ∃ c : NF M, ψ c = (f0 l).x := fun l ↦ by
    obtain ⟨c, hc'⟩ := hex _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ l)))
    exact ⟨c, by rw [hψ, RingHom.comp_apply, hc', map_natCast, hmx]⟩
  have hyF : ∀ l k, ∃ c : NF M, ψ c = (f0 l).ys k := fun l k ↦ by
    obtain ⟨c, hc'⟩ := hex _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun lk : Fin g × Fin S.F.natDegree ↦ zy lk.1 lk.2) (Finset.mem_univ (l, k))))
    exact ⟨c, by rw [hψ, RingHom.comp_apply, hc', hzy]⟩
  choose xF hxF using hxF
  choose yF hyF using hyF
  have havoid : ∀ l, ∀ ac ∈ P.pts, xF l ≠ ac.1 := fun l ac hac h ↦ by
    apply hbad0 l
    rw [← hxF, h, hZ, Multiset.mem_toFinset, mem_roots ((Polynomial.map_ne_zero_iff
      ((liftK (Kc := Kc)).comp (rho f hz)).injective).mpr hQ0), IsRoot.def,
      ← Polynomial.map_map, eval_map, hψ, RingHom.comp_apply, eval₂_hom]
    rw [show eval (rho M hγ ac.1) (Q0.map (rho f hz)) = 0 from hroots ac hac, map_zero]
  ------------------------------------------------------------------
  -- torsion, or a non-torsion witness
  by_cases hall : ∀ j : Fin (dim (NF M)), ∃ m, 0 < m ∧ ∃ Λ : Kc →ₗ[ℚ] ℚ,
      (∀ s : NF M, Λ (algebraMap Kc Kc (ψ s)) = coord j s) ∧ ∃ w : Kc⟮S.x⟯⟮S.y⟯, w ≠ 0 ∧
        S.TorsOrdStd P ψ m w Λ
  · exact certExistsK_of_tors (K := Kc) f P0 M hM hr pts inf hvalid S ψ hSFP hall
  push Not at hall
  obtain ⟨j₀, hNT'⟩ := hall
  have hNT : ∀ m, 0 < m → ∀ Λ : Kc →ₗ[ℚ] ℚ, (∀ s : NF M, Λ (ψ s) = coord j₀ s) →
      ∀ w : Kc⟮S.x⟯⟮S.y⟯, w ≠ 0 → ¬ S.TorsOrdStd (K := Kc) P ψ m w Λ := fun m hm Λ hΛ w hw ↦
    hNT' m hm Λ (fun s ↦ by rw [Algebra.algebraMap_self, RingHom.id_apply]; exact hΛ s) w hw
  let _ : Algebra (NF M) E := ((algebraMap Kc E).comp ψ).toAlgebra
  set SF := S.restrict ψ (fun _ ↦ rfl) (toB P.Fc) hSFP hV.mon with hSFdef
  obtain ⟨T, hT, hTF, hTn, -, -, -⟩ := exists_globalCert P hvalid hV hnd SF rfl
  have hgen := S.genus_pos_of_nonTors P hSFP hV hζ j₀ hnd hinfP T hT hTF hNT
  have hTf := globalCheck_spec hT
  have hSFT : S.F = (toB T.Fc).map (mapRingHom ψ) := by rw [hTF]; exact hSFP
  have hnT : T.n = S.F.natDegree := by rw [hTn, hSn]; rfl
  have hBT := ibCheckR_spec (K := Kc) S T.Fc ψ hSFT T.n T.k hnT T.I T.G hTf.ib
    (dvd_of_eq hTf.G_eq.symm)
  have hδeq := CurveData.sum_delta_eq hB0 hBT
  have hg0 : 0 < g := by
    have : ∑ j, δ0 j + 1 ≠ S.F.natDegree := by rw [hδeq]; exact hgen
    omega
  have hint : Curves.intCoeffs M = some (M.map Rat.num) := by
    unfold Curves.intCoeffs
    have hall : (M.all fun q ↦ q.den = 1) = true :=
      List.all_eq_true.mpr fun q hq ↦ by simpa using hMint q hq
    simp only [hall, ↓reduceIte]
  obtain ⟨tw, htw⟩ := S.exists_torsOKP_of_base P hSFP hV hζ j₀ hint hvalid hnd hinfP hNT SF rfl
    (hbase_of_C S ψ P hV hSFP hB0 hn0 hB00 hg0 hsum0 f0 hinj0 hns0 hD0x hroot0 hsimple0 xF hxF
      yF hyF havoid)
  refine certExistsK_of_run f P0 M hM hr pts inf [] [tw] ?_
  unfold decideLogTP
  split
  · simp
  · have htw' : torsOKP (redAtM M) (P0.baseChange (embC f M hr) P0.k pts inf) tw = true := htw
    simp [htw']

end CurveNF
