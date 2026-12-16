import VerifiedRisch.T3PlCert

/-!
# T3b (11): the computed place certificate passes the residue check

**`PlCert.cert_torsRes`**: with the shifts `eL` and the scale `s` of `PlCert.cert`, RTB's residue
check `torsResCheckP` passes: along every root `k` above the special point `j`,
`s coord_{j₀}(res) = s_k Γ(π_k) − eL_j N_j` (`Fits.locR_eq`), every special point carries places,
the computed residues at infinity vanish, and the degree is `cΓ = ∑ eL`.
-/

open Polynomial

namespace Curves

open CPoly Sup EllQuad.QCoords

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

namespace PlCert

variable (P : CurveProb F) (ζf : F × BranchCert F → F) (j₀ : Fin (dim F))

/-- The shifts as integers. -/
def eLs : List ℤ := P.pts.map fun ac ↦ (eLP P ζf j₀ ac : ℤ)

variable {C E : Type*} [Field C] [CharZero C] [Field E] [CharZero E]
  [Algebra C E] (S : CurveData C E) {ψ₀ : F →+* C}
  (hSF : S.F = (toB P.Fc).map (mapRingHom ψ₀)) (hV : P.ValidFacts)

include hSF hV in
/-- **The residue check passes.** -/
theorem cert_torsRes (h : PtsOK P ζf) (T : GlobalCert F) (hT1 : T.Fc = P.Fc) (hT2 : T.n = P.n) :
    torsResCheckP P T (cert P ζf j₀) (eLs P ζf j₀) (sP P ζf j₀) j₀ = true := by
  classical
  set D := cert P ζf j₀ with hD
  set Ls := locs P ζf j₀ with hLs
  have hLl := locs_length P ζf j₀
  have hfl : D.fib.length = P.pts.length := by simp [hD, cert, assemble, locs]
  have hαs : D.αs = P.pts.map Prod.fst := by
    simp [hD, cert, assemble, PlaceCert.αs, locs, locP, PlComp.locR, PlComp.locOf]
  have hinfl : P.inf.ys.length = P.n := by
    have := hV.certInf
    simp only [certCheck, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.2
  have hres0 : P.resInf (P.inf.ys.getD 0 []) = 0 :=
    h.inf0 _ (by
      rw [List.getD_eq_getElem _ _ (by rw [hinfl]; exact hV.n_pos)]; exact List.getElem_mem _)
  have hΓl : ∀ L ∈ Ls, L.Γ.length = L.pls.length := fun L hL ↦ by
    obtain ⟨ac, -, rfl⟩ := List.mem_map.mp hL
    simp [locP, PlComp.locR, PlComp.locOf]
  simp only [torsResCheckP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hT1, hT2⟩, sP_pos P ζf j₀⟩, h.nd⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the places
    intro j hj
    rw [hfl] at hj
    have hjL : j < Ls.length := by rw [hLl]; exact hj
    have hmem := List.getElem_mem (l := P.pts) hj
    have hLj : Ls.getD j locDef = locP P ζf j₀ P.pts[j] := locs_getD P ζf j₀ j hj
    have hfα : D.fα j = (P.pts[j]).1 := by rw [hD, cert, assemble_fα _ j hjL, hLj]; rfl
    have hfN : D.fN j = (P.pts[j]).2.N := by rw [hD, cert, assemble_fN _ j hjL, hLj]; rfl
    have htp : D.tp.getD j 0 =
        PlComp.dmax P.Fc P.n P.pts[j].1 P.pts[j].2 + 1 + txP P P.pts[j] := by
      rw [hD, cert, assemble_tp _ j hjL, hLj]; rfl
    refine ⟨⟨?_, ?_⟩, fun k hk ↦ ?_⟩
    · have := txP_ge P (N_pos P hV hmem) (h.M _ hmem)
      have := N_pos P hV hmem
      rw [hfα, hfN, htp]; omega
    · rw [hfα, hfN]; exact (hV.prec _ hmem).2.2.2
    · -- the residue equation at the root `k`
      rw [hT2] at hk
      obtain ⟨Φ, ha, hF⟩ := exists_fits hV.mon hV.deg _ _ (hV.certs _ hmem)
      have hz : IsPrimitiveRoot (ζf P.pts[j]) Φ.N := by rw [hF.N]; exact h.ζ _ hmem
      set L := locP P ζf j₀ P.pts[j] with hL
      have hok : L.OK P.Fc P.n := by
        rw [hL, locP, PlComp.locR, ← ha]
        exact hF.locOf_OK hz _ _ (by rw [ha]; exact txP_M P (N_pos P hV hmem) (h.M _ hmem))
      have hkL : k < L.rts.length := by rw [hok.rtsLen]; exact hk
      have hidx : L.idx k < (Ls.getD j locDef).pls.length := by rw [hLj]; exact (hok.rts k hk).1
      have hrs : D.rs j k = L.s k := by
        rw [hD, cert, assemble_rs _ j hjL k (by rw [hLj]; exact hkL), hLj]
      have hrπ : D.rπ j k = offF (plBlocks Ls) j + L.idx k := by
        rw [hD, cert, assemble_rπ _ j hjL k (by rw [hLj]; exact hkL), hLj]
      have hrζ : D.rζ j k = L.ζ k := by
        rw [hD, cert, assemble_rζ _ j hjL k (by rw [hLj]; exact hkL), hLj]
      have hpy : D.py (D.rπ j k) = L.y (L.idx k) := by
        rw [hrπ, hD, cert, assemble_py _ j hjL _ hidx, hLj]
      have hΓp : D.Γp.getD (D.rπ j k) 0 = L.Γ.getD (L.idx k) 0 := by
        rw [hrπ, hD, cert, assemble_Γp _ hΓl j hjL _ hidx, hLj]
      have hapx : D.apx j k = conjC (L.ζ k) (L.s k) (L.y (L.idx k)) := by
        rw [PlaceCert.apx, hrζ, hrs, hpy]
      have hfc : D.fc j = ⟨(P.pts[j]).2.N, [],
          PlComp.dmax P.Fc P.n P.pts[j].1 P.pts[j].2 + 1 + txP P P.pts[j]⟩ := by
        rw [PlaceCert.fc, hfN, htp]
      have heL : (eLs P ζf j₀).getD j 0 = (eLP P ζf j₀ P.pts[j] : ℤ) := by
        rw [eLs, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
      rw [hfα, hfc, hapx, hrs, hΓp, heL, hfN]
      have e := hF.locR_eq hz (txP P P.pts[j]) j₀ (sP P ζf j₀) S P hSF rfl hV
        (by rw [ha]; exact txP_M P (N_pos P hV hmem) (h.M _ hmem))
        (by rw [ha]; have := txP_ge P (N_pos P hV hmem) (h.M _ hmem); have := N_pos P hV hmem
            omega)
        (by rw [ha]; exact (hV.prec _ hmem).2.2.2) (by rw [ha]; exact denOf_dvd_sP P ζf j₀ hmem)
        k hk
      simp only [ha] at e
      exact e
  · intro ac hac
    left; rw [hαs]; exact List.mem_map_of_mem hac
  · intro wt hwt
    rw [h.inf0 wt hwt, hres0]
  · have hf : ∀ ac ∈ P.pts, fexpP P D (sP P ζf j₀) j₀ ac = 0 := fun ac hac ↦ by
      rw [fexpP]
      simp only [hαs, List.mem_map_of_mem hac, ↓reduceIte]
    rw [List.map_congr_left hf, hres0, map_zero, mul_zero, zero_div, sub_zero]
    simp only [List.map_const', List.sum_replicate, smul_zero, Int.cast_zero, add_zero]
    rw [hfl, show D.cΓ = cΓ P ζf j₀ from rfl, cΓ, ← Fin.sum_univ_fun_getElem,
      ← Fin.sum_univ_eq_sum_range]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eLs, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    rfl

end PlCert

end Curves
