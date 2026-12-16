import VerifiedRisch.T3PlSum

/-!
# T3b (10): the place certificate of a residue component, computed

For a valid problem `P` over `F`, a coordinate `j₀` of the residues and a primitive `N`-th root of
unity `ζf ac` for each special point `ac`, `PlCert.cert` assembles the computed local place data
`locR` of all special fibres (test precision slack `txP`, as large as the precision allows and at
least `mufFin`; common denominator `s` of all fibres; shift `cΓ = ∑ eL`).

**`PlCert.cert_check`**: it passes RTB's `PlaceCert.check`, given distinct special points, vanishing
computed residues at infinity, the roots of unity and the precision margin of every special
certificate. The degree condition `∑ Γ = cΓ n` is the residue theorem (`sum_resOf`).
-/

open Polynomial

namespace Curves

open CPoly Sup EllQuad.QCoords

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

namespace PlCert

variable (P : CurveProb F) (ζf : F × BranchCert F → F) (j₀ : Fin (dim F))

/-- The test precision slack of a special point: as large as its precision allows. -/
def txP (ac : F × BranchCert F) : ℕ := ac.2.prec / ac.2.N - (2 * PlComp.dmax P.Fc P.n ac.1 ac.2 + 3)

/-- The margin of a special certificate. -/
abbrev MarginOK (ac : F × BranchCert F) : Prop :=
  ac.2.N * (2 * PlComp.dmax P.Fc P.n ac.1 ac.2 + 3 + P.mufFin ac.1 ac.2.N) ≤ ac.2.prec

omit [CharZero F] [EllQuad.QCoords F] in
lemma div_ge {ac : F × BranchCert F} (hN : 0 < ac.2.N) (hM : MarginOK P ac) :
    2 * PlComp.dmax P.Fc P.n ac.1 ac.2 + 3 + P.mufFin ac.1 ac.2.N ≤ ac.2.prec / ac.2.N :=
  (Nat.le_div_iff_mul_le hN).mpr (by rw [mul_comm]; exact hM)

omit [CharZero F] [EllQuad.QCoords F] in
lemma txP_M {ac : F × BranchCert F} (hN : 0 < ac.2.N) (hM : MarginOK P ac) :
    ac.2.N * (2 * PlComp.dmax P.Fc P.n ac.1 ac.2 + 3 + txP P ac) ≤ ac.2.prec := by
  have h1 := div_ge P hN hM
  have e : 2 * PlComp.dmax P.Fc P.n ac.1 ac.2 + 3 + txP P ac = ac.2.prec / ac.2.N := by
    rw [txP]; omega
  rw [e]; exact Nat.mul_div_le _ _

omit [CharZero F] [EllQuad.QCoords F] in
lemma txP_ge {ac : F × BranchCert F} (hN : 0 < ac.2.N) (hM : MarginOK P ac) :
    P.mufFin ac.1 ac.2.N ≤ txP P ac := by
  have h1 := div_ge P hN hM
  rw [txP]; omega

/-- The common denominator of all special fibres. -/
def sP : ℕ :=
  (P.pts.map fun ac ↦ PlComp.denOf P P.Fc P.n ac.1 ac.2 (ζf ac) (txP P ac) j₀).prod

/-- The local data of a special fibre. -/
def locP (ac : F × BranchCert F) : LocPlaces F :=
  PlComp.locR P P.Fc P.n ac.1 ac.2 (ζf ac) (txP P ac) j₀ (sP P ζf j₀)

/-- The shift of a special fibre. -/
def eLP (ac : F × BranchCert F) : ℕ :=
  PlComp.eLOf P P.Fc P.n ac.1 ac.2 (ζf ac) (txP P ac) j₀ (sP P ζf j₀)

/-- The local data of all special fibres. -/
def locs : List (LocPlaces F) := P.pts.map (locP P ζf j₀)

/-- The degree. -/
def cΓ : ℕ := (P.pts.map (eLP P ζf j₀)).sum

/-- **The place certificate.** -/
def cert : PlaceCert F := assemble (locs P ζf j₀) (cΓ P ζf j₀)

lemma locs_length : (locs P ζf j₀).length = P.pts.length := by simp [locs]

lemma locs_getD (j : ℕ) (hj : j < P.pts.length) :
    (locs P ζf j₀).getD j locDef = locP P ζf j₀ P.pts[j] := by
  rw [List.getD_eq_getElem _ _ (by rw [locs_length]; exact hj)]
  simp [locs]

lemma sP_pos : 0 < sP P ζf j₀ :=
  List.prod_pos fun d hd ↦ by
    obtain ⟨ac, -, rfl⟩ := List.mem_map.mp hd
    exact List.prod_pos fun d hd ↦ by
      obtain ⟨π, -, rfl⟩ := List.mem_map.mp hd
      exact Rat.den_pos _

lemma denOf_dvd_sP {ac : F × BranchCert F} (hac : ac ∈ P.pts) :
    PlComp.denOf P P.Fc P.n ac.1 ac.2 (ζf ac) (txP P ac) j₀ ∣ sP P ζf j₀ :=
  List.dvd_prod (List.mem_map.mpr ⟨ac, hac, rfl⟩)

section Check

variable {C E : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field E] [CharZero E]
  [Algebra C E] (S : CurveData C E) {ψ₀ : F →+* C}
  (hSF : S.F = (toB P.Fc).map (mapRingHom ψ₀)) (hV : P.ValidFacts)

/-- The hypotheses on the special points: roots of unity and the precision margin. -/
structure PtsOK : Prop where
  nd : (P.pts.map Prod.fst).Nodup
  inf0 : ∀ wt ∈ P.inf.ys, P.resInf wt = 0
  ζ : ∀ ac ∈ P.pts, IsPrimitiveRoot (ζf ac) ac.2.N
  M : ∀ ac ∈ P.pts, MarginOK P ac

omit [CharZero F] [EllQuad.QCoords F] in
include hV in
lemma N_pos {ac : F × BranchCert F} (hac : ac ∈ P.pts) : 0 < ac.2.N := by
  obtain ⟨Φ, -, hF⟩ := exists_fits hV.mon hV.deg _ _ (hV.certs _ hac)
  exact hF.N ▸ Φ.hN

omit [IsAlgClosed C] in
include hSF hV in
/-- The degree of each fibre's divisor. -/
lemma locP_sum (h : PtsOK P ζf) {ac : F × BranchCert F} (hac : ac ∈ P.pts) :
    ((locP P ζf j₀ ac).Γ.sum : ℚ) = sP P ζf j₀ * (((ac.2.N : ℚ))⁻¹ *
      ∑ k ∈ Finset.range P.n, coord j₀ (resP P ζf (txP P) ac k)) + P.n * eLP P ζf j₀ ac := by
  obtain ⟨Φ, ha, hF⟩ := exists_fits hV.mon hV.deg _ _ (hV.certs _ hac)
  have hz : IsPrimitiveRoot (ζf ac) Φ.N := by rw [hF.N]; exact h.ζ ac hac
  have hN : (ac.2.N : ℚ) ≠ 0 := by exact_mod_cast (hF.N ▸ Φ.hN).ne'
  have e := hF.locR_sum hz (txP P ac) j₀ (sP P ζf j₀) S P hSF rfl hV
    (by rw [ha]; exact txP_M P (N_pos P hV hac) (h.M ac hac))
    (by rw [ha]; have := txP_ge P (N_pos P hV hac) (h.M ac hac); have := N_pos P hV hac; omega)
    (by rw [ha]; exact (hV.prec _ hac).2.2.2) (by rw [ha]; exact denOf_dvd_sP P ζf j₀ hac)
  simp only [ha] at e
  rw [locP, eLP]
  field_simp
  linear_combination e

include hSF hV in
/-- **The computed place certificate passes.** -/
theorem cert_check (h : PtsOK P ζf) : (cert P ζf j₀).check P.Fc P.n = true := by
  classical
  refine assemble_check P.Fc P.n ?_ ?_ ?_
  · intro L hL
    obtain ⟨ac, hac, rfl⟩ := List.mem_map.mp hL
    obtain ⟨Φ, ha, hF⟩ := exists_fits hV.mon hV.deg _ _ (hV.certs _ hac)
    have hz : IsPrimitiveRoot (ζf ac) Φ.N := by rw [hF.N]; exact h.ζ ac hac
    rw [locP, PlComp.locR, ← ha]
    exact hF.locOf_OK hz _ _ (by rw [ha]; exact txP_M P (N_pos P hV hac) (h.M ac hac))
  · have e : (locs P ζf j₀).map (·.α) = P.pts.map Prod.fst := by
      simp [locs, locP, PlComp.locR, PlComp.locOf]
    rw [e]; exact h.nd
  · rw [locs_length]
    have hres := sum_resOf S P hSF hV ζf (txP P) h.nd h.inf0 h.ζ
      (fun ac hac ↦ txP_M P (N_pos P hV hac) (h.M ac hac))
      (fun ac hac ↦ by
        have := txP_ge P (N_pos P hV hac) (h.M ac hac); have := N_pos P hV hac; omega)
    have hc := congrArg (coord j₀) hres
    rw [map_zero, map_sum] at hc
    have hq : ∑ j : Fin P.pts.length, ((P.pts[j].2.N : ℚ))⁻¹ *
        ∑ k ∈ Finset.range P.n, coord j₀ (resP P ζf (txP P) P.pts[j] k) = 0 := by
      rw [← hc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_sum, ← smul_eq_mul, ← map_smul, Rat.smul_def]
      push_cast; rfl
    have hsum : ((∑ j ∈ Finset.range P.pts.length, ((locs P ζf j₀).getD j locDef).Γ.sum : ℕ) : ℚ) =
        ((cΓ P ζf j₀ * P.n : ℕ) : ℚ) := by
      rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun j ↦
        ((((locs P ζf j₀).getD j locDef).Γ.sum : ℕ) : ℚ))]
      simp only [locs_getD P ζf j₀ _ (Fin.is_lt _)]
      simp only [Fin.getElem_fin] at hq
      rw [Finset.sum_congr rfl fun j _ ↦ locP_sum P ζf j₀ S hSF hV h (List.getElem_mem j.2),
        Finset.sum_add_distrib, ← Finset.mul_sum, hq, mul_zero, zero_add, cΓ,
        ← Fin.sum_univ_fun_getElem]
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    exact_mod_cast hsum

end Check

end PlCert

end Curves
