import VerifiedRisch.T3LiftFam

/-!
# T3c (6): the precisions of the lifted place certificates

For the place certificates `cert (liftP P t)` of the lifted problems:

* `cert_pl_mem`: every place entry is a computed place series `yF π` with precision
  `mOf π − dmax` (so `pp ≤ |py|`, `cert_pp_le`);
* **`lift_pp_gt`**: the place precisions exceed `t`;
* **`lift_tp`**: the test precisions are those of `t = 0` plus `t`.
-/

open Polynomial

namespace Curves

open CPoly Sup EllQuad.QCoords

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

namespace PlCert

variable (P : CurveProb F) (ζf : F × BranchCert F → F) (j₀ : Fin (dim F))

/-- The place entries of the computed certificate. -/
lemma cert_pl_mem : ∀ x ∈ (cert P ζf j₀).pl, ∃ ac ∈ P.pts,
    ∃ π ∈ PlComp.reps P.Fc P.n ac.1 ac.2 (ζf ac),
      x.2.2.1 = PlComp.yF P.Fc P.n ac.1 ac.2 (ζf ac) π ∧
      x.2.2.2 = PlComp.mOf P.Fc P.n ac.1 ac.2 (ζf ac) π - PlComp.dmax P.Fc P.n ac.1 ac.2 := by
  intro x hx
  simp only [cert, assemble, List.mem_flatten, plBlocks, List.mem_map, List.mem_range] at hx
  obtain ⟨_, ⟨j, hj, rfl⟩, hx⟩ := hx
  rw [locs_length] at hj
  rw [locs_getD P ζf j₀ j hj] at hx
  simp only [LocPlaces.placeList, locP, PlComp.locR, PlComp.locOf, List.map_map, List.mem_map,
    Function.comp_apply] at hx
  obtain ⟨π, hπ, rfl⟩ := hx
  exact ⟨P.pts[j], List.getElem_mem hj, π, hπ, rfl, rfl⟩

lemma cert_pp_le : ∀ π < (cert P ζf j₀).pl.length,
    (cert P ζf j₀).pp π ≤ ((cert P ζf j₀).py π).length := by
  intro π hπ
  obtain ⟨ac, -, ρ, -, h1, h2⟩ := cert_pl_mem P ζf j₀ _ (List.getElem_mem hπ)
  simp only [PlaceCert.pp, PlaceCert.py, List.getD_eq_getElem _ _ hπ, h1, h2, PlComp.yF,
    List.length_map, List.length_range]
  omega

lemma cert_tp_getD {j : ℕ} (hj : j < P.pts.length) :
    (cert P ζf j₀).tp.getD j 0 =
      PlComp.dmax P.Fc P.n P.pts[j].1 P.pts[j].2 + 1 + txP P P.pts[j] := by
  simp only [cert, assemble]
  rw [List.getD_eq_getElem _ _ (by simpa [locs_length] using hj), List.getElem_map]
  simp [locs, locP, PlComp.locR, PlComp.locOf]

variable {P} (hV : P.ValidFacts) (h : PtsOK P ζf) (t : ℕ)
include hV h

omit [CharZero F] [EllQuad.QCoords F] in
lemma txP_lift {ac : F × BranchCert F} (hac : ac ∈ P.pts) :
    txP (liftP P t) (liftAC P.Fc P.n t ac) = txP P ac + t := by
  have hN := N_pos P hV hac
  have hd := div_ge P hN (h.M ac hac)
  change (ac.2.prec + ac.2.N * t) / ac.2.N -
    (2 * PlComp.dmax P.Fc P.n ac.1 (liftAC P.Fc P.n t ac).2 + 3) = txP P ac + t
  rw [dmax_lift t hV hac, mul_comm, Nat.add_mul_div_right _ _ hN, txP]
  omega

/-- **The test precisions grow with `t`.** -/
lemma lift_tp {j : ℕ} (hj : j < P.pts.length) :
    (cert (liftP P t) ζf j₀).tp.getD j 0 = (cert (liftP P 0) ζf j₀).tp.getD j 0 + t := by
  have hj' : ∀ s, j < (liftP P s).pts.length := fun s ↦ by simpa [liftP] using hj
  rw [cert_tp_getD _ ζf j₀ (hj' t), cert_tp_getD _ ζf j₀ (hj' 0)]
  have hm : ∀ s, (liftP P s).pts[j]'(hj' s) = liftAC P.Fc P.n s P.pts[j] := fun s ↦ by
    simp [liftP]
  have hac := List.getElem_mem hj
  rw [hm, hm]
  rw [txP_lift ζf hV h t hac, txP_lift ζf hV h 0 hac]
  change PlComp.dmax P.Fc P.n P.pts[j].1 (liftAC P.Fc P.n t P.pts[j]).2 + 1 + _ =
    PlComp.dmax P.Fc P.n P.pts[j].1 (liftAC P.Fc P.n 0 P.pts[j]).2 + 1 + _ + t
  rw [dmax_lift t hV hac, dmax_lift 0 hV hac]
  omega

/-- **The place precisions of `cert (liftP P t)` exceed `t`.** -/
lemma lift_pp_gt (hζf : ZetaOK ζf) :
    ∀ π < (cert (liftP P t) ζf j₀).pl.length, t < (cert (liftP P t) ζf j₀).pp π := by
  intro π hπ
  obtain ⟨ac', hac', ρ, hρ, -, h2⟩ := cert_pl_mem (liftP P t) ζf j₀ _ (List.getElem_mem hπ)
  simp only [PlaceCert.pp, List.getD_eq_getElem _ _ hπ, h2]
  obtain ⟨ac, hac, rfl⟩ := List.mem_map.mp hac'
  obtain ⟨Φ, ha, hF, hF'⟩ := fits_lift t hV hac
  have hz : IsPrimitiveRoot (ζf (liftAC P.Fc P.n t ac)) Φ.N := by
    rw [hζf (liftAC P.Fc P.n t ac) ac rfl rfl, hF.N]; exact h.ζ ac hac
  have hN := N_pos P hV hac
  have hd := div_ge P hN (h.M ac hac)
  change ρ ∈ PlComp.reps P.Fc P.n ac.1 (liftAC P.Fc P.n t ac).2 _ at hρ
  change t < PlComp.mOf P.Fc P.n ac.1 (liftAC P.Fc P.n t ac).2 _ ρ -
    PlComp.dmax P.Fc P.n ac.1 (liftAC P.Fc P.n t ac).2
  rw [dmax_lift t hV hac]
  rw [← ha] at hρ ⊢
  have hk := SplitFibre.lt_of_mem_reps hF' hz hρ
  have hper := hF'.per_eq hz ⟨ρ, hk⟩
  have hle := SplitFibre.period_le_N hF' hz ⟨ρ, hk⟩
  have hpos := Φ.period_pos hz ⟨ρ, hk⟩
  simp only at hper
  set e := Φ.period hz ⟨ρ, hk⟩
  have hs : PlComp.sOf P.Fc P.n Φ.a (liftAC P.Fc P.n t ac).2 (ζf (liftAC P.Fc P.n t ac)) ρ =
      ac.2.N / e := by
    rw [PlComp.sOf, hper]; rfl
  have hs1 : 0 < ac.2.N / e := Nat.div_pos (by change e ≤ ac.2.N at hle; exact hle) hpos
  have hs2 : ac.2.N / e ≤ ac.2.N := Nat.div_le_self _ _
  have hm : (ac.2.prec + ac.2.N * t) / ac.2.N ≤ (ac.2.prec + ac.2.N * t) / (ac.2.N / e) :=
    Nat.div_le_div_left hs2 hs1
  rw [mul_comm, Nat.add_mul_div_right _ _ hN] at hm
  unfold PlComp.mOf
  rw [hs, ha]
  change t < (ac.2.prec + ac.2.N * t) / (ac.2.N / e) - PlComp.dmax P.Fc P.n ac.1 ac.2
  rw [mul_comm ac.2.N t]
  omega

end PlCert

end Curves
