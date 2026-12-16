import VerifiedRisch.T3LiftCert
import VerifiedRisch.T3PlRef
import VerifiedRisch.T3PlCert

/-!
# T3c (5): the lifted problems

`liftP P t` replaces each special branch certificate `c` of `P` by `liftCert … c (prec + N t)`
(the roots lifted by Newton steps; `T3LiftCert`), so the test slack `txP` grows by `t`.

* `certCheck_lift`: the lifted certificates pass RTB's certificate check;
* **`liftP_valid`**: `liftP P t` is valid when `P` is;
* `liftP_ptsOK`: the margin and the roots of unity carry over (for `ζf` depending only on the
  point and the ramification).
-/

open Polynomial

namespace Curves

open CPoly Sup EllQuad.QCoords

variable {F : Type*} [Field F] [DecidableEq F]

/-- The lifted certificate of a special point. -/
def liftAC (Fc : BPoly F) (n t : ℕ) (ac : F × BranchCert F) : F × BranchCert F :=
  (ac.1, liftCert Fc n ac.1 ac.2 (ac.2.prec + ac.2.N * t))

/-- **The lifted problem.** -/
def liftP (P : CurveProb F) (t : ℕ) : CurveProb F :=
  { P with pts := P.pts.map (liftAC P.Fc P.n t) }

lemma liftCert_N (Fc : BPoly F) (n : ℕ) (a : F) (c : BranchCert F) (L : ℕ) :
    (liftCert Fc n a c L).N = c.N := rfl

lemma liftCert_prec (Fc : BPoly F) (n : ℕ) (a : F) (c : BranchCert F) (L : ℕ) :
    (liftCert Fc n a c L).prec = L := rfl

lemma liftCert_length (Fc : BPoly F) (n : ℕ) (a : F) (c : BranchCert F) (L : ℕ) :
    (liftCert Fc n a c L).ys.length = n := by simp [liftCert]

/-- A fitting certificate passes the certificate check. -/
lemma SplitFibre.Fits.certCheck {Fc : BPoly F} {n : ℕ}
    {Φ : SplitFibre (C := F) (K := F) (Gid Fc) n} {c : BranchCert F} (hF : Φ.Fits c)
    (hl : c.ys.length = n) : certCheck Fc n Φ.a c = true := by
  simp only [Curves.certCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hF.N ▸ Φ.hN, hl⟩, fun y hy ↦ ?_⟩, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    have h := hF.rc ⟨k, hl ▸ hk⟩
    rw [List.getD_eq_getElem _ _ hk] at h
    rw [← hF.N]
    exact h
  · simp only [sepCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true]
    intro k hk l hl'
    by_cases hkl : k = l
    · exact Or.inl hkl
    · right
      have hn : 0 < n := by omega
      obtain ⟨j, hj, hne⟩ := hF.sep ⟨k, hl ▸ hk⟩ ⟨l, hl ▸ hl'⟩ fun e ↦ hkl (congrArg Fin.val e)
      have hlt := hF.dmax_lt hn
      refine ⟨j, by omega, ?_⟩
      rwa [← hF.coeff ⟨k, hl ▸ hk⟩ (by omega), ← hF.coeff ⟨l, hl ▸ hl'⟩ (by omega)]

lemma certCheck_lift {Fc : BPoly F} {n : ℕ} (hmon : (toB Fc).Monic)
    (hn : (toB Fc).natDegree = n) {a : F} {c : BranchCert F} (h : certCheck Fc n a c = true)
    {L : ℕ} (hL : c.prec ≤ L) : certCheck Fc n a (liftCert Fc n a c L) = true := by
  obtain ⟨Φ, rfl, hF⟩ := exists_fits hmon hn a c h
  exact (hF.lifted hL).certCheck (liftCert_length _ _ _ _ _)

lemma liftP_fst (P : CurveProb F) (t : ℕ) :
    (liftP P t).pts.map Prod.fst = P.pts.map Prod.fst := by
  simp [liftP, liftAC, Function.comp_def]

/-- **The lifted problem is valid.** -/
theorem liftP_valid {P : CurveProb F} (hV : P.ValidFacts) (t : ℕ) : (liftP P t).ValidFacts := by
  have hfst := liftP_fst P t
  refine ⟨hV.n_pos, hV.mon, hV.deg, hV.mon', hV.deg', hV.okF, hV.kF, hV.infN, ?_, hV.certInf,
    hV.D0, ?_, ?_, hV.sb, hV.sf, hV.R0l, hV.Dl, hV.okA, hV.len, hV.last⟩
  · intro ac' hac'
    obtain ⟨ac, hac, rfl⟩ := List.mem_map.mp hac'
    exact certCheck_lift hV.mon hV.deg (hV.certs ac hac) (Nat.le_add_right _ _)
  · rw [hfst]; exact hV.cover
  · intro ac' hac'
    obtain ⟨ac, hac, rfl⟩ := List.mem_map.mp hac'
    obtain ⟨h1, h2, h3, h4⟩ := hV.prec ac hac
    refine ⟨?_, ?_, h3, h4⟩
    · exact lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    · change P.mufFin ac.1 ac.2.N < ac.2.prec + ac.2.N * t + ac.2.N
      omega

variable [CharZero F] [EllQuad.QCoords F]

namespace PlCert

variable (P : CurveProb F) (ζf : F × BranchCert F → F) (j₀ : Fin (dim F)) (t : ℕ)

/-- The roots of unity only depend on the point and the ramification. -/
def ZetaOK : Prop := ∀ ac ac' : F × BranchCert F, ac.1 = ac'.1 → ac.2.N = ac'.2.N → ζf ac = ζf ac'

variable {P} (hV : P.ValidFacts)
include hV

omit [CharZero F] [EllQuad.QCoords F] in
lemma fits_lift {ac : F × BranchCert F} (hac : ac ∈ P.pts) :
    ∃ Φ : SplitFibre (C := F) (K := F) (Gid P.Fc) P.n, Φ.a = ac.1 ∧ Φ.Fits ac.2 ∧
      Φ.Fits (liftAC P.Fc P.n t ac).2 := by
  obtain ⟨Φ, ha, hF⟩ := exists_fits hV.mon hV.deg _ _ (hV.certs _ hac)
  have h := hF.lifted (L := ac.2.prec + ac.2.N * t) (Nat.le_add_right _ _)
  rw [ha] at h
  exact ⟨Φ, ha, hF, h⟩

omit [CharZero F] [EllQuad.QCoords F] in
lemma dmax_lift {ac : F × BranchCert F} (hac : ac ∈ P.pts) :
    PlComp.dmax P.Fc P.n ac.1 (liftAC P.Fc P.n t ac).2 = PlComp.dmax P.Fc P.n ac.1 ac.2 := by
  obtain ⟨Φ, ha, hF, hF'⟩ := fits_lift t hV hac
  rw [← ha]; exact hF.dmax_eq2 hF'

omit [CharZero F] [EllQuad.QCoords F] in
lemma resOK {ac : F × BranchCert F} (h : PtsOK P ζf) (hac : ac ∈ P.pts) :
    PlComp.ResOK P P.Fc P.n ac.1 ac.2 (txP P ac) :=
  ⟨txP_M P (N_pos P hV hac) (h.M ac hac),
    by have := txP_ge P (N_pos P hV hac) (h.M ac hac); have := N_pos P hV hac; omega,
    (hV.prec _ hac).2.2.2⟩

omit [CharZero F] [EllQuad.QCoords F] in
/-- **The lifted problem keeps the hypotheses on the special points.** -/
theorem liftP_ptsOK (h : PtsOK P ζf) (hζf : ZetaOK ζf) : PtsOK (liftP P t) ζf := by
  refine ⟨by rw [liftP_fst]; exact h.nd, h.inf0, fun ac' hac' ↦ ?_, fun ac' hac' ↦ ?_⟩
  · obtain ⟨ac, hac, rfl⟩ := List.mem_map.mp hac'
    rw [hζf (liftAC P.Fc P.n t ac) ac rfl rfl]; exact h.ζ ac hac
  · obtain ⟨ac, hac, rfl⟩ := List.mem_map.mp hac'
    change ac.2.N * (2 * PlComp.dmax P.Fc P.n ac.1 (liftAC P.Fc P.n t ac).2 + 3 +
      P.mufFin ac.1 ac.2.N) ≤ ac.2.prec + ac.2.N * t
    rw [dmax_lift t hV hac]
    exact (h.M ac hac).trans (Nat.le_add_right _ _)

omit [CharZero F] [EllQuad.QCoords F] in
/-- The fibre data of a special point and its lift. -/
lemma lift_data (h : PtsOK P ζf) (hζf : ZetaOK ζf) {ac : F × BranchCert F} (hac : ac ∈ P.pts) :
    ∃ Φ : SplitFibre (C := F) (K := F) (Gid P.Fc) P.n, Φ.a = ac.1 ∧ Φ.Fits ac.2 ∧
      Φ.Fits (liftAC P.Fc P.n t ac).2 ∧ IsPrimitiveRoot (ζf ac) Φ.N ∧
      PlComp.ResOK P P.Fc P.n ac.1 ac.2 (txP P ac) ∧
      PlComp.ResOK P P.Fc P.n ac.1 (liftAC P.Fc P.n t ac).2
        (txP (liftP P t) (liftAC P.Fc P.n t ac)) ∧
      ζf (liftAC P.Fc P.n t ac) = ζf ac := by
  obtain ⟨Φ, ha, hF, hF'⟩ := fits_lift t hV hac
  refine ⟨Φ, ha, hF, hF', by rw [hF.N]; exact h.ζ ac hac, resOK ζf hV h hac,
    resOK ζf (liftP_valid hV t) (liftP_ptsOK ζf t hV h hζf) (List.mem_map.mpr ⟨ac, hac, rfl⟩),
    hζf (liftAC P.Fc P.n t ac) ac rfl rfl⟩

section Ref

variable {C E : Type*} [Field C] [CharZero C] [Field E] [CharZero E] [Algebra C E]
  (S : CurveData C E) {ψ₀ : F →+* C} (hSF : S.F = (toB P.Fc).map (mapRingHom ψ₀))
  (h : PtsOK P ζf) (hζf : ZetaOK ζf)
include hSF h hζf

lemma sP_lift : sP (liftP P t) ζf j₀ = sP P ζf j₀ := by
  unfold sP
  simp only [liftP, List.map_map]
  congr 1
  refine List.map_congr_left fun ac hac ↦ ?_
  obtain ⟨Φ, ha, hF, hF', hz, h1, h2, hz'⟩ := lift_data ζf t hV h hζf hac
  simp only [Function.comp_apply, hz']
  obtain ⟨a, c⟩ := ac
  simp only at ha
  subst ha
  exact hF.denOf_eq2 hF' hz _ _ S P hSF rfl hV h1 h2 j₀

lemma cΓ_lift : cΓ (liftP P t) ζf j₀ = cΓ P ζf j₀ := by
  unfold cΓ eLP
  rw [sP_lift ζf j₀ t hV S hSF h hζf]
  simp only [liftP, List.map_map]
  congr 1
  refine List.map_congr_left fun ac hac ↦ ?_
  obtain ⟨Φ, ha, hF, hF', hz, h1, h2, hz'⟩ := lift_data ζf t hV h hζf hac
  simp only [Function.comp_apply, hz']
  obtain ⟨a, c⟩ := ac
  simp only at ha
  subst ha
  exact hF.eLOf_eq2 hF' hz _ _ S P hSF rfl hV h1 h2 j₀ _

/-- **The local data of the lifted problem refine those of the problem.** -/
theorem locs_lift : List.Forall₂ LocRef (locs (liftP P t) ζf j₀) (locs P ζf j₀) := by
  unfold locs locP
  rw [sP_lift ζf j₀ t hV S hSF h hζf]
  simp only [liftP, List.map_map]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro ac hac
  obtain ⟨Φ, ha, hF, hF', hz, h1, h2, hz'⟩ := lift_data ζf t hV h hζf hac
  simp only [Function.comp_apply, hz']
  obtain ⟨a, c⟩ := ac
  simp only at ha
  subst ha
  exact hF.locR_ref2 hF' hz _ _ S P hSF rfl hV h1 h2 j₀ _ (Nat.le_add_right _ _)

/-- **The place certificate of the lifted problem refines that of the problem**: same fibres,
roots, multiplicities and degree, longer place series. -/
theorem cert_lift :
    (cert (liftP P t) ζf j₀).fib = (cert P ζf j₀).fib ∧
      (cert (liftP P t) ζf j₀).rt = (cert P ζf j₀).rt ∧
      (cert (liftP P t) ζf j₀).Γp = (cert P ζf j₀).Γp ∧
      (cert (liftP P t) ζf j₀).cΓ = (cert P ζf j₀).cΓ ∧
      (cert (liftP P t) ζf j₀).pl.length = (cert P ζf j₀).pl.length ∧
      ∀ π < (cert P ζf j₀).pl.length,
        (cert (liftP P t) ζf j₀).pj π = (cert P ζf j₀).pj π ∧
        (cert (liftP P t) ζf j₀).pe π = (cert P ζf j₀).pe π ∧
        (cert P ζf j₀).pp π ≤ (cert (liftP P t) ζf j₀).pp π ∧
        (cert P ζf j₀).py π <+: (cert (liftP P t) ζf j₀).py π := by
  unfold cert
  rw [cΓ_lift ζf j₀ t hV S hSF h hζf]
  exact assemble_refines (locs_lift ζf j₀ t hV S hSF h hζf) _

/-- **Larger lifts refine smaller ones.** -/
theorem locs_lift2 {t t' : ℕ} (htt : t ≤ t') :
    List.Forall₂ LocRef (locs (liftP P t') ζf j₀) (locs (liftP P t) ζf j₀) := by
  unfold locs locP
  rw [sP_lift ζf j₀ t hV S hSF h hζf, sP_lift ζf j₀ t' hV S hSF h hζf]
  simp only [liftP, List.map_map]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro ac hac
  obtain ⟨Φ, ha, hF, hF1, hz, -, h1, hz1⟩ := lift_data ζf t hV h hζf hac
  have hF2 := hF.lifted (L := ac.2.prec + ac.2.N * t') (Nat.le_add_right _ _)
  have h2 := (lift_data ζf t' hV h hζf hac).choose_spec
  obtain ⟨-, -, -, -, -, h2, hz2⟩ := h2
  simp only [Function.comp_apply, hz1, hz2]
  obtain ⟨a, c⟩ := ac
  simp only at ha
  subst ha
  exact hF1.locR_ref2 hF2 hz _ _ S P hSF rfl hV h1 h2 j₀ _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ htt) _)

/-- **The lifted place certificates form a refining family.** -/
theorem cert_lift2 {t t' : ℕ} (htt : t ≤ t') :
    (cert (liftP P t') ζf j₀).fib = (cert (liftP P t) ζf j₀).fib ∧
      (cert (liftP P t') ζf j₀).rt = (cert (liftP P t) ζf j₀).rt ∧
      (cert (liftP P t') ζf j₀).Γp = (cert (liftP P t) ζf j₀).Γp ∧
      (cert (liftP P t') ζf j₀).cΓ = (cert (liftP P t) ζf j₀).cΓ ∧
      (cert (liftP P t') ζf j₀).pl.length = (cert (liftP P t) ζf j₀).pl.length ∧
      ∀ π < (cert (liftP P t) ζf j₀).pl.length,
        (cert (liftP P t') ζf j₀).pj π = (cert (liftP P t) ζf j₀).pj π ∧
        (cert (liftP P t') ζf j₀).pe π = (cert (liftP P t) ζf j₀).pe π ∧
        (cert (liftP P t) ζf j₀).pp π ≤ (cert (liftP P t') ζf j₀).pp π ∧
        (cert (liftP P t) ζf j₀).py π <+: (cert (liftP P t') ζf j₀).py π := by
  unfold cert
  rw [cΓ_lift ζf j₀ t hV S hSF h hζf, cΓ_lift ζf j₀ t' hV S hSF h hζf]
  exact assemble_refines (locs_lift2 ζf j₀ hV S hSF h hζf htt) _

end Ref

end PlCert

end Curves
