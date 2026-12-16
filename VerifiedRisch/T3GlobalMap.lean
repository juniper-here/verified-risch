import RischTragerBronstein.Torsion.PrimeCertExist3
import RischTragerBronstein.Torsion.BaseExist2
import RischTragerBronstein.Torsion.ValidBase
import RischTragerBronstein.Curves.CoverComplete

/-!
# T3c (8): global certificates under a field embedding

For the halting proof of the base-point search modulo `p`, the base fibres live in a larger
number field. A field embedding `ι : F →+* F'` carries a global certificate along
(`GlobalCert.mapR`), and a passing `globalCheck` stays passing (`globalCheck_mapR`):

* the cover polynomial `G` is recomputed over `F'`, and equals the image of the old one as a
  polynomial (`toPoly_G_mapR`, through RTB's `toPoly_discRC_map` and `toPoly_detC`); the cover
  check only sees the polynomial (`coverCheck_congr`);
* everything else is RTB's reduction lemma `ibCheck_pext` with the subring `⊤`, where all the
  unit conditions hold because `ι` is injective (`ibCheck_mapR`).
-/

open Polynomial

namespace Curves

open CPoly Sup

section Cover

variable {F : Type*} [Field F] [DecidableEq F]

/-- The cover check only depends on the polynomial. -/
lemma coverCheck_congr {P Q : CPoly F} (h : toPoly P = toPoly Q) (as : List F) :
    coverCheck P as = coverCheck Q as := by
  have key : ∀ {P Q : CPoly F}, toPoly P = toPoly Q → coverCheck P as = true →
      coverCheck Q as = true := fun {P Q} h hP ↦
    coverCheck_complete Q as (h ▸ coverCheck_ne_zero P as hP)
      (algebraMap F (AlgebraicClosure F)) fun z hz ↦ coverCheck_spec P as hP _ z (h ▸ hz)
  exact Bool.eq_iff_iff.mpr ⟨key h, key h.symm⟩

/-- The integral-basis check only sees the polynomial of `G`. -/
lemma ibCheck_congrG {Fc : BPoly F} {n k : ℕ} {I : IntBasisCert F} {G G' : CPoly F}
    (h : toPoly G = toPoly G') : ibCheck Fc n k I G = ibCheck Fc n k I G' := by
  simp only [ibCheck, coverCheck_congr h]

end Cover

section Map

variable {F F' : Type*} [Field F] [DecidableEq F] [Field F'] [DecidableEq F'] (ι : F →+* F')

omit [DecidableEq F] [DecidableEq F'] in
/-- `pext` along the whole field is the embedding. -/
lemma pext_top (x : F) : pext ⊤ (ι.comp (⊤ : Subring F).subtype) x = ι x := by
  rw [pext_of_mem (Subring.mem_top x)]; rfl

omit [DecidableEq F] [DecidableEq F'] in
lemma pext_top_fun : pext ⊤ (ι.comp (⊤ : Subring F).subtype) = ι := funext (pext_top ι)

/-- A branch certificate along `ι`. -/
def BranchCert.mapR (c : BranchCert F) : BranchCert F' := ⟨c.N, c.ys.map (·.map ι), c.prec⟩

/-- **A global certificate along `ι`.** -/
noncomputable def GlobalCert.mapR (T : GlobalCert F) : GlobalCert F' :=
  ⟨T.Fc.map (·.map ι), T.n, T.k, T.kD, T.I.mapP ι, ι T.aE, T.αL.map ι, T.yL.map (·.map ι),
    T.cΓ.map (BranchCert.mapR ι), T.ΓL, T.cdeg⟩

omit [DecidableEq F'] in
lemma sepUnit_top {ys : List (CPoly F)} {prec : ℕ} (h : sepCheck ys prec = true) :
    SepUnit (S := ⊤) (g := ι.comp (⊤ : Subring F).subtype) ys prec := by
  intro k l hkl hk hl
  simp only [sepCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true] at h
  rcases h k hk l hl with h | ⟨i, hi, hne⟩
  · exact absurd h hkl
  · exact ⟨i, hi, by rw [pext_top, pext_top]; exact fun e ↦ hne (ι.injective e)⟩

omit [DecidableEq F'] in
lemma ordUnit_top (P : CPoly F) : OrdUnit (⊤ : Subring F) (ι.comp (⊤ : Subring F).subtype) P :=
  fun h ↦ by rw [pext_top]; exact (map_ne_zero_iff ι ι.injective).mpr (getD_ordC P h)

/-- **The integral-basis check survives a field embedding.** -/
theorem ibCheck_mapR {Fc : BPoly F} {n k : ℕ} {I : IntBasisCert F} {G : CPoly F}
    (hDl : I.Dc.getLast? = some 1) (hU0 : infU0 I ≠ 0) (h : ibCheck Fc n k I G = true) :
    ibCheck (Fc.map (·.map ι)) n k (I.mapP ι) (G.map ι) = true := by
  have hm : ∀ x : F, x ∈ (⊤ : Subring F) := Subring.mem_top
  have hc := h
  simp only [ibCheck, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hp⟩, -⟩, hci⟩, -⟩ := hc
  have := ibCheck_pext (S := ⊤) (g := ι.comp (⊤ : Subring F).subtype)
    (fun _ _ _ _ ↦ hm _) (fun _ _ _ _ _ _ ↦ hm _) (fun _ _ ↦ hm _) (fun _ _ ↦ hm _) hDl
    (fun q hq ↦ by
      have hq' := hp q hq
      simp only [Bool.and_eq_true, certCheck] at hq'
      exact ⟨hm _, fun _ _ _ _ ↦ hm _, fun _ _ _ _ ↦ hm _, fun _ _ ↦ ordUnit_top ι _,
        sepUnit_top ι hq'.1.2, hm _⟩)
    (by
      simp only [certCheck, Bool.and_eq_true] at hci
      exact ⟨fun _ _ _ _ ↦ hm _, fun _ _ _ _ ↦ hm _, fun _ _ ↦ ordUnit_top ι _,
        sepUnit_top ι hci.2⟩)
    (hm _) hU0 (hm _) (fun _ _ ↦ Or.inr ⟨hm _, hm _⟩) h
  rwa [pext_top_fun] at this


section G

variable [CharZero F] [CharZero F']

omit [CharZero F] [CharZero F'] [DecidableEq F'] in
lemma natDegree_coeff_le_of_kF {Fc : BPoly F} {kD : ℕ}
    (h : ∀ j < Fc.length, (Fc.getD j []).length ≤ kD + 1) (i : ℕ) :
    ((toB Fc).coeff i).natDegree ≤ kD := by
  rw [coeff_toB]
  by_cases hi : i < Fc.length
  · by_cases h0 : toPoly (Fc.getD i []) = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · have := natDegree_toPoly_lt_length (Fc.getD i []) h0; have := h i hi; omega
  · rw [List.getD_eq_default _ _ (by omega)]; simp

/-- **The cover polynomial along `ι`** is the image of the old one. -/
lemma toPoly_G_mapR (T : GlobalCert F) (hT : GlobalFacts T) :
    toPoly (T.mapR ι).G = (toPoly T.G).map ι := by
  obtain ⟨-, hmon, hdeg, -⟩ := hT.shape
  have hk := natDegree_coeff_le_of_kF hT.kF
  simp only [GlobalCert.G, GlobalCert.mapR, IntBasisCert.mapP, CPoly.toPoly_mul,
    Polynomial.map_mul, toPoly_discRC_map ι T.Fc T.n T.kD hmon hdeg hk, toPoly_mapHom,
    toPoly_detC]
  congr 1
  rw [← coe_mapRingHom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  have hg : (T.I.Bc.map (·.map (·.map ι))).getD j [] = (T.I.Bc.getD j []).map (·.map ι) := by
    simpa using getD_map_list (·.map (·.map ι)) T.I.Bc [] j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_mapRingHom]
  rw [hg, toB_mapL, coeff_map, coe_mapRingHom]

omit [CharZero F] [CharZero F'] in
/-- The normalization check along `ι`. -/
lemma normCheck_mapP (n : ℕ) (I : IntBasisCert F) : normCheck n (I.mapP ι) = normCheck n I := by
  have hg : (I.mapP ι).Bc.getD 0 [] = (I.Bc.getD 0 []).map (·.map ι) := by
    simpa [IntBasisCert.mapP] using getD_map_list (·.map (·.map ι)) I.Bc [] 0
  have hinj : Function.Injective fun l : BPoly F ↦ l.map (·.map ι) :=
    List.map_injective_iff.mpr (List.map_injective_iff.mpr ι.injective)
  have he : ((I.mapP ι).Bc.getD 0 [] = [(I.mapP ι).Dc]) ↔ (I.Bc.getD 0 [] = [I.Dc]) := by
    rw [hg, show [(I.mapP ι).Dc] = [I.Dc].map (·.map ι) from rfl]; exact hinj.eq_iff
  simp only [normCheck, decide_eq_decide.mpr he]
  rfl

/-- **A passing global check survives a field embedding** (no points of `Γ` yet). -/
theorem globalCheck_mapR (T : GlobalCert F) (hT : T.globalCheck = true) (hαL : T.αL = []) :
    (T.mapR ι).globalCheck = true := by
  have hTf := globalCheck_spec hT
  have hinfN : 0 < T.I.infc.N := by
    have hib := hTf.ib
    simp only [ibCheckR, Bool.and_eq_true] at hib
    have hc := hib.1.2
    simp only [certCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.1
  have hib : ibCheck (T.mapR ι).Fc (T.mapR ι).n (T.mapR ι).k (T.mapR ι).I (T.mapR ι).G =
      true := by
    rw [ibCheck_congrG ((toPoly_G_mapR ι T hTf).trans (toPoly_mapHom ι T.G).symm)]
    exact ibCheck_mapR ι hTf.Dlast (infU0_ne_zero T.I hTf.Dlast hinfN) (globalCheck_ib hT)
  have hpt := hTf.pt
  rw [hαL] at hpt
  simp only [GlobalCert.ptCheck, Bool.and_eq_true, decide_eq_true_eq, List.length_nil,
    List.length_eq_zero_iff] at hpt
  obtain ⟨⟨⟨hyL, hcΓ⟩, -⟩, -⟩ := hpt
  have hΓl := hTf.Γl
  have hsum := hTf.sum
  have hkF := hTf.kF
  have hDl := hTf.Dlast
  simp only [GlobalCert.globalCheck, Bool.and_eq_true, decide_eq_true_eq, hib, true_and,
    and_assoc, List.all_eq_true, List.mem_range]
  refine ⟨?_, ?_, fun j hj ↦ ?_, ?_, ?_, ?_⟩
  · exact (normCheck_mapP ι T.n T.I).trans hTf.norm
  · simp only [GlobalCert.mapR, IntBasisCert.mapP, List.getLast?_map, hDl, Option.map_some,
      map_one]
  · simp only [GlobalCert.mapR, List.length_map] at hj ⊢
    have hg := getD_map_list (·.map ι) T.Fc [] j
    simp only [List.map_nil] at hg
    rw [hg, List.length_map]; exact hkF j hj
  · simp [GlobalCert.mapR, GlobalCert.ptCheck, hαL, hyL, hcΓ]
  · simpa [GlobalCert.mapR] using hΓl
  · simpa [GlobalCert.mapR] using hsum

end G

end Map

end Curves
