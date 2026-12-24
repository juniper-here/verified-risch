import VerifiedRisch.R2LogHaltG0
import VerifiedRisch.R2LogPartT
import VerifiedRisch.R2LogHaltPts
import VerifiedRisch.T3PlTors

/-!
# N7b halting, step 7: the checks of `certOK` pass for the lifted problem
-/

open Polynomial

namespace Curves

open CPoly Sup EllQuad.QCoords

section Valid

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]

/-- **The lifted problem passes `valid`.** -/
theorem liftP_valid_bool {P : CurveProb F} (hV : P.valid = true) (t : ℕ) :
    (liftP P t).valid = true := by
  have hF := P.valid_spec hV
  have hfst := liftP_fst P t
  simp only [CurveProb.valid, Bool.and_eq_true, and_assoc] at hV ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hV
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10, h11, ?_, ?_, h14, h15, h16, h17, h18⟩
  · simp only [liftP, List.all_eq_true, List.mem_map]
    rintro _ ⟨ac, hac, rfl⟩
    exact certCheck_lift hF.mon hF.deg (hF.certs ac hac) (Nat.le_add_right _ _)
  · have := hF.cover
    rw [← hfst] at this
    exact this
  · simp only [liftP, List.all_eq_true, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
    rintro _ ⟨ac, hac, rfl⟩
    obtain ⟨a1, a2, a3, a4⟩ := hF.prec ac hac
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact decide_eq_true (lt_of_lt_of_le a1 (Nat.le_add_right _ _))
    · refine decide_eq_true ?_
      change P.mufFin ac.1 ac.2.N < ac.2.prec + ac.2.N * t + ac.2.N
      omega
    · exact decide_eq_true a3
    · exact decide_eq_true a4

end Valid

lemma liftP_Fc {F : Type*} [Field F] [DecidableEq F] (P : CurveProb F) (t : ℕ) :
    (liftP P t).Fc = P.Fc := rfl

lemma fE_liftP {F : Type*} [Field F] [DecidableEq F] {C E : Type*} [Field C] [Field E]
    [Algebra C E] (S : CurveData C E) (P : CurveProb F) (t : ℕ) (ψ : F →+* C) :
    S.fE (liftP P t) ψ = S.fE P ψ := rfl

end Curves

namespace VerifiedRisch.R2

open CPoly Sup Curves Puis NFC EllQuad.QCoords GPoly Ech

section CertOK

variable {α : Type*} {M : CPoly ℚ} [Fact (Irreducible (CPoly.toPoly M))]

lemma sum_getD_range (l : List ℕ) :
    ∑ j ∈ Finset.range l.length, l.getD j 0 = l.sum := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ, List.sum_append,
      List.sum_singleton, ← ih]
    congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (Finset.mem_range.1 hj)]
    · simp [List.getD_eq_getElem?_getD]

variable {C E : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field E] [CharZero E] [Algebra C E]

/-- **`certOK` passes** for the lifted certificate, given the residue and cover facts. -/
theorem certOK_true (S : CurveData C E) {ψ₀ : NF M →+* C} (P : CurveProb (NF M))
    (hSF : S.F = (toB P.Fc).map (mapRingHom ψ₀)) (hvb : P.valid = true) (hV : P.ValidFacts)
    (ζf : NF M × BranchCert (NF M) → NF M) (hz : PlCert.ZetaOK ζf) (h : PlCert.PtsOK P ζf)
    (t : ℕ) (j₀ : Fin (dim (NF M))) (D : GPoly α) (rs : List α) (emb : α → NF M)
    (Tg : GlobalCert (NF M)) (hT1 : Tg.Fc = P.Fc) (hT2 : Tg.n = P.n)
    (hres : (PlCert.cert (liftP P t) ζf j₀).Facts Tg.Fc Tg.n →
      TorsResFactsP (liftP P t) Tg (PlCert.cert (liftP P t) ζf j₀)
        (((liftP P t).pts.map (PlCert.eLP (liftP P t) ζf j₀)).map fun e : ℕ ↦ (e : ℤ))
        (PlCert.sP (liftP P t) ζf j₀) j₀ →
      ∀ j < (PlCert.cert (liftP P t) ζf j₀).fib.length, ∀ k < Tg.n,
      (liftP P t).resFin ((PlCert.cert (liftP P t) ζf j₀).fα j)
        ((PlCert.cert (liftP P t) ζf j₀).fc j) ((PlCert.cert (liftP P t) ζf j₀).apx j k) /
          ((PlCert.cert (liftP P t) ζf j₀).fN j : NF M) = 0 ∨
      ∃ r ∈ rs, (liftP P t).resFin ((PlCert.cert (liftP P t) ζf j₀).fα j)
        ((PlCert.cert (liftP P t) ζf j₀).fc j) ((PlCert.cert (liftP P t) ζf j₀).apx j k) /
          ((PlCert.cert (liftP P t) ζf j₀).fN j : NF M) = emb r)
    (hcc : coverCheck (cvP emb D) (PlCert.cert (liftP P t) ζf j₀).αs = true) :
    certOK D rs emb (liftP P t) Tg (PlCert.cert (liftP P t) ζf j₀)
      ((liftP P t).pts.map (PlCert.eLP (liftP P t) ζf j₀)) (PlCert.sP (liftP P t) ζf j₀) j₀ =
      true := by
  classical
  have hV' := liftP_valid hV t
  have hSF' : S.F = (toB (liftP P t).Fc).map (mapRingHom ψ₀) := hSF
  have hP' := PlCert.liftP_ptsOK ζf t hV h hz
  have hT1' : Tg.Fc = (liftP P t).Fc := hT1
  have hT2' : Tg.n = (liftP P t).n := hT2
  have hchk := PlCert.cert_check (liftP P t) ζf j₀ S hSF' hV' hP'
  have htr := PlCert.cert_torsRes (liftP P t) ζf j₀ S hSF' hV' hP' Tg hT1' hT2'
  have hlen : (PlCert.cert (liftP P t) ζf j₀).fib.length = (liftP P t).pts.length := by
    simp [PlCert.cert, assemble, PlCert.locs]
  unfold certOK
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨liftP_valid_bool hvb t, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hcc⟩
  · rw [hT1, hT2]; exact hchk
  · convert htr using 2
    simp [PlCert.eLs, List.map_map, Function.comp_def]
  · rw [decide_eq_true_eq, hlen]
    have := sum_getD_range ((liftP P t).pts.map (PlCert.eLP (liftP P t) ζf j₀))
    rw [List.length_map] at this
    rw [this]; rfl
  · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true]
    intro j hj k hk
    have hchk' : (PlCert.cert (liftP P t) ζf j₀).check Tg.Fc Tg.n = true := by
      rw [hT1, hT2]; exact hchk
    have htr' : torsResCheckP (liftP P t) Tg (PlCert.cert (liftP P t) ζf j₀)
        (((liftP P t).pts.map (PlCert.eLP (liftP P t) ζf j₀)).map fun e : ℕ ↦ (e : ℤ))
        (PlCert.sP (liftP P t) ζf j₀) j₀ = true := by
      convert htr using 2
      simp [PlCert.eLs, List.map_map, Function.comp_def]
    rcases hres (PlaceCert.check_spec _ hchk') (torsResCheckP_spec htr') j hj k hk with h0 | ⟨r, hr, he⟩
    · exact Or.inl h0
    · exact Or.inr ⟨r, hr, he⟩

end CertOK

end VerifiedRisch.R2

namespace Curves

end Curves
