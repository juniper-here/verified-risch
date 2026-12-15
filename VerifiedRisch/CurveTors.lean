import VerifiedRisch.CurveCert
import RischTragerBronstein.Torsion.CertExistsTors
import VerifiedRisch.CurveValid

/-!
# Certificates over a number field: the run of one certificate, and the torsion case

* `CertExistsKN`, `certExistsK_of_run`: a passing run of RTB's checker after `θ ↦ r` is a certificate;
* `certExistsK_of_tors`: when every residue coordinate is torsion on some model of the curve,
  certificates exist (RTB's witnesses `witCheck_of_tors` at raised precisions `raise_valid`).
-/

open Polynomial IntermediateField EllQuad.QCoords

namespace CurveNF

open CPoly Sup NFC Curves

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- Certificates without the Möbius option: a passing run of RTB's checker after `θ ↦ r`. -/
def CertExistsKN (P0 : CurveProb (NF f)) : Prop :=
  ∃ (M : CPoly ℚ) (hM : Kron.irredQ M = true),
    haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
    ∃ (r : NF M) (hr : aeval r (toPoly f) = 0) (pts : List (NF M × BranchCert (NF M)))
      (inf : BranchCert (NF M)) (ws : List (LogWit (NF M))) (twps : List (TorsWitP (NF M))),
      (decideLogTP (redAtM M) (P0.baseChange (embC f M hr) P0.k pts inf) ws [] twps).isSome

/-- A certificate without the Möbius option is a certificate. -/
lemma certExistsK_of_N {P0 : CurveProb (NF f)} (h : CertExistsKN f P0) : CertExistsK f P0 := by
  obtain ⟨M, hM, r, hr, pts, inf, ws, twps, h⟩ := h
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  refine ⟨⟨⟨M, hM⟩, r, (pts, inf, ws, twps, none)⟩, ?_⟩
  have hr0 : EllQuad.evalQK f r = 0 := by rw [EllQuad.evalQK_eq]; exact hr
  unfold CertK.run
  simp only [hr0, ↓reduceDIte]
  exact h

/-- A passing run of the checker after the base change `θ ↦ r` is a certificate. -/
lemma certExistsK_of_run (P0 : CurveProb (NF f)) (M : CPoly ℚ) (hM : Kron.irredQ M = true)
    [Fact (Irreducible (toPoly M))] {r : NF M} (hr : aeval r (toPoly f) = 0)
    (pts : List (NF M × BranchCert (NF M))) (inf : BranchCert (NF M)) (ws : List (LogWit (NF M)))
    (twps : List (TorsWitP (NF M)))
    (h : (decideLogTP (redAtM M) (P0.baseChange (embC f M hr) P0.k pts inf) ws [] twps).isSome) :
    CertExistsKN f P0 :=
  ⟨M, hM, r, hr, pts, inf, ws, twps, h⟩

section Tors

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
  [Field K] [CharZero K] [Algebra C K] [IsAlgClosed K]

/-- **Certificates exist when every residue coordinate is torsion** on some model of the curve. -/
theorem certExistsK_of_tors (P0 : CurveProb (NF f)) (M : CPoly ℚ) (hM : Kron.irredQ M = true)
    [Fact (Irreducible (toPoly M))] {r : NF M} (hr : aeval r (toPoly f) = 0)
    (pts : List (NF M × BranchCert (NF M))) (inf : BranchCert (NF M))
    (hvalid : (P0.baseChange (embC f M hr) P0.k pts inf).valid = true)
    (S : CurveData C L) (ψ₀ : NF M →+* C)
    (hSF : S.F = (toB (P0.baseChange (embC f M hr) P0.k pts inf).Fc).map (mapRingHom ψ₀))
    (hT : ∀ j : Fin (dim (NF M)), ∃ m, 0 < m ∧ ∃ Λ : K →ₗ[ℚ] ℚ,
      (∀ s : NF M, Λ (algebraMap C K (ψ₀ s)) = coord j s) ∧ ∃ w : C⟮S.x⟯⟮S.y⟯, w ≠ 0 ∧
        S.TorsOrdStd (P0.baseChange (embC f M hr) P0.k pts inf) ψ₀ m w Λ) :
    CertExistsKN f P0 := by
  set φ := embC f M hr
  set P := P0.baseChange φ P0.k pts inf with hP
  obtain ⟨ws, B, hws⟩ := S.witCheck_of_tors P ψ₀ hSF (P.valid_spec hvalid) hT
  obtain ⟨P', hFc, hn, hk, hA, hD, -, hpts, hB, hBi, hinfN, hv'⟩ := raise_valid P hvalid B
  have hP' : P' = P0.baseChange φ P0.k P'.pts P'.inf := by
    obtain ⟨Fc', n', k', A', D', pts', inf'⟩ := P'
    simp only at hFc hn hk hA hD
    subst hFc hn hk hA hD
    rfl
  have hwc := hws P' hFc hn hk hA hD hpts hinfN (P'.valid_spec hv') hB hBi
  refine certExistsK_of_run f P0 M hM hr P'.pts P'.inf ws [] ?_
  rw [← hP']
  exact decideLogTP_isSome _ _ _ _ _ (decideLog_isSome P' ws hv' hwc)

end Tors

end CurveNF
