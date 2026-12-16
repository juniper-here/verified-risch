import VerifiedRisch.T3LiftFacts
import RischTragerBronstein.Torsion.NonTorsExist1

/-!
# T3c (7): one multiplier at a good prime for the lifted place certificates

Over a number field `ℚ[γ]/(M)`, the place certificates `Ds t = cert (liftP P t)` of the lifted
problems form a refining family (`cert_lift2`) whose place precisions exceed `t` and whose test
precisions grow by `t` (`lift_pp_gt`, `lift_tp`). So RTB's family lemmas apply: at a prime where
the base data and the place data of `Ds 0` are good (`GoodBase`, `GoodPl`, all large primes),

* **`prime_side_lift`**: the reduced prime certificate passes `primeCheck`, and one multiplier
  `m_p` makes every `Ds t` with `t` above `m_p s Γ_π + N_j μ_j` pass `PlaceCert.primeCheck`.

This replaces RTB's `prime_side`, which is stated for its noncomputable place certificate.
-/

open Polynomial EllQuad.QCoords

namespace Curves

open CPoly Sup

variable {M : CPoly ℚ} [Fact (Irreducible (toPoly M))]
variable {C L : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field L] [CharZero L] [Algebra C L]

namespace PlCert

/-- The lifted place certificates. -/
abbrev Ds (P : CurveProb (NFC.NF M)) (ζf : NFC.NF M × BranchCert (NFC.NF M) → NFC.NF M)
    (j₀ : Fin (dim (NFC.NF M))) (t : ℕ) : PlaceCert (NFC.NF M) :=
  cert (liftP P t) ζf j₀

variable (S : CurveData C L) {P : CurveProb (NFC.NF M)} {ψ : NFC.NF M →+* C}
  (hSF : S.F = (toB P.Fc).map (mapRingHom ψ)) (hV : P.ValidFacts)
  (ζf : NFC.NF M × BranchCert (NFC.NF M) → NFC.NF M) (j₀ : Fin (dim (NFC.NF M)))
  (h : PtsOK P ζf) (hζf : ZetaOK ζf)
include hSF hV h hζf

lemma Ds_facts (t : ℕ) : (Ds P ζf j₀ t).Facts P.Fc P.n :=
  PlaceCert.check_spec _
    (cert_check (liftP P t) ζf j₀ S hSF (liftP_valid hV t) (liftP_ptsOK ζf t hV h hζf))

omit [IsAlgClosed C] [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L] hSF hV h hζf in
lemma Ds_fib_length (t : ℕ) : (Ds P ζf j₀ t).fib.length = P.pts.length := by
  simp [Ds, cert, assemble, locs, liftP]

/-- **One multiplier at a good prime for the lifted place certificates**, for any prime
certificate `Pr` that passes `primeCheck` (the base search's output, or RTB's reduction). -/
theorem prime_side_lift' (T : GlobalCert (NFC.NF M)) (hTF : T.Fc = P.Fc) (hTn : T.n = P.n)
    (hglob : GlobalFacts T) (xs : List (NFC.NF M))
    (hpl : Char0Pl T.Fc T.n T.I.Dc xs (Ds P ζf j₀ 0))
    {p : ℕ} [Fact p.Prime] (R : RedFns p (NFC.NF M)) (hNF : NFRed p R) (φ : NFC.NF M →+* ℚ_[p])
    (hR : RedValid p R φ)
    (hM : toPoly M ∈ lifts (ratSub p).subtype) (hlc : (toPoly M).leadingCoeff⁻¹ ∈ ratSub p)
    (Pr : PrimeCert p) (hprim : primeCheck R T Pr = true) (hPrx : Pr.xs = xs.map R.red)
    (hGP : GoodPl R T.Fc T.n T.I.Dc xs (Ds P ζf j₀ 0)) :
    ∃ mm : ℕ, 0 < mm ∧ ∀ t, (∀ j < P.pts.length, ∀ k < T.n,
        mm * ((Ds P ζf j₀ 0).rs j k * (Ds P ζf j₀ 0).Γp.getD ((Ds P ζf j₀ 0).rπ j k) 0) +
          (Ds P ζf j₀ 0).fN j * muD T.I.Dc ((Ds P ζf j₀ 0).fα j) 1 ≤ t) →
      ∃ Q : PlaceCert.PrimeData p, Q.mp = mm ∧
        (Ds P ζf j₀ t).primeCheck R T.Fc T.n T.I.δL T.I.Bc T.I.Dc (xs.map R.red) Q = true := by
  set D := Ds P ζf j₀ with hD
  have hchk : ∀ t, (D t).Facts T.Fc T.n := fun t ↦ by
    rw [hTF, hTn]; exact Ds_facts S hSF hV ζf j₀ h hζf t
  have hPF := primeCheck_spec R hprim
  have hirr := (irr_all R φ hR T hglob _ hPF).2.2
  obtain ⟨hn0, hmon, hdeg, -⟩ := hglob.shape
  set SK := stdCurve (toB T.Fc) hmon (by rw [hdeg]; exact hn0) hirr
  have hSK : SK.F = toB T.Fc := rfl
  -- the family refines `D 0`
  have href := fun t t' (htt : t ≤ t') ↦ cert_lift2 ζf j₀ hV S hSF h hζf htt
  have hfib : ∀ t, (D t).fib = (D 0).fib := fun t ↦ (href 0 t (Nat.zero_le t)).1
  have hrt : ∀ t, (D t).rt = (D 0).rt := fun t ↦ (href 0 t (Nat.zero_le t)).2.1
  have hΓp : ∀ t, (D t).Γp = (D 0).Γp := fun t ↦ (href 0 t (Nat.zero_le t)).2.2.1
  have hcΓ : ∀ t, (D t).cΓ = (D 0).cΓ := fun t ↦ (href 0 t (Nat.zero_le t)).2.2.2.1
  have hpl' : ∀ t, (D t).pl.length = (D 0).pl.length := fun t ↦
    (href 0 t (Nat.zero_le t)).2.2.2.2.1
  have hπ : ∀ t, ∀ π < (D 0).pl.length, (D t).pj π = (D 0).pj π ∧ (D t).pe π = (D 0).pe π ∧
      (D 0).pp π ≤ (D t).pp π ∧ (D 0).py π <+: (D t).py π := fun t ↦
    (href 0 t (Nat.zero_le t)).2.2.2.2.2
  have hlen : ∀ π < (D 0).pl.length, (D 0).pp π ≤ ((D 0).py π).length :=
    cert_pp_le (liftP P 0) ζf j₀
  have hfl : (D 0).fib.length = P.pts.length := Ds_fib_length ζf j₀ 0
  have htp : ∀ t, ∀ j < (D 0).fib.length, (D 0).tp.getD j 0 ≤ (D t).tp.getD j 0 := fun t j hj ↦ by
    show (cert (liftP P 0) ζf j₀).tp.getD j 0 ≤ (cert (liftP P t) ζf j₀).tp.getD j 0
    rw [lift_tp ζf j₀ hV h t (by rw [← hfl]; exact hj)]; omega
  -- the checks without the multiplier, for every `t`
  have hpre0 : (D 0).primePre R T.Fc T.n T.I.Dc (xs.map R.red) = true :=
    primePre_of_good R hR hpl hGP
  have hok := py_ok_family R hNF hM hlc (ok_of_goodLL R hGP.F) D hchk hfib hpl'
    (fun t π hπ' ↦ (hπ t π hπ').1) (fun t π hπ' ↦ (hπ t π hπ').2.1)
    (fun t π hπ' ↦ ⟨(hπ t π hπ').2.2.1,
      lift_pp_gt ζf j₀ hV h t hζf π (by rw [hpl' t]; exact hπ')⟩) hlen
    (fun t t' htt π hπ' ↦ ((href t t' htt).2.2.2.2.2 π (by rw [hpl' t]; exact hπ')).2.2.2)
    (fun π hπ' ↦ ⟨(hGP.α _ (hpl.facts.pl π hπ').1).1, fun c hc ↦ (hGP.py π hπ' c hc).1,
      (hGP.unit π hπ').2 (getD_ordC _ (rootCheck_spec (hpl.facts.pl π hπ').2.2).2.1)⟩)
  have hpreT : ∀ t, (D t).primePre R T.Fc T.n T.I.Dc (xs.map R.red) = true := fun t ↦
    primePre_refine R hpl.facts (hfib t) (hrt t) (hpl' t) (hπ t) hlen (htp t) (hok t) hpre0
  -- one multiplier
  obtain ⟨mm, hmm, hfam⟩ := placeCheck_family R φ hR SK T hSK hglob _ hPF D
    (fun t ↦ by rw [show SK.F.natDegree = T.n from hdeg]; exact hchk t) hfib hrt hΓp hcΓ hpl' hπ
    hlen (by rw [hPrx]; exact hpreT)
  refine ⟨mm, hmm, fun t hbound ↦ ?_⟩
  have hDok : ∀ c ∈ T.I.Dc, R.ok c = true := fun c hc ↦ (hGP.Dg c hc).1
  have hNj : ∀ j < (D 0).fib.length, 0 < (D 0).fN j := fun j hj ↦ by
    obtain ⟨hπj, -, hs, hN, -⟩ := (hpl.facts.rt j hj).2 0 hn0
    rw [hN]; exact Nat.mul_pos hs (hpl.facts.pl _ hπj).2.1
  rw [← hPrx]
  exact hfam t
    (fun j hj ↦ (muD_red R hR hDok (hGP.α j hj).1 (hpl.Dne j hj) (hGP.μ j hj) (hNj j hj)).2)
    (fun j hj k hk ↦ by
      rw [(muD_red R hR hDok (hGP.α j hj).1 (hpl.Dne j hj) (hGP.μ j hj) (hNj j hj)).1,
        (muD_mul T.I.Dc _ (hNj j hj) (hpl.Dne j hj)).1]
      have h1 := hbound j (by rw [← hfl]; exact hj) k hk
      have h2 := lift_tp ζf j₀ hV h t (by rw [← hfl]; exact hj)
      show _ ≤ (cert (liftP P t) ζf j₀).tp.getD j 0
      omega)

/-- **One multiplier at a good prime for the lifted place certificates** (RTB's reduced prime
certificate). -/
theorem prime_side_lift (T : GlobalCert (NFC.NF M)) (hTF : T.Fc = P.Fc) (hTn : T.n = P.n)
    (xs : List (NFC.NF M)) (ys lam : List (List (NFC.NF M)))
    (Ls : List (List (List (NFC.NF M)))) (irrP : ℕ) (hC : Char0Base T xs ys lam Ls irrP)
    (hpl : Char0Pl T.Fc T.n T.I.Dc xs (Ds P ζf j₀ 0))
    {p : ℕ} [Fact p.Prime] (R : RedFns p (NFC.NF M)) (hNF : NFRed p R) (φ : NFC.NF M →+* ℚ_[p])
    (hR : RedValid p R φ)
    (hM : toPoly M ∈ lifts (ratSub p).subtype) (hlc : (toPoly M).leadingCoeff⁻¹ ∈ ratSub p)
    (hGB : GoodBase R T xs ys lam Ls irrP) (hGP : GoodPl R T.Fc T.n T.I.Dc xs (Ds P ζf j₀ 0)) :
    primeCheck R T (redPrimeCert R T xs ys lam Ls irrP) = true ∧
    ∃ mm : ℕ, 0 < mm ∧ ∀ t, (∀ j < P.pts.length, ∀ k < T.n,
        mm * ((Ds P ζf j₀ 0).rs j k * (Ds P ζf j₀ 0).Γp.getD ((Ds P ζf j₀ 0).rπ j k) 0) +
          (Ds P ζf j₀ 0).fN j * muD T.I.Dc ((Ds P ζf j₀ 0).fα j) 1 ≤ t) →
      ∃ Q : PlaceCert.PrimeData p, Q.mp = mm ∧
        (Ds P ζf j₀ t).primeCheck R T.Fc T.n T.I.δL T.I.Bc T.I.Dc (xs.map R.red) Q = true := by
  have hprim := primeCheck_redPrimeCert R hR T xs ys lam Ls irrP hC hGB
  exact ⟨hprim, prime_side_lift' S hSF hV ζf j₀ h hζf T hTF hTn hC.glob xs hpl R hNF φ hR
    hM hlc _ hprim rfl hGP⟩

end PlCert

end Curves
