import VerifiedRisch.T3Tors

/-!
# T3d: the two-prime dichotomy in the `≥` form (N7b, part 1)

`torsion_iff_places_map` (`T3Tors`) states RTB's two-prime dichotomy with the linear-algebra test
`princTest`. Read through `principal_iff_test`, it says the same for the divisor itself:

* `isIntBasis_of_cert`: the certificate's integral basis is one for any curve `S` over `C ⊇ F`
  whose equation is the certificate's;
* **`torsion_dich_divGE`**: if some positive multiple `M (Γ − c ∞ₓ)` has a principal witness
  (RTB's `DivGE`), so does `m_p m_q (Γ − c ∞ₓ)`. Here `Γ` is the place certificate's divisor,
  along the fibres above `fα j` with ramification `fN j`, and `c = cΓ`.

This is the hypothesis `hdich` of `torsOrd_spec_divGE`, with the multiplier `mm = m_p m_q`.
-/

open Polynomial HahnSeries IntermediateField

namespace Curves

open Differential LaurentSeries CPoly Sup GTors

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F]

/-- **The certificate's integral basis**, for any curve over `C ⊇ F` with the same equation. -/
theorem isIntBasis_of_cert {C L Kb : Type*} [Field C] [Field L] [Algebra C L] [Field Kb]
    [Algebra C Kb] [IsAlgClosed Kb] (S : CurveData C L) (ι : F →+* C) (T : GlobalCert F)
    (hSF : S.F = (toB T.Fc).map (mapRingHom ι)) (hT : T.globalCheckR = true)
    {p : ℕ} [Fact p.Prime] (Rp : RedFns p F) (φp : F →+* ℚ_[p]) (hRp : RedValid p Rp φp)
    (Pp : PrimeCert p) (hPp : primeCheck Rp T Pp = true) :
    S.IsIntBasis Kb (fun j ↦ (toB (T.I.Bc.getD j [])).map (mapRingHom ι))
      ((toPoly T.I.Dc).map ι) (fun j ↦ T.I.δL.getD j 0) := by
  have hTf := globalCheckR_spec hT
  obtain ⟨hn0, hmon, hdeg, -⟩ := hTf.shape
  have hirr : Irreducible ((toB T.Fc).map (algebraMap F[X] (RatFunc F))) :=
    (irr_all Rp φp hRp T hTf Pp (primeCheck_spec Rp hPp)).2.2
  set S0 := stdCurve (toB T.Fc) hmon (by rw [hdeg]; exact hn0) hirr with hS0
  have hS0n : S0.F.natDegree = T.n := by show (toB T.Fc).natDegree = T.n; exact hdeg
  have hnS : S.F.natDegree = S0.F.natDegree := by
    rw [hS0n, hSF, hmon.natDegree_map, hdeg]
  exact ibCheckR_spec S T.Fc ι hSF T.n T.k (by rw [hnS, hS0n]) T.I T.G hTf.ib
    (dvd_of_eq hTf.G_eq.symm)

set_option maxHeartbeats 1000000 in
/-- **The two-prime dichotomy for the divisor** (`≥` form): a principal positive multiple of
`Γ − cΓ ∞ₓ` makes the `m_p m_q`-th multiple principal. `ΓK` reads the place certificate's
multiplicities off the roots over `Kb` (`hΓK`). -/
theorem torsion_dich_divGE {C L Kb : Type*} [Field C] [Field L] [Algebra C L] [Field Kb]
    [Algebra C Kb] [IsAlgClosed Kb] (S : CurveData C L) (ι : F →+* C) (T : GlobalCert F)
    (hSF : S.F = (toB T.Fc).map (mapRingHom ι)) (hT : T.globalCheckR = true)
    (Pc : PlaceCert F) (hPc : Pc.check T.Fc T.n = true)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (Rp : RedFns p F) (φp : F →+* ℚ_[p]) (hRp : RedValid p Rp φp) (Pp : PrimeCert p)
    (hPp : primeCheck Rp T Pp = true) (Qp : PlaceCert.PrimeData p)
    (hQp : Pc.primeCheck Rp T.Fc T.n T.I.δL T.I.Bc T.I.Dc Pp.xs Qp = true)
    (Rq : RedFns q F) (φq : F →+* ℚ_[q]) (hRq : RedValid q Rq φq) (Pq : PrimeCert q)
    (hPq : primeCheck Rq T Pq = true) (Qq : PlaceCert.PrimeData q)
    (hQq : Pc.primeCheck Rq T.Fc T.n T.I.δL T.I.Bc T.I.Dc Pq.xs Qq = true)
    (hN : ∀ j : Fin Pc.fib.length, 0 < Pc.fN j)
    (hsC : ∀ j : Fin Pc.fib.length, S.F.map (branchSub (C := C) (K := C) (Pc.fN j)
      (ι (Pc.fα j))) = ∏ k : Fin S.F.natDegree, (X - Polynomial.C (rCC ι T.Fc Pc j k)))
    (ΓK : Fin Pc.fib.length → LaurentSeries Kb → ℕ)
    (hΓK : ∀ (j : Fin Pc.fib.length) (k : Fin S.F.natDegree),
      ΓK j (lmap (algebraMap C Kb) (rCC ι T.Fc Pc j k)) = Pc.rs j k * Pc.Γp.getD (Pc.rπ j k) 0) :
    (∃ M, 0 < M ∧ ∃ γ : C⟮S.x⟯⟮S.y⟯, γ ≠ 0 ∧ S.DivGE (fun j : Fin Pc.fib.length ↦ ι (Pc.fα j))
      (fun j ↦ Pc.fN j) hN
      (fun j ↦ List.ofFn fun k ↦ lmap (algebraMap C Kb) (rCC ι T.Fc Pc j k))
      (fun j ↦ S.split_lmap (Pc.fN j) (ι (Pc.fα j)) (fun k ↦ rCC ι T.Fc Pc j k) (hsC j))
      (fun j r ↦ M * ΓK j r) (M * Pc.cΓ) γ) →
    ∃ γ : C⟮S.x⟯⟮S.y⟯, γ ≠ 0 ∧ S.DivGE (fun j : Fin Pc.fib.length ↦ ι (Pc.fα j))
      (fun j ↦ Pc.fN j) hN
      (fun j ↦ List.ofFn fun k ↦ lmap (algebraMap C Kb) (rCC ι T.Fc Pc j k))
      (fun j ↦ S.split_lmap (Pc.fN j) (ι (Pc.fα j)) (fun k ↦ rCC ι T.Fc Pc j k) (hsC j))
      (fun j r ↦ (Qp.mp * Qq.mp) * ΓK j r) ((Qp.mp * Qq.mp) * Pc.cΓ) γ := by
  rintro ⟨M, hM, hγ⟩
  have hB := isIntBasis_of_cert (Kb := Kb) S ι T hSF hT Rp φp hRp Pp hPp
  have hpt := (S.principal_iff_test hB (fun j : Fin Pc.fib.length ↦ ι (Pc.fα j))
    (fun j ↦ Pc.fN j) hN (fun j k ↦ rCC ι T.Fc Pc j k) hsC
    (fun j k ↦ M * (Pc.rs j k * Pc.Γp.getD (Pc.rπ j k) 0)) (fun j r ↦ M * ΓK j r)
    (fun j k ↦ by simp only [hΓK]) (M * Pc.cΓ)).1 hγ
  have hmm := (torsion_iff_places_map (Kb := Kb) S ι T hSF hT Pc hPc hpq Rp φp hRp Pp hPp Qp hQp
    Rq φq hRq Pq hPq Qq hQq).1 ⟨M, hM, hpt⟩
  exact (S.principal_iff_test hB (fun j : Fin Pc.fib.length ↦ ι (Pc.fα j))
    (fun j ↦ Pc.fN j) hN (fun j k ↦ rCC ι T.Fc Pc j k) hsC
    (fun j k ↦ (Qp.mp * Qq.mp) * (Pc.rs j k * Pc.Γp.getD (Pc.rπ j k) 0))
    (fun j r ↦ (Qp.mp * Qq.mp) * ΓK j r) (fun j k ↦ by simp only [hΓK])
    ((Qp.mp * Qq.mp) * Pc.cΓ)).2 hmm

end Curves
