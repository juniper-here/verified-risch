import RischTragerBronstein.Torsion.RamNonTors
import RischTragerBronstein.Torsion.RamStep

/-!
# T3d (8): the two-prime torsion dichotomy for the computed place certificates

**`torsion_iff_places_map`**: for a curve over any field `C ⊇ F`, a global certificate `T`, a
place certificate `Pc` that passes `check`, and two primes `p ≠ q` with prime certificates for the
curve and for the places, some multiple `M (Γ − cΓ ∞ₓ)` passes the principality test iff the
multiple `m_p m_q` does (RTB's `torsion_iff_test_places`). The fibre roots are `rCC ι T.Fc Pc`, and
the prime steps are `hstep_places_of_prime` over `F`, transported to `C` by
`princTest_transport_N`.
-/

open Polynomial HahnSeries IntermediateField

namespace Curves

open Differential LaurentSeries CPoly Sup GTors

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F]

set_option maxHeartbeats 8000000 in
/-- **The torsion dichotomy at places from certificates, over any `C ⊇ F`.** -/
theorem torsion_iff_places_map {C L Kb : Type*} [Field C] [Field L] [Algebra C L] [Field Kb]
    [Algebra C Kb] [IsAlgClosed Kb] (S : CurveData C L) (ι : F →+* C) (T : GlobalCert F)
    (hSF : S.F = (toB T.Fc).map (mapRingHom ι)) (hT : T.globalCheckR = true)
    (Pc : PlaceCert F) (hPc : Pc.check T.Fc T.n = true)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (Rp : RedFns p F) (φp : F →+* ℚ_[p]) (hRp : RedValid p Rp φp) (Pp : PrimeCert p)
    (hPp : primeCheck Rp T Pp = true) (Qp : PlaceCert.PrimeData p)
    (hQp : Pc.primeCheck Rp T.Fc T.n T.I.δL T.I.Bc T.I.Dc Pp.xs Qp = true)
    (Rq : RedFns q F) (φq : F →+* ℚ_[q]) (hRq : RedValid q Rq φq) (Pq : PrimeCert q)
    (hPq : primeCheck Rq T Pq = true) (Qq : PlaceCert.PrimeData q)
    (hQq : Pc.primeCheck Rq T.Fc T.n T.I.δL T.I.Bc T.I.Dc Pq.xs Qq = true) :
    (∃ M : ℕ, 0 < M ∧ princTest (fun i : Fin S.F.natDegree ↦ T.I.δL.getD i 0) (M * Pc.cΓ)
      (fun z : Fin Pc.fib.length × Fin S.F.natDegree ↦ Pc.fN z.1) (fun z ↦ ι (Pc.fα z.1))
      (fun z i ↦ basisSer (fun j ↦ (toB (T.I.Bc.getD j [])).map (mapRingHom ι))
        ((toPoly T.I.Dc).map ι) (Pc.fN z.1) (ι (Pc.fα z.1)) (rCC ι T.Fc Pc z.1 z.2) i)
      (fun z ↦ M * (Pc.rs z.1 z.2 * Pc.Γp.getD (Pc.rπ z.1 z.2) 0))) ↔
    princTest (fun i : Fin S.F.natDegree ↦ T.I.δL.getD i 0) ((Qp.mp * Qq.mp) * Pc.cΓ)
      (fun z : Fin Pc.fib.length × Fin S.F.natDegree ↦ Pc.fN z.1) (fun z ↦ ι (Pc.fα z.1))
      (fun z i ↦ basisSer (fun j ↦ (toB (T.I.Bc.getD j [])).map (mapRingHom ι))
        ((toPoly T.I.Dc).map ι) (Pc.fN z.1) (ι (Pc.fα z.1)) (rCC ι T.Fc Pc z.1 z.2) i)
      (fun z ↦ (Qp.mp * Qq.mp) * (Pc.rs z.1 z.2 * Pc.Γp.getD (Pc.rπ z.1 z.2) 0)) := by
  classical
  have hTf := globalCheckR_spec hT
  obtain ⟨hn0, hmon, hdeg, -⟩ := hTf.shape
  have : CharZero C := (RingHom.charZero_iff ι.injective).mp inferInstance
  have : CharZero Kb := charZero_of_injective_algebraMap (algebraMap C Kb).injective
  -- the curve over `F`
  have hirr : Irreducible ((toB T.Fc).map (algebraMap F[X] (RatFunc F))) :=
    (irr_all Rp φp hRp T hTf Pp (primeCheck_spec Rp hPp)).2.2
  set S0 := stdCurve (toB T.Fc) hmon (by rw [hdeg]; exact hn0) hirr with hS0
  have hS0n : S0.F.natDegree = T.n := by show (toB T.Fc).natDegree = T.n; exact hdeg
  have hnS : S.F.natDegree = S0.F.natDegree := by
    rw [hS0n, hSF, hmon.natDegree_map, hdeg]
  have hPc0 : Pc.Facts T.Fc S0.F.natDegree := by rw [hS0n]; exact Pc.check_spec hPc
  have hPcd : Pc.Facts T.Fc (toB T.Fc).natDegree := by rw [hdeg]; exact Pc.check_spec hPc
  have hPcS : Pc.Facts T.Fc S.F.natDegree := by rw [hnS]; exact hPc0
  -- the integral bases
  have hB0 : S0.IsIntBasis (AlgebraicClosure F) (fun j ↦ toB (T.I.Bc.getD j []))
      (toPoly T.I.Dc) (fun j ↦ T.I.δL.getD j 0) := by
    have := ibCheckR_spec (K := AlgebraicClosure F) S0 T.Fc (RingHom.id F)
      (by rw [Polynomial.mapRingHom_id, Polynomial.map_id]; rfl) T.n T.k hS0n.symm T.I T.G hTf.ib
      (dvd_of_eq hTf.G_eq.symm)
    simpa only [Polynomial.mapRingHom_id, Polynomial.map_id] using this
  have hBS : S.IsIntBasis Kb (fun j ↦ (toB (T.I.Bc.getD j [])).map (mapRingHom ι))
      ((toPoly T.I.Dc).map ι) (fun j ↦ T.I.δL.getD j 0) :=
    ibCheckR_spec S T.Fc ι hSF T.n T.k (by rw [hnS, hS0n]) T.I T.G hTf.ib (dvd_of_eq hTf.G_eq.symm)
  set m := Pc.fib.length with hm
  have hspC := fun j : Fin m ↦ split_places_map S ι T.Fc hmon hSF Pc hPcd j j.2
  have hsp0 := fun j : Fin m ↦ split_K S0 T.Fc rfl hmon Pc hPc0 j j.2
  have hσ : ∀ (z : Fin m × Fin S0.F.natDegree) i,
      LowerBd (basisSer (fun j ↦ toB (T.I.Bc.getD j [])) (toPoly T.I.Dc) (Pc.fN z.1) (Pc.fα z.1)
        (rCK T.Fc Pc z.1 z.2) i) 0 :=
    fun z i ↦ S0.basisSer_lowerBd_N hB0 _ (PlaceCert.fN_pos hPcS (by rw [hnS, hS0n]; exact hn0) z.1
      z.1.2) _ _ (hsp0 z.1).1 z.2 i
  -- transport of the test from `F` to `C`
  have htr : ∀ (β : Fin m → Fin S0.F.natDegree → ℕ) (Mc : ℕ),
      princTest (fun i : Fin S0.F.natDegree ↦ T.I.δL.getD i 0) Mc
        (fun z : Fin m × Fin S0.F.natDegree ↦ Pc.fN z.1) (fun z ↦ Pc.fα z.1)
        (fun z i ↦ basisSer (fun j ↦ toB (T.I.Bc.getD j [])) (toPoly T.I.Dc) (Pc.fN z.1)
          (Pc.fα z.1) (rCK T.Fc Pc z.1 z.2) i) (fun z ↦ β z.1 z.2) ↔
      princTest (fun i : Fin S.F.natDegree ↦ T.I.δL.getD i 0) Mc
        (fun z : Fin m × Fin S.F.natDegree ↦ Pc.fN z.1) (fun z ↦ ι (Pc.fα z.1))
        (fun z i ↦ basisSer (fun j ↦ (toB (T.I.Bc.getD j [])).map (mapRingHom ι))
          ((toPoly T.I.Dc).map ι) (Pc.fN z.1) (ι (Pc.fα z.1)) (rCC ι T.Fc Pc z.1 z.2) i)
        (fun z ↦ β z.1 (Fin.cast hnS z.2)) := by
    intro β Mc
    exact princTest_transport_N S0 S ι hnS (fun j ↦ toB (T.I.Bc.getD j []))
      (toPoly T.I.Dc) (fun j ↦ T.I.δL.getD j 0)
      (fun j ↦ (toB (T.I.Bc.getD j [])).map (mapRingHom ι)) ((toPoly T.I.Dc).map ι) (fun _ ↦ rfl)
      rfl (fun j : Fin m ↦ Pc.fN j) (fun j : Fin m ↦ Pc.fα j) (fun j : Fin m ↦ ι (Pc.fα j))
      (fun _ ↦ rfl) (fun j k ↦ rCK T.Fc Pc j k) (fun j k ↦ rCC ι T.Fc Pc j k) (fun _ _ ↦ rfl) hσ
      β Mc
  have hstepC : ∀ {r : ℕ} [Fact r.Prime] (R : RedFns r F) (φ : F →+* ℚ_[r]) (hR : RedValid r R φ)
      (Pr : PrimeCert r) (hP : primeCheck R T Pr = true) (Q : PlaceCert.PrimeData r)
      (hQ : Pc.primeCheck R T.Fc T.n T.I.δL T.I.Bc T.I.Dc Pr.xs Q = true) (M : ℕ), 0 < M →
      princTest (fun i : Fin S.F.natDegree ↦ T.I.δL.getD i 0) (M * Pc.cΓ)
        (fun z : Fin m × Fin S.F.natDegree ↦ Pc.fN z.1) (fun z ↦ ι (Pc.fα z.1))
        (fun z i ↦ basisSer (fun j ↦ (toB (T.I.Bc.getD j [])).map (mapRingHom ι))
          ((toPoly T.I.Dc).map ι) (Pc.fN z.1) (ι (Pc.fα z.1)) (rCC ι T.Fc Pc z.1 z.2) i)
        (fun z ↦ M * (Pc.rs z.1 z.2 * Pc.Γp.getD (Pc.rπ z.1 z.2) 0)) →
      ∃ v : ℕ, princTest (fun i : Fin S.F.natDegree ↦ T.I.δL.getD i 0) ((Q.mp * r ^ v) * Pc.cΓ)
        (fun z : Fin m × Fin S.F.natDegree ↦ Pc.fN z.1) (fun z ↦ ι (Pc.fα z.1))
        (fun z i ↦ basisSer (fun j ↦ (toB (T.I.Bc.getD j [])).map (mapRingHom ι))
          ((toPoly T.I.Dc).map ι) (Pc.fN z.1) (ι (Pc.fα z.1)) (rCC ι T.Fc Pc z.1 z.2) i)
        (fun z ↦ (Q.mp * r ^ v) * (Pc.rs z.1 z.2 * Pc.Γp.getD (Pc.rπ z.1 z.2) 0)) := by
    intro r _ R φ hR Pr hP Q hQ M hM h
    obtain ⟨v, hv⟩ := hstep_places_of_prime (Kb := AlgebraicClosure F) R φ hR S0 T rfl hTf Pr
      (primeCheck_spec R hP) Pc hPc0 Q hQ M hM
      ((htr (fun j k ↦ M * (Pc.rs j k * Pc.Γp.getD (Pc.rπ j k) 0)) (M * Pc.cΓ)).mpr h)
    exact ⟨v, (htr (fun j k ↦ (Q.mp * r ^ v) * (Pc.rs j k * Pc.Γp.getD (Pc.rπ j k) 0))
      _).mp hv⟩
  have hdΓ : ∀ j : Fin m, ∑ k : Fin S.F.natDegree, Pc.rs j k * Pc.Γp.getD (Pc.rπ j k) 0 =
      Pc.fN j * Pc.dΓ.getD j 0 := fun j ↦ by
    rw [← (hPcS.dΓ j j.2).1]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ Pc.rs j k * Pc.Γp.getD (Pc.rπ j k) 0) _
  have hsumΓ : ∑ j : Fin m, Pc.dΓ.getD j 0 = Pc.cΓ * S.F.natDegree := by
    rw [← hPcS.sum]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ Pc.dΓ.getD j 0) _
  have hQp' := PlaceCert.primeCheck_spec Rp hQp
  have hQq' := PlaceCert.primeCheck_spec Rq hQq
  exact S.torsion_iff_test_places (K := Kb) S.hasBranches S.hasBranchesInf hBS
    (fun j : Fin m ↦ ι (Pc.fα j))
    (fun j j' h ↦ PlaceCert.fα_inj hPc0 (ι.injective h)) (fun j ↦ Pc.fN j)
    (fun j ↦ PlaceCert.fN_pos hPcS (by rw [hnS, hS0n]; exact hn0) j j.2)
    (fun j k ↦ rCC ι T.Fc Pc j k) (fun j ↦ (hspC j).1)
    (fun j ↦ (lmap_injective _).comp (hspC j).2)
    (fun j k ↦ Pc.rs j k * Pc.Γp.getD (Pc.rπ j k) 0) Pc.cΓ (fun j ↦ Pc.dΓ.getD j 0) hdΓ hsumΓ
    p q (Fact.out) (Fact.out) hpq Qp.mp Qq.mp hQp'.mp hQq'.mp
    (fun M hM h ↦ hstepC Rp φp hRp Pp hPp Qp hQp M hM h)
    (fun M hM h ↦ hstepC Rq φq hRq Pq hPq Qq hQq M hM h)

end Curves
