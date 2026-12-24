import VerifiedRisch.R2CertDiv
import RischTragerBronstein.Torsion.GenusZero
import RischTragerBronstein.Torsion.RamStep

/-!
# Genus `0`: every multiple of the place certificate's divisor is principal (N7b, step 8)

`princTest_g0_cert`: when `∑ δ + 1 = n`, RTB's principality test holds for the place certificate's
divisor `M (Γ − cΓ ∞ₓ)` for every `M` (`riemann_places_g0`, read off the certificate's places).
`certPrinc_g0` is the same in the divisor form (`principal_iff_test`).
-/

open Polynomial HahnSeries IntermediateField

namespace Curves

open Differential LaurentSeries CPoly Sup GTors

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F]

set_option maxHeartbeats 4000000 in
/-- **Genus `0`: the test passes at every multiple.** -/
theorem princTest_g0_cert {C L Kb : Type*} [Field C] [Field L] [Algebra C L] [Field Kb]
    [Algebra C Kb] [IsAlgClosed Kb] (S : CurveData C L) (ι : F →+* C) (T : GlobalCert F)
    (hSF : S.F = (toB T.Fc).map (mapRingHom ι)) (hT : T.globalCheckR = true)
    (Pc : PlaceCert F) (hPc : Pc.check T.Fc T.n = true)
    (hg0 : (∑ i ∈ Finset.range T.n, T.I.δL.getD i 0) + 1 = T.n) (M : ℕ) :
    princTest (fun i : Fin S.F.natDegree ↦ T.I.δL.getD i 0) (M * Pc.cΓ)
      (fun z : Fin Pc.fib.length × Fin S.F.natDegree ↦ Pc.fN z.1) (fun z ↦ ι (Pc.fα z.1))
      (fun z i ↦ basisSer (fun j ↦ (toB (T.I.Bc.getD j [])).map (mapRingHom ι))
        ((toPoly T.I.Dc).map ι) (Pc.fN z.1) (ι (Pc.fα z.1)) (rCC ι T.Fc Pc z.1 z.2) i)
      (fun z ↦ M * (Pc.rs z.1 z.2 * Pc.Γp.getD (Pc.rπ z.1 z.2) 0)) := by
  classical
  have hTf := globalCheckR_spec hT
  obtain ⟨hn0, hmon, hdeg, -⟩ := hTf.shape
  have : CharZero C := (RingHom.charZero_iff ι.injective).mp inferInstance
  have hnS : S.F.natDegree = T.n := by rw [hSF, hmon.natDegree_map, hdeg]
  have hPcd : Pc.Facts T.Fc (toB T.Fc).natDegree := by rw [hdeg]; exact Pc.check_spec hPc
  have hPcS : Pc.Facts T.Fc S.F.natDegree := by rw [hnS]; exact Pc.check_spec hPc
  have hBS : S.IsIntBasis Kb (fun j ↦ (toB (T.I.Bc.getD j [])).map (mapRingHom ι))
      ((toPoly T.I.Dc).map ι) (fun j ↦ T.I.δL.getD j 0) :=
    ibCheckR_spec S T.Fc ι hSF T.n T.k hnS.symm T.I T.G hTf.ib (dvd_of_eq hTf.G_eq.symm)
  have hn0' : 0 < S.F.natDegree := by rw [hnS]; exact hn0
  set m := Pc.fib.length with hm
  have hN : ∀ j : Fin m, 0 < Pc.fN j := fun j ↦ PlaceCert.fN_pos hPcS hn0' j j.2
  have hπl : ∀ (j : Fin m) (k : Fin S.F.natDegree), Pc.rπ j k < Pc.pl.length ∧
      Pc.pj (Pc.rπ j k) = j ∧ 0 < Pc.rs j k ∧ Pc.fN j = Pc.rs j k * Pc.pe (Pc.rπ j k) ∧
      Pc.rζ j k ^ Pc.fN j = 1 := fun j k ↦ by
    obtain ⟨hπ, hpj, hs, hN', hζ, -⟩ := (hPcS.rt j j.2).2 k k.2
    exact ⟨hπ, hpj, hs, hN', hζ⟩
  have hζ0 : ∀ (j : Fin m) (k : Fin S.F.natDegree), ι (Pc.rζ j k) ≠ 0 := fun j k ↦ by
    rw [Ne, map_eq_zero_iff _ ι.injective]
    exact ne_zero_of_pow_eq_one (hN j) (hπl j k).2.2.2.2
  have hplj : ∀ π : Fin Pc.pl.length, Pc.pj π < m := fun π ↦ (hPcS.pl π π.2).1
  refine S.riemann_places_g0 (K := Kb) hBS (J := Fin m) (P := Fin Pc.pl.length)
    (fun j ↦ ι (Pc.fα j)) (fun j ↦ Pc.fN j) hN
    (fun π ↦ ⟨Pc.pj π, hplj π⟩) (fun π ↦ Pc.pe π)
    (fun π ↦ lmap ι (ofPowerSeries ℤ F (repK T.Fc Pc π)))
    (fun j k ↦ ⟨Pc.rπ j k, (hπl j k).1⟩) (fun j k ↦ Fin.ext (hπl j k).2.1)
    (fun π ↦ by
      obtain ⟨j, hj, k, hk, h⟩ := hPcS.surj π π.2
      exact ⟨⟨j, hj⟩, ⟨k, hk⟩, Fin.ext h⟩)
    (fun j k ↦ Pc.rs j k) (fun j k ↦ (hπl j k).2.2.1) (fun j k ↦ (hπl j k).2.2.2.1)
    (fun j k ↦ ι (Pc.rζ j k)) hζ0
    (fun j k ↦ by rw [← map_pow, (hπl j k).2.2.2.2, map_one])
    (fun j k ↦ rCC ι T.Fc Pc j k) (fun j k ↦ ?_)
    (fun j ↦ (split_places_map S ι T.Fc hmon hSF Pc hPcd j j.2).1)
    (fun π ↦ Pc.Γp.getD π 0) Pc.cΓ ?_ M ?_
  · -- the roots are rotated reparametrized representatives
    show lmap ι (rCK T.Fc Pc j k) = _
    rw [rCK, ofPS_conjPS _ (ne_zero_of_pow_eq_one (hN j) (hπl j k).2.2.2.2) _ (hπl j k).2.2.1,
      lmap_rot, lmap_lsub]
  · rw [Fin.sum_univ_eq_sum_range (fun π ↦ Pc.Γp.getD π 0)]
    exact hPcS.places
  · rw [Fin.sum_univ_eq_sum_range (fun i ↦ T.I.δL.getD i 0), hnS]
    exact hg0

set_option maxHeartbeats 4000000 in
/-- **Genus `0`: every multiple of `Γ − cΓ ∞ₓ` is principal.** -/
theorem certPrinc_g0 {C L Kb : Type*} [Field C] [Field L] [Algebra C L] [Field Kb]
    [Algebra C Kb] [IsAlgClosed Kb] (S : CurveData C L) (ι : F →+* C) (T : GlobalCert F)
    (hSF : S.F = (toB T.Fc).map (mapRingHom ι)) (hT : T.globalCheckR = true)
    (Pc : PlaceCert F) (hPc : Pc.check T.Fc T.n = true)
    (hg0 : (∑ i ∈ Finset.range T.n, T.I.δL.getD i 0) + 1 = T.n)
    (hN : ∀ j : Fin Pc.fib.length, 0 < Pc.fN j)
    (hsC : ∀ j : Fin Pc.fib.length, S.F.map (branchSub (C := C) (K := C) (Pc.fN j)
      (ι (Pc.fα j))) = ∏ k : Fin S.F.natDegree, (X - Polynomial.C (rCC ι T.Fc Pc j k)))
    (hΓK : ∀ (j : Fin Pc.fib.length) (kk : Fin S.F.natDegree),
      certΓ (K := Kb) S ι T.Fc Pc j (lmap (algebraMap C Kb) (rCC ι T.Fc Pc j kk)) =
        Pc.rs j kk * Pc.Γp.getD (Pc.rπ j kk) 0) (m : ℕ) :
    CertPrinc (Kb := Kb) S ι T Pc hN hsC m := by
  classical
  have hTf := globalCheckR_spec hT
  obtain ⟨hn0, hmon, hdeg, -⟩ := hTf.shape
  have hnS : S.F.natDegree = T.n := by rw [hSF, hmon.natDegree_map, hdeg]
  have : CharZero C := (RingHom.charZero_iff ι.injective).mp inferInstance
  have hBS : S.IsIntBasis Kb (fun j ↦ (toB (T.I.Bc.getD j [])).map (mapRingHom ι))
      ((toPoly T.I.Dc).map ι) (fun j ↦ T.I.δL.getD j 0) :=
    ibCheckR_spec S T.Fc ι hSF T.n T.k hnS.symm T.I T.G hTf.ib (dvd_of_eq hTf.G_eq.symm)
  exact (S.principal_iff_test hBS (fun j : Fin Pc.fib.length ↦ ι (Pc.fα j)) (fun j ↦ Pc.fN j) hN
    (fun j k ↦ rCC ι T.Fc Pc j k) hsC
    (fun j k ↦ m * (Pc.rs j k * Pc.Γp.getD (Pc.rπ j k) 0))
    (fun j r ↦ m * certΓ (K := Kb) S ι T.Fc Pc j r)
    (fun j k ↦ by simp only [hΓK]) (m * Pc.cΓ)).2
    (princTest_g0_cert (Kb := Kb) S ι T hSF hT Pc hPc hg0 m)

end Curves
