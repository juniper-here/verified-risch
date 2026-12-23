import VerifiedRisch.T3BaseHalts

/-!
# T3d (9): the base search halts at a prime above any bound

`baseSearch_halts_gt`: as `baseSearch_halts`, with the prime `p` above a given bound `N0`. The
two-prime torsion dichotomy needs a second prime `q ≠ p`: apply it with `N0 = p`.
-/

open Polynomial Filter

namespace CurveNF

open CPoly NFC Jac Curves Sup

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {M : CPoly ℚ} [Fact (Irreducible (toPoly M))]

omit [Fact (Irreducible (toPoly M))] in
/-- **The base search halts above any bound**: for some prime `p > N0`, simple root `s` of `f`
modulo `p` and size `B`, it finds a prime certificate. -/
theorem baseSearch_halts_gt (N0 : ℕ) {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E]
    [CharZero Kc] [IsAlgClosed Kc] (fZ : ℤ[X])
    (hfZ : toPoly f = fZ.map (Int.castRingHom ℚ)) {z : QB}
    (hz : aeval z (toPoly f) = 0) (S : CurveData Kc E)
    (T : GlobalCert (NF f)) (hT : T.globalCheck = true) (hαL : T.αL = []) (hyL : T.yL = [])
    (hSF : S.F = (toB T.Fc).map (mapRingHom ((liftK (Kc := Kc)).comp (rho f hz))))
    (hg0 : 0 < baseGenus T) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (s : ZMod p) (B : ℕ), N0 < p ∧
      (fZ.map (Int.castRingHom (ZMod p))).eval s = 0 ∧
      ((derivative fZ).map (Int.castRingHom (ZMod p))).eval s ≠ 0 ∧
      (baseSearch (nfFns (M := f) p s) T B).isSome := by
  obtain ⟨M, hMi, mZ, hmZ, hM⟩ := exists_char0Base_ext f hz S T hT hαL hyL hSF hg0 ∅
  have : Fact (Irreducible (toPoly M)) := ⟨hMi⟩
  obtain ⟨r, hr, xs, ys, lam, Ls, irrP, hC, -⟩ := hM
  set ι := embC f M hr with hι
  have h1 := ev_primeCheck (T.mapR ι) xs ys lam Ls irrP hC
  have h2 := ev_transport fZ mZ hfZ hmZ hr T (globalCheck_spec hT) hαL hyL
  have h3 := ev_agree fZ mZ hfZ hmZ hr T.ptsEnts
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (h2.and h3))
  have hdeg : 0 < mZ.natDegree := by
    have := hMi.natDegree_pos
    rwa [hmZ, natDegree_map_eq_of_injective (RingHom.injective_int _)] at this
  obtain ⟨p, hpN, hp, s', hs, hs'⟩ := exists_simple_root_prime (M := M) mZ hmZ hdeg (max N N0)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp1, hp2, hp3⟩ := hN p (le_trans (le_max_left _ _) hpN.le)
  obtain ⟨φ, hφ⟩ := nfFns_valid p mZ hmZ s' hs hs'
  have hP1 := hp1 inferInstance (nfFns p s') (nfRed_nfFns p s') φ hφ
  obtain ⟨hf0, hf', htr⟩ := hp2 inferInstance s' hs hs'
  have hP2 := htr _ hP1
  have hag := hp3 inferInstance s' hs hs'
  set s := redL p s' r.1 with hsdef
  refine ⟨p, inferInstance, s, p + irrP + 1, lt_of_le_of_lt (le_max_right _ _) hpN, hf0, hf', ?_⟩
  rw [redPrimeCert_mapR ι T (nfFns p s') (nfFns p s) hag] at hP2
  refine baseSearch_complete (nfFns p s) T _ hP2 rfl (fun x _ ↦
    ⟨x.val, by have := ZMod.val_lt x; omega, ZMod.natCast_zmod_val x⟩)
    (by show irrP < p + irrP + 1; omega)

end CurveNF
