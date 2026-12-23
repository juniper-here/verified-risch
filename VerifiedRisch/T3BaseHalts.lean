import VerifiedRisch.T3BaseExt

/-!
# T3c (14): the base search halts

For a global certificate `T` over `K = ℚ[θ]/(f)` with integer `f`, an absolutely irreducible curve
(`CurveData`) and positive genus, there is a prime `p`, a simple root `s` of `f` modulo `p` and a
size `B` at which `baseSearch` succeeds (`baseSearch_halts`).

Proof: RTB's reduced certificate of the characteristic-0 base data in a larger field
(`exists_char0Base_ext`) passes at all large primes (`ev_primeCheck`); it transports back to `K`
(`ev_transport`), and it is one of the search's candidates once the reductions agree on the
branch data of `T` too (`ev_agree`, `redPrimeCert_mapR`); a prime with a simple root of the larger
field's polynomial exists above any bound (`exists_simple_root_prime`). Every element of `𝔽_p` is
the residue of an integer below `p`, so `B = p + irrP + 1` will do.
-/

open Polynomial Filter

namespace Curves

open CPoly Sup

variable {F F' : Type*} [Field F] [DecidableEq F] [Field F'] [DecidableEq F'] (ι : F →+* F')

/-- The entries of the branch data of `T`. -/
def GlobalCert.ptsEnts (T : GlobalCert F) : List F :=
  T.I.pts.flatMap (fun q ↦ q.1 :: (q.2.1.ys.flatten ++ q.2.2.flatten)) ++
    T.I.infc.ys.flatten ++ T.I.Linf.flatten

omit [DecidableEq F] [DecidableEq F'] in
/-- RTB's reduced certificate over the larger field is a candidate of the search over `F`, when
the reductions agree on the branch data. -/
lemma redPrimeCert_mapR {p : ℕ} [Fact p.Prime] (T : GlobalCert F) (R' : RedFns p F')
    (R : RedFns p F) (h : ∀ a ∈ T.ptsEnts, R'.red (ι a) = R.red a)
    (xs : List F') (ys lam : List (List F')) (Ls : List (List (List F'))) (irrP : ℕ) :
    redPrimeCert R' (T.mapR ι) xs ys lam Ls irrP =
      { certOf R T (xs.map R'.red) (ys.map (·.map R'.red)) irrP with
        lam := lam.map (·.map R'.red), Ls := Ls.map (·.map (·.map R'.red)) } := by
  have hc : ∀ (l : List F), (∀ a ∈ l, R'.red (ι a) = R.red a) →
      (l.map ι).map R'.red = l.map R.red := fun l hl ↦ by
    rw [List.map_map]; exact List.map_congr_left fun a ha ↦ hl a ha
  have hcc : ∀ (L : List (List F)), (∀ a ∈ L.flatten, R'.red (ι a) = R.red a) →
      (L.map (·.map ι)).map (·.map R'.red) = L.map (·.map R.red) := fun L hL ↦ by
    rw [List.map_map]
    exact List.map_congr_left fun l hl ↦ hc l fun a ha ↦ hL a (List.mem_flatten.2 ⟨l, hl, ha⟩)
  simp only [redPrimeCert, certOf, GlobalCert.mapR, IntBasisCert.mapP, PrimeCert.mk.injEq,
    and_true]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]
    refine List.map_congr_left fun q hq ↦ ?_
    have hq' : ∀ a ∈ q.1 :: (q.2.1.ys.flatten ++ q.2.2.flatten), R'.red (ι a) = R.red a :=
      fun a ha ↦ h a (by
        simp only [GlobalCert.ptsEnts, List.mem_append, List.mem_flatMap]
        exact Or.inl (Or.inl ⟨q, hq, ha⟩))
    simp only [Function.comp_apply]
    rw [hq' q.1 List.mem_cons_self,
      hcc q.2.1.ys fun a ha ↦ hq' a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)),
      hcc q.2.2 fun a ha ↦ hq' a (List.mem_cons_of_mem _ (List.mem_append_right _ ha))]
  · congr 1
    exact hcc T.I.infc.ys fun a ha ↦ h a (by
      simp only [GlobalCert.ptsEnts, List.mem_append]; tauto)
  · exact hcc T.I.Linf fun a ha ↦ h a (by simp only [GlobalCert.ptsEnts, List.mem_append]; tauto)

end Curves

namespace CurveNF

open CPoly NFC Jac Curves Sup

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {M : CPoly ℚ} [Fact (Irreducible (toPoly M))]

/-- **The two reductions agree on any finite list, at all large primes** (`fZ` an integer multiple
of `f`). -/
theorem ev_agree' (fZ mZ : ℤ[X]) {d : ℚ} (hd : d ≠ 0)
    (hfZ : fZ.map (Int.castRingHom ℚ) = Polynomial.C d * toPoly f)
    (hmZ : toPoly M = mZ.map (Int.castRingHom ℚ)) {r : NF M} (hr : aeval r (toPoly f) = 0)
    (L : List (NF f)) :
    ∀ᶠ p in atTop, ∀ (_ : Fact p.Prime) (s' : ZMod p),
      (mZ.map (Int.castRingHom (ZMod p))).eval s' = 0 →
      ((derivative mZ).map (Int.castRingHom (ZMod p))).eval s' ≠ 0 →
      ∀ a ∈ L, redL p s' (embC f M hr a).1 = redL p (redL p s' r.1) a.1 := by
  set dd := aeval r (Polynomial.C d * derivative (toPoly f)) with hdd
  have hd0 : dd ≠ 0 := by
    rw [hdd, aeval_mul, aeval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℚ (NF M)).injective).2 hd)
      ((Fact.out : Irreducible (toPoly f)).separable.aeval_derivative_ne_zero hr)
  filter_upwards [ev_good (M := f) L,
    ev_good (M := M) (r :: dd :: L.map (embC f M hr))] with p hp1 hp2
  intro _ s' hs hs' a ha
  have g2 := hp2 (nfFns p s') (nfRed_nfFns p s')
  have okr : pIntL p r.1 = true := (g2 r List.mem_cons_self).1
  have okdi : pIntL p dd⁻¹.1 = true := (g2 dd (by simp)).2 hd0
  obtain ⟨-, hf'⟩ := simple_root_red' fZ mZ hd hfZ hmZ hr s' hs hs' okr okdi
  have oka : pIntL p a.1 = true := (hp1 (nfFns p (redL p s' r.1)) (nfRed_nfFns p _) a ha).1
  have oka' : pIntL p (embC f M hr a).1 = true :=
    (g2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ha)))).1
  exact (redL_embC' fZ mZ hd hfZ hmZ hr s' hs hs' okr hf' a oka oka').symm

/-- **The two reductions agree on any finite list, at all large primes.** -/
theorem ev_agree (fZ mZ : ℤ[X]) (hfZ : toPoly f = fZ.map (Int.castRingHom ℚ))
    (hmZ : toPoly M = mZ.map (Int.castRingHom ℚ)) {r : NF M} (hr : aeval r (toPoly f) = 0)
    (L : List (NF f)) :
    ∀ᶠ p in atTop, ∀ (_ : Fact p.Prime) (s' : ZMod p),
      (mZ.map (Int.castRingHom (ZMod p))).eval s' = 0 →
      ((derivative mZ).map (Int.castRingHom (ZMod p))).eval s' ≠ 0 →
      ∀ a ∈ L, redL p s' (embC f M hr a).1 = redL p (redL p s' r.1) a.1 :=
  ev_agree' fZ mZ one_ne_zero (intMul_of_eq fZ hfZ) hmZ hr L

omit [Fact (Irreducible (toPoly M))] in
/-- **The base search halts**: for some prime `p`, simple root `s` of `f` modulo `p` and size `B`,
it finds a prime certificate. -/
theorem baseSearch_halts {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [CharZero Kc]
    [IsAlgClosed Kc] (fZ : ℤ[X]) (hfZ : toPoly f = fZ.map (Int.castRingHom ℚ)) {z : QB}
    (hz : aeval z (toPoly f) = 0) (S : CurveData Kc E)
    (T : GlobalCert (NF f)) (hT : T.globalCheck = true) (hαL : T.αL = []) (hyL : T.yL = [])
    (hSF : S.F = (toB T.Fc).map (mapRingHom ((liftK (Kc := Kc)).comp (rho f hz))))
    (hg0 : 0 < baseGenus T) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (s : ZMod p) (B : ℕ),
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
  obtain ⟨p, hpN, hp, s', hs, hs'⟩ := exists_simple_root_prime (M := M) mZ hmZ hdeg N
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp1, hp2, hp3⟩ := hN p hpN.le
  obtain ⟨φ, hφ⟩ := nfFns_valid p mZ hmZ s' hs hs'
  have hP1 := hp1 inferInstance (nfFns p s') (nfRed_nfFns p s') φ hφ
  obtain ⟨hf0, hf', htr⟩ := hp2 inferInstance s' hs hs'
  have hP2 := htr _ hP1
  have hag := hp3 inferInstance s' hs hs'
  set s := redL p s' r.1 with hsdef
  refine ⟨p, inferInstance, s, p + irrP + 1, hf0, hf', ?_⟩
  rw [redPrimeCert_mapR ι T (nfFns p s') (nfFns p s) hag] at hP2
  refine baseSearch_complete (nfFns p s) T _ hP2 rfl (fun x _ ↦
    ⟨x.val, by have := ZMod.val_lt x; omega, ZMod.natCast_zmod_val x⟩)
    (by show irrP < p + irrP + 1; omega)

end CurveNF
