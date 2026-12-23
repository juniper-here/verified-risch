import VerifiedRisch.T3TorsDivGE
import VerifiedRisch.T3BaseSearch
import RischTragerBronstein.Torsion.PlaceComplete

/-!
# T3d: the search for the multiplier `m_p m_q` (N7b, part 3)

Over a number field `K = ℚ[θ]/(M)` (any irreducible `M ∈ ℚ[x]`), the multiplier of the two-prime
torsion dichotomy is found by a search with one size `B`:

* `simpleRootsMod mZ p`: the simple roots modulo `p` of `mZ = intCoeffs M` (`M` with its
  denominators cleared); each gives the reduction `nfFns p s` (`θ ↦ s`), valid for any `M`
  (**`nfFns_valid'`**, the version of RTB's `nfFns_valid` without integral coefficients);
* `sideAt`: at a prime `p < B`, the first simple root `s`, base candidate `Pr` (`candidates`, the
  base search's list) passing `primeCheck`, and prime data `Q` from RTB's `autoPlaceData` (the
  multiplier search up to `B`) passing `Pc.primeCheck` at `Pr`'s abscissas; it returns `Q.mp`;
* `mmAt`: the product `m_p m_q` of the first two primes below `B` where `sideAt` succeeds.

**`mmAt_spec`**: what `mmAt` returns is `Qp.mp * Qq.mp` for two distinct primes with valid
reductions and passing checks. **`mmAt_dich`**: so it is a multiplier for which RTB's two-prime
dichotomy holds (`torsion_dich_divGE`): if some positive multiple of the place certificate's
divisor is principal, its `mm`-th multiple is.
-/

open Polynomial HahnSeries IntermediateField

namespace Curves

open Differential LaurentSeries CPoly Sup GTors

section Valid

variable {p : ℕ} [Fact p.Prime] {M : CPoly ℚ} [Fact (Irreducible (toPoly M))]

/-- **The reduction `θ ↦ s` is valid** at a simple root `s` modulo `p` of any integer multiple `mZ`
of `M` (`M` need not have integral coefficients). -/
theorem nfFns_valid' (mZ : ℤ[X]) {d : ℚ} (hd : d ≠ 0)
    (hmZ : mZ.map (Int.castRingHom ℚ) = Polynomial.C d * toPoly M) (s : ZMod p)
    (hs : (mZ.map (Int.castRingHom (ZMod p))).eval s = 0)
    (hs' : ((derivative mZ).map (Int.castRingHom (ZMod p))).eval s ≠ 0) :
    ∃ φ : NFC.NF M →+* ℚ_[p], RedValid p (nfFns (M := M) p s) φ := by
  obtain ⟨z, hz, hzs⟩ := Jac.hensel_root_red mZ s hs hs'
  have hroot : (toPoly M).eval₂ (algebraMap ℚ ℚ_[p]) (z : ℚ_[p]) = 0 := by
    have hcoe : (PadicInt.Coe.ringHom (aeval z mZ) : ℚ_[p]) =
        aeval (PadicInt.Coe.ringHom z) mZ := by
      rw [aeval_def, aeval_def, hom_eval₂]
      congr 1
    have h0 : aeval (z : ℚ_[p]) (mZ.map (Int.castRingHom ℚ)) = 0 := by
      rw [show mZ.map (Int.castRingHom ℚ) = mZ.map (algebraMap ℤ ℚ) from rfl,
        aeval_map_algebraMap, show (z : ℚ_[p]) = PadicInt.Coe.ringHom z from rfl, ← hcoe, hz,
        map_zero]
    rw [hmZ, aeval_def, eval₂_mul, eval₂_C] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd ((algebraMap ℚ ℚ_[p]).injective (h.trans (map_zero _).symm)) hd
    · exact h
  refine ⟨(AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) (z : ℚ_[p]) hroot).comp (NFC.toARHom M),
    fun x hx ↦ ?_⟩
  obtain ⟨w, hw, hwr⟩ := Jac.exists_lift_list z x.1 hx
  refine ⟨w, ?_, ?_⟩
  · rw [show (algebraMap ℤ_[p] ℚ_[p]) w = (w : ℚ_[p]) from rfl, hw]
    simp only [RingHom.comp_apply]
    exact AdjoinRoot.lift_mk _ _
  · rw [hwr, hzs]; rfl

end Valid

section Search

variable {M : CPoly ℚ} [Fact (Irreducible (toPoly M))]

/-- The simple roots modulo `p` of an integer polynomial. -/
def simpleRootsMod (mZ : List ℤ) (p : ℕ) : List (ZMod p) :=
  (zmodList p).filter fun s ↦
    decide (Kron.evalC (mZ.map (Int.cast : ℤ → ZMod p)) s = 0) &&
      decide (Kron.evalC (CPoly.deriv (mZ.map (Int.cast : ℤ → ZMod p))) s ≠ 0)

lemma toPoly_map_intCast {p : ℕ} (mZ : List ℤ) :
    toPoly (mZ.map (Int.cast : ℤ → ZMod p)) = (toPoly mZ).map (Int.castRingHom (ZMod p)) := by
  rw [← toPoly_mapHom]; rfl

lemma mem_simpleRootsMod {mZ : List ℤ} {p : ℕ} {s : ZMod p} (h : s ∈ simpleRootsMod mZ p) :
    ((toPoly mZ).map (Int.castRingHom (ZMod p))).eval s = 0 ∧
      ((derivative (toPoly mZ)).map (Int.castRingHom (ZMod p))).eval s ≠ 0 := by
  simp only [simpleRootsMod, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, h1, h2⟩ := h
  rw [Kron.evalC_eq, toPoly_map_intCast] at h1
  rw [Kron.evalC_eq, CPoly.toPoly_deriv, toPoly_map_intCast] at h2
  exact ⟨h1, by rwa [Polynomial.derivative_map] at h2⟩

lemma mem_simpleRootsMod_iff {mZ : List ℤ} {p : ℕ} [Fact p.Prime] {s : ZMod p} :
    s ∈ simpleRootsMod mZ p ↔
      ((toPoly mZ).map (Int.castRingHom (ZMod p))).eval s = 0 ∧
        ((derivative (toPoly mZ)).map (Int.castRingHom (ZMod p))).eval s ≠ 0 := by
  refine ⟨mem_simpleRootsMod, fun ⟨h1, h2⟩ ↦ ?_⟩
  simp only [simpleRootsMod, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨mem_zmodList s, ?_, ?_⟩
  · rw [Kron.evalC_eq, toPoly_map_intCast]; exact h1
  · rw [Kron.evalC_eq, CPoly.toPoly_deriv, toPoly_map_intCast, Polynomial.derivative_map]
    exact h2

variable (mZ : List ℤ) (T : GlobalCert (NFC.NF M)) (Pc : PlaceCert (NFC.NF M)) (B : ℕ)

/-- The prime data at one prime: a simple root `s`, a base candidate passing `primeCheck` and
prime data for the places passing `Pc.primeCheck`; the multiplier `m_p`. -/
def sideAt (p : ℕ) [Fact p.Prime] : Option ℕ :=
  (simpleRootsMod mZ p).findSome? fun s ↦
    (candidates (nfFns (M := M) p s) T B).findSome? fun Pr ↦
      if primeCheck (nfFns (M := M) p s) T Pr then
        (autoPlaceData (nfFns (M := M) p s) T Pc B).bind fun Q ↦
          if Pc.primeCheck (nfFns (M := M) p s) T.Fc T.n T.I.δL T.I.Bc T.I.Dc Pr.xs Q then
            some Q.mp
          else none
      else none

/-- The primes below `B` with prime data, and their multipliers. -/
def sidesAt : List (ℕ × ℕ) :=
  (List.range B).filterMap fun p ↦
    if hp : p.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      (sideAt mZ T Pc B p).map fun m ↦ (p, m)
    else none

/-- **The multiplier `m_p m_q`** at size `B`: the first two primes with prime data. -/
def mmAt : Option ℕ :=
  match sidesAt mZ T Pc B with
  | a :: b :: _ => some (a.2 * b.2)
  | _ => none

variable {mZ T Pc B}

lemma sideAt_spec {p : ℕ} [Fact p.Prime] {m : ℕ} (h : sideAt mZ T Pc B p = some m) :
    ∃ s ∈ simpleRootsMod mZ p, ∃ (Pr : PrimeCert p) (Q : PlaceCert.PrimeData p),
      primeCheck (nfFns (M := M) p s) T Pr = true ∧
      Pc.primeCheck (nfFns (M := M) p s) T.Fc T.n T.I.δL T.I.Bc T.I.Dc Pr.xs Q = true ∧
      Q.mp = m := by
  obtain ⟨s, hs, h1⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨Pr, -, h2⟩ := List.exists_of_findSome?_eq_some h1
  split_ifs at h2 with hP
  obtain ⟨Q, -, h3⟩ := Option.bind_eq_some_iff.mp h2
  split_ifs at h3 with hQ
  exact ⟨s, hs, Pr, Q, hP, hQ, Option.some.inj h3⟩

lemma mem_sidesAt {a : ℕ × ℕ} (h : a ∈ sidesAt mZ T Pc B) :
    a.1 < B ∧ ∃ hp : a.1.Prime, haveI : Fact a.1.Prime := ⟨hp⟩; sideAt mZ T Pc B a.1 = some a.2 := by
  obtain ⟨p, hp, h1⟩ := List.mem_filterMap.mp h
  split_ifs at h1 with hpr
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h1
  exact ⟨List.mem_range.mp hp, hpr, hm⟩

lemma sidesAt_pairwise : (sidesAt mZ T Pc B).Pairwise fun a b ↦ a.1 < b.1 := by
  unfold sidesAt
  refine List.Pairwise.filterMap _ (fun p q hpq a ha b hb ↦ ?_) (List.pairwise_lt_range)
  split_ifs at ha hb
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨m', -, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact hpq

/-- **What `mmAt` returns**: `Qp.mp * Qq.mp` for two distinct primes, simple roots of `mZ`, prime
certificates and prime data passing the checks. -/
theorem mmAt_spec {mm : ℕ} (h : mmAt mZ T Pc B = some mm) :
    ∃ (p q : ℕ) (_ : Fact p.Prime) (_ : Fact q.Prime), p ≠ q ∧
      ∃ sp ∈ simpleRootsMod mZ p, ∃ sq ∈ simpleRootsMod mZ q,
      ∃ (Pp : PrimeCert p) (Qp : PlaceCert.PrimeData p) (Pq : PrimeCert q)
        (Qq : PlaceCert.PrimeData q),
        primeCheck (nfFns (M := M) p sp) T Pp = true ∧
        Pc.primeCheck (nfFns (M := M) p sp) T.Fc T.n T.I.δL T.I.Bc T.I.Dc Pp.xs Qp = true ∧
        primeCheck (nfFns (M := M) q sq) T Pq = true ∧
        Pc.primeCheck (nfFns (M := M) q sq) T.Fc T.n T.I.δL T.I.Bc T.I.Dc Pq.xs Qq = true ∧
        mm = Qp.mp * Qq.mp := by
  unfold mmAt at h
  have hpw := sidesAt_pairwise (mZ := mZ) (T := T) (Pc := Pc) (B := B)
  rcases hL : sidesAt mZ T Pc B with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rw [hL] at h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  obtain rfl := (Option.some.inj h).symm
  rw [hL] at hpw
  have hab : a.1 < b.1 := List.rel_of_pairwise_cons hpw List.mem_cons_self
  obtain ⟨-, hpa, ha⟩ := mem_sidesAt (hL ▸ List.mem_cons_self : a ∈ sidesAt mZ T Pc B)
  obtain ⟨-, hpb, hb⟩ := mem_sidesAt
    (hL ▸ List.mem_cons_of_mem _ List.mem_cons_self : b ∈ sidesAt mZ T Pc B)
  have : Fact a.1.Prime := ⟨hpa⟩
  have : Fact b.1.Prime := ⟨hpb⟩
  obtain ⟨sp, hsp, Pp, Qp, h1, h2, h3⟩ := sideAt_spec ha
  obtain ⟨sq, hsq, Pq, Qq, h4, h5, h6⟩ := sideAt_spec hb
  exact ⟨a.1, b.1, inferInstance, inferInstance, hab.ne, sp, hsp, sq, hsq, Pp, Qp, Pq, Qq,
    h1, h2, h4, h5, by rw [h3, h6]⟩

/-- **The searched multiplier satisfies the two-prime dichotomy** (`torsion_dich_divGE`), with
`mZ = intCoeffs M`: if some positive multiple of the place certificate's divisor has a principal
witness over `C ⊇ K`, so does its `mm`-th multiple. -/
theorem mmAt_dich {C L Kb : Type*} [Field C] [Field L] [Algebra C L] [Field Kb]
    [Algebra C Kb] [IsAlgClosed Kb] (S : CurveData C L) (ι : (NFC.NF M) →+* C)
    (hSF : S.F = (toB T.Fc).map (mapRingHom ι)) (hT : T.globalCheckR = true)
    (hPc : Pc.check T.Fc T.n = true) {mm : ℕ} (h : mmAt (CPoly.intCoeffs M) T Pc B = some mm)
    (hN : ∀ j : Fin Pc.fib.length, 0 < Pc.fN j)
    (hsC : ∀ j : Fin Pc.fib.length, S.F.map (branchSub (C := C) (K := C) (Pc.fN j)
      (ι (Pc.fα j))) = ∏ k : Fin S.F.natDegree, (X - Polynomial.C (rCC ι T.Fc Pc j k)))
    (ΓK : Fin Pc.fib.length → LaurentSeries Kb → ℕ)
    (hΓK : ∀ (j : Fin Pc.fib.length) (k : Fin S.F.natDegree),
      ΓK j (lmap (algebraMap C Kb) (rCC ι T.Fc Pc j k)) = Pc.rs j k * Pc.Γp.getD (Pc.rπ j k) 0) :
    (∃ M', 0 < M' ∧ ∃ γ : C⟮S.x⟯⟮S.y⟯, γ ≠ 0 ∧ S.DivGE (fun j : Fin Pc.fib.length ↦ ι (Pc.fα j))
      (fun j ↦ Pc.fN j) hN
      (fun j ↦ List.ofFn fun k ↦ lmap (algebraMap C Kb) (rCC ι T.Fc Pc j k))
      (fun j ↦ S.split_lmap (Pc.fN j) (ι (Pc.fα j)) (fun k ↦ rCC ι T.Fc Pc j k) (hsC j))
      (fun j r ↦ M' * ΓK j r) (M' * Pc.cΓ) γ) →
    ∃ γ : C⟮S.x⟯⟮S.y⟯, γ ≠ 0 ∧ S.DivGE (fun j : Fin Pc.fib.length ↦ ι (Pc.fα j))
      (fun j ↦ Pc.fN j) hN
      (fun j ↦ List.ofFn fun k ↦ lmap (algebraMap C Kb) (rCC ι T.Fc Pc j k))
      (fun j ↦ S.split_lmap (Pc.fN j) (ι (Pc.fα j)) (fun k ↦ rCC ι T.Fc Pc j k) (hsC j))
      (fun j r ↦ mm * ΓK j r) (mm * Pc.cΓ) γ := by
  obtain ⟨p, q, _, _, hpq, sp, hsp, sq, hsq, Pp, Qp, Pq, Qq, h1, h2, h3, h4, rfl⟩ := mmAt_spec h
  have hd : ((CPoly.denProd M : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (CPoly.denProd_pos M).ne'
  obtain ⟨hsp1, hsp2⟩ := mem_simpleRootsMod hsp
  obtain ⟨hsq1, hsq2⟩ := mem_simpleRootsMod hsq
  obtain ⟨φp, hφp⟩ := nfFns_valid' (M := M) (toPoly (CPoly.intCoeffs M)) hd
    (CPoly.toPoly_intCoeffs M) sp hsp1 hsp2
  obtain ⟨φq, hφq⟩ := nfFns_valid' (M := M) (toPoly (CPoly.intCoeffs M)) hd
    (CPoly.toPoly_intCoeffs M) sq hsq1 hsq2
  exact torsion_dich_divGE S ι T hSF hT Pc hPc hpq (nfFns p sp) φp hφp Pp h1 Qp h2
    (nfFns q sq) φq hφq Pq h3 Qq h4 hN hsC ΓK hΓK

end Search

end Curves
