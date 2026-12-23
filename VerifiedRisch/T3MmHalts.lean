import VerifiedRisch.T3MmSearch
import VerifiedRisch.T3PrimeSide
import VerifiedRisch.T3BaseHalts2
import RischTragerBronstein.Torsion.PlaceCompleteExt
import RischTragerBronstein.Torsion.NonTorsExist3

/-!
# T3d: the multiplier search halts (N7b, part 3)

* **`prime_side_auto`**: at a good prime, for the lifted place certificates `Ds t`, there is one
  bound `m_p` such that RTB's multiplier search `autoPlaceData` up to any `B ≥ m_p` succeeds on
  `Ds t` and its answer passes `primeCheck`, once `t` dominates `B s Γ_π + N_j μ_j` (the version of
  `prime_side_lift'` for the search, from RTB's `exists_placeWit_ext`);
* `exists_mem_candidates`: the core of `baseSearch_complete` (a passing certificate of RTB's
  reduced shape gives a passing candidate with the same abscissas);
* `mmLift T P ζf j₀ B`: the search `mmAt` at size `B` on the lifted place certificate at the
  precision `tOf B` (above `B s Γ_π + N_j μ_j` for every fibre root);
* **`mmLift_halts`**: for positive genus and a defining polynomial with integer coefficients,
  some size `B` succeeds. The base points of the characteristic-`0` prime certificate (in a larger
  field, `exists_char0Base_ext`) are integers chosen away from the special points, so the place
  checks hold in characteristic `0` (`Char0Pl`); at all large primes with a simple root of the
  larger field's polynomial, the transported prime certificate is a candidate and the place data
  are good (`evG_goodPl`), so `prime_side_auto` applies at two such primes `p < q`.

Open for the decision procedure: genus `0` (no base points; there every degree-`0` divisor is
principal, which needs its own argument) and a defining polynomial with non-integer coefficients
(the search itself, `mmAt`, already handles it: `nfFns_valid'`).
-/

open Polynomial EllQuad.QCoords

namespace Curves

open CPoly Sup

variable {M : CPoly ℚ} [Fact (Irreducible (toPoly M))]
variable {C L : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field L] [CharZero L] [Algebra C L]

namespace PlCert

variable (S : CurveData C L) {P : CurveProb (NFC.NF M)} {ψ : NFC.NF M →+* C}
  (hSF : S.F = (toB P.Fc).map (mapRingHom ψ)) (hV : P.ValidFacts)
  (ζf : NFC.NF M × BranchCert (NFC.NF M) → NFC.NF M) (j₀ : Fin (dim (NFC.NF M)))
  (h : PtsOK P ζf) (hζf : ZetaOK ζf)
include hSF hV h hζf

/-- **The multiplier search succeeds at a good prime for the lifted place certificates**, for any
prime certificate `Pr` that passes `primeCheck`. -/
theorem prime_side_auto (T : GlobalCert (NFC.NF M)) (hTF : T.Fc = P.Fc) (hTn : T.n = P.n)
    (hglob : GlobalFacts T) (xs : List (NFC.NF M))
    (hpl : Char0Pl T.Fc T.n T.I.Dc xs (Ds P ζf j₀ 0))
    {p : ℕ} [Fact p.Prime] (R : RedFns p (NFC.NF M)) (hNF : NFRed p R)
    (φ : NFC.NF M →+* ℚ_[p]) (hR : RedValid p R φ)
    (hM : toPoly M ∈ lifts (ratSub p).subtype) (hlc : (toPoly M).leadingCoeff⁻¹ ∈ ratSub p)
    (Pr : PrimeCert p) (hprim : primeCheck R T Pr = true) (hPrx : Pr.xs = xs.map R.red)
    (hGP : GoodPl R T.Fc T.n T.I.Dc xs (Ds P ζf j₀ 0)) :
    ∃ mm : ℕ, 0 < mm ∧ ∀ t B, mm ≤ B → (∀ j < P.pts.length, ∀ k < T.n,
        B * ((Ds P ζf j₀ 0).rs j k * (Ds P ζf j₀ 0).Γp.getD ((Ds P ζf j₀ 0).rπ j k) 0) +
          (Ds P ζf j₀ 0).fN j * muD T.I.Dc ((Ds P ζf j₀ 0).fα j) 1 ≤ t) →
      ∃ Q : PlaceCert.PrimeData p, autoPlaceData R T (Ds P ζf j₀ t) B = some Q ∧
        (Ds P ζf j₀ t).primeCheck R T.Fc T.n T.I.δL T.I.Bc T.I.Dc (xs.map R.red) Q = true := by
  set D := Ds P ζf j₀ with hD
  have hchk : ∀ t, (D t).Facts T.Fc T.n := fun t ↦ by
    rw [hTF, hTn]; exact Ds_facts S hSF hV ζf j₀ h hζf t
  have hPF := primeCheck_spec R hprim
  have hirr := (irr_all R φ hR T hglob _ hPF).2.2
  obtain ⟨hn0, hmon, hdeg, -⟩ := hglob.shape
  set SK := stdCurve (toB T.Fc) hmon (by rw [hdeg]; exact hn0) hirr
  have hSK : SK.F = toB T.Fc := rfl
  have hSKn : SK.F.natDegree = T.n := hdeg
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
  -- one multiplier for the whole family (RTB's `exists_placeWit_ext`)
  obtain ⟨mm, hmm, hw⟩ := exists_placeWit_ext R φ hR SK T hSK hglob Pr hPF (D 0)
    (by rw [hSKn]; exact hchk 0) (by rw [hPrx]; exact hpre0)
  refine ⟨mm, hmm, fun t B hB hbound ↦ ?_⟩
  have hDok : ∀ c ∈ T.I.Dc, R.ok c = true := fun c hc ↦ (hGP.Dg c hc).1
  have hNj : ∀ j < (D 0).fib.length, 0 < (D 0).fN j := fun j hj ↦ by
    obtain ⟨hπj, -, hs, hN, -⟩ := (hpl.facts.rt j hj).2 0 hn0
    rw [hN]; exact Nat.mul_pos hs (hpl.facts.pl _ hπj).2.1
  have hfα : ∀ j, (D t).fα j = (D 0).fα j := fun j ↦ by simp only [PlaceCert.fα, hfib t]
  have hfN : ∀ j, (D t).fN j = (D 0).fN j := fun j ↦ by simp only [PlaceCert.fN, hfib t]
  have hrs : ∀ j k, (D t).rs j k = (D 0).rs j k := fun j k ↦ by simp only [PlaceCert.rs, hrt t]
  have hrπ : ∀ j k, (D t).rπ j k = (D 0).rπ j k := fun j k ↦ by simp only [PlaceCert.rπ, hrt t]
  have hside : testSideN T.n (T.I.Dc.map R.red) ((D t).map R.red).αs
      (((D t).map R.red).fcerts T.n) (((D t).map R.red).bL T.n mm) = true := by
    refine testSideN_of_tpM _ _ _ _ (fun j hj ↦ ?_) (fun j hj k hk ↦ ?_)
    · rw [PlaceCert.map_fib_length, hfib t] at hj
      rw [PlaceCert.map_fα _ _ _ (by rw [hfib t]; exact hj), PlaceCert.map_fN _ _ _
        (by rw [hfib t]; exact hj), hfα, hfN]
      exact (muD_red R hR hDok (hGP.α j hj).1 (hpl.Dne j hj) (hGP.μ j hj) (hNj j hj)).2
    · rw [PlaceCert.map_fib_length, hfib t] at hj
      have hjt : j < (D t).fib.length := by rw [hfib t]; exact hj
      have h1 : j < (D t).rt.length := by rw [(hchk t).rtl]; exact hjt
      have h2 : k < ((D t).rt.getD j []).length := by rw [((hchk t).rt j hjt).1]; exact hk
      rw [PlaceCert.map_rs _ _ _ _ h1 h2, PlaceCert.map_rπ _ _ _ _ h1 h2, PlaceCert.map_Γp,
        PlaceCert.map_tp, PlaceCert.map_fα _ _ _ hjt, PlaceCert.map_fN _ _ _ hjt, hrs, hrπ, hΓp t,
        hfα, hfN]
      rw [(muD_red R hR hDok (hGP.α j hj).1 (hpl.Dne j hj) (hGP.μ j hj) (hNj j hj)).1,
        (muD_mul T.I.Dc _ (hNj j hj) (hpl.Dne j hj)).1]
      have h1 := hbound j (by rw [← hfl]; exact hj) k hk
      have h2 := lift_tp ζf j₀ hV h t (by rw [← hfl]; exact hj)
      have h3 : mm * ((D 0).rs j k * (D 0).Γp.getD ((D 0).rπ j k) 0) ≤
          B * ((D 0).rs j k * (D 0).Γp.getD ((D 0).rπ j k) 0) := Nat.mul_le_mul_right _ hB
      show _ ≤ (cert (liftP P t) ζf j₀).tp.getD j 0
      omega
  have hsome := hw (D t) (hfib t) (hrt t) (hΓp t) (hcΓ t) (hpl' t)
    (fun π hπ' ↦ ⟨(hπ t π hπ').1, (hπ t π hπ').2.1, (hπ t π hπ').2.2.1, fun i hi ↦
      getD_of_prefix (hπ t π hπ').2.2.2 (lt_of_lt_of_le hi (hlen π hπ'))⟩)
    (by rw [hSKn]; exact hchk t) (by rw [hPrx]; exact hpreT t) hside
  have hauto : (autoPlaceData R T (D t) B).isSome := by
    refine firstM_isSome _ (a := mm) (List.mem_map.mpr ⟨mm - 1, List.mem_range.mpr (by omega),
      by omega⟩) ?_
    rw [Option.isSome_map]
    exact hsome
  obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hauto
  exact ⟨Q, hQ, autoPlaceData_spec R (hpreT t) hQ⟩

end PlCert

end Curves

namespace Curves

open CPoly Sup

/-- **A passing candidate of RTB's reduced shape is in the search list** (with its abscissas):
the core of `baseSearch_complete`. -/
lemma exists_mem_candidates {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [DecidableEq K]
    (R : RedFns p K) (T : GlobalCert K) {B : ℕ} (P : PrimeCert p) (h : primeCheck R T P = true)
    (hP : P = { certOf R T P.xs P.ys P.irrP with lam := P.lam, Ls := P.Ls })
    (hx : ∀ x ∈ P.xs, ∃ m < B, (m : ZMod p) = x) (hirr : P.irrP < B) :
    ∃ C ∈ candidates R T B, primeCheck R T C = true ∧ C.xs = P.xs := by
  have hF := primeCheck_spec R h
  set C := certOf R T P.xs P.ys P.irrP with hC
  have hCok : primeCheck R T C = true := by
    have := primeCheck_with R T P h (lamOf P.xs.length T.n T.I.δL (T.I.Bc.map (redBL R)) P.xs P.ys)
      (lsOf P.xs.length T.n (T.I.Bc.map (redBL R)) P.xs P.ys) (nsCheck_lamOf _ _ _ _ _ _ hF.ns)
      (detCheck_lsOf _ _ _ _ _ hF.det)
    rw [hP] at this
    exact this
  have hmem : C ∈ candidates R T B := by
    refine List.mem_flatMap.2 ⟨P.xs, ?_, List.mem_flatMap.2 ⟨P.ys, ?_, ?_⟩⟩
    · have hg : P.xs.length = baseGenus T := by have := hF.gen; unfold baseGenus; omega
      rw [xsCands, ← hg]
      refine mem_replicate_sections _ _ fun x hx' ↦ ?_
      obtain ⟨m, hm, rfl⟩ := hx x hx'
      exact List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩
    · refine mem_ys_sections _ _ hF.ysl fun i hi ↦ ?_
      obtain ⟨hl, hnd, -, hk⟩ := hF.base i hi
      refine mem_ysCands hl hnd fun y hy ↦ ?_
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hy
      have := (hk k (by rw [← hl]; exact hk')).1
      rwa [List.getD_eq_getElem _ _ hk'] at this
    · exact List.mem_map.2 ⟨P.irrP, List.mem_range.2 hirr, rfl⟩
  exact ⟨C, hmem, hCok, rfl⟩

/-- The precision of the place certificate tried at size `B`: above `B s Γ_π + N_j μ_j` for every
fibre root. -/
def tOf {K : Type*} [Field K] [DecidableEq K] (T : GlobalCert K) (D0 : PlaceCert K) (np B : ℕ) :
    ℕ :=
  ∑ j ∈ Finset.range np, ∑ k ∈ Finset.range T.n,
    (B * (D0.rs j k * D0.Γp.getD (D0.rπ j k) 0) + D0.fN j * muD T.I.Dc (D0.fα j) 1)

lemma le_tOf {K : Type*} [Field K] [DecidableEq K] (T : GlobalCert K) (D0 : PlaceCert K)
    (np B : ℕ) {j k : ℕ} (hj : j < np) (hk : k < T.n) :
    B * (D0.rs j k * D0.Γp.getD (D0.rπ j k) 0) + D0.fN j * muD T.I.Dc (D0.fα j) 1 ≤
      tOf T D0 np B := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ ∑ k ∈ Finset.range T.n,
    (B * (D0.rs j k * D0.Γp.getD (D0.rπ j k) 0) + D0.fN j * muD T.I.Dc (D0.fα j) 1))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hj))
  exact Finset.single_le_sum (f := fun k ↦
    B * (D0.rs j k * D0.Γp.getD (D0.rπ j k) 0) + D0.fN j * muD T.I.Dc (D0.fα j) 1)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)

/-- **The size-`B` search over the lifted place certificates.** -/
def mmLift {M : CPoly ℚ} [Fact (Irreducible (toPoly M))] (T : GlobalCert (NFC.NF M))
    (P : CurveProb (NFC.NF M)) (ζf : NFC.NF M × BranchCert (NFC.NF M) → NFC.NF M)
    (j₀ : Fin (EllQuad.QCoords.dim (NFC.NF M))) (B : ℕ) : Option ℕ :=
  mmAt (CPoly.intCoeffs M) T
    (PlCert.Ds P ζf j₀ (tOf T (PlCert.Ds P ζf j₀ 0) P.pts.length B)) B

end Curves

namespace CurveNF

open Filter CPoly NFC Jac Curves Sup

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))]

omit [Fact (Irreducible (toPoly f))] in
lemma toPoly_intCoeffs_eq (fZ : ℤ[X]) (hfZ : toPoly f = fZ.map (Int.castRingHom ℚ)) :
    toPoly (CPoly.intCoeffs f) = Polynomial.C (CPoly.denProd f : ℤ) * fZ := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  rw [CPoly.toPoly_intCoeffs, Polynomial.map_mul, Polynomial.map_C, hfZ]
  simp

omit [Fact (Irreducible (toPoly f))] in
/-- A simple root of an integral `f` modulo a prime above the common denominator is one of the
search's roots. -/
lemma mem_simpleRootsMod_intCoeffs (fZ : ℤ[X]) (hfZ : toPoly f = fZ.map (Int.castRingHom ℚ))
    {p : ℕ} [Fact p.Prime] (hp : CPoly.denProd f < p) {s : ZMod p}
    (hs : (fZ.map (Int.castRingHom (ZMod p))).eval s = 0)
    (hs' : ((derivative fZ).map (Int.castRingHom (ZMod p))).eval s ≠ 0) :
    s ∈ simpleRootsMod (CPoly.intCoeffs f) p := by
  have hd : ((CPoly.denProd f : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ absurd (Nat.le_of_dvd (CPoly.denProd_pos f) h) (by omega)
  rw [mem_simpleRootsMod_iff, toPoly_intCoeffs_eq fZ hfZ, derivative_C_mul]
  simp only [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, hs, mul_zero, true_and]
  refine mul_ne_zero ?_ hs'
  simpa using hd

lemma two_le_of_mem {α : Type*} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ x y rest, l = x :: y :: rest := by
  rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp at ha
  · simp only [List.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
  · exact ⟨x, y, rest, rfl⟩

/-- **The multiplier search halts** (positive genus, any defining polynomial): for some size
`B`, `mmLift` finds two primes with prime data for the lifted place certificates. -/
theorem mmLift_halts' {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [CharZero Kc]
    [IsAlgClosed Kc] [CharZero E]
    {z : QB}
    (hz : aeval z (toPoly f) = 0) (S : CurveData Kc E) (P : CurveProb (NF f))
    (hSF : S.F = (toB P.Fc).map (mapRingHom ((liftK (Kc := Kc)).comp (rho f hz))))
    (hV : P.ValidFacts) (ζf : NF f × BranchCert (NF f) → NF f)
    (j₀ : Fin (EllQuad.QCoords.dim (NF f))) (h : PlCert.PtsOK P ζf) (hζf : PlCert.ZetaOK ζf)
    (T : GlobalCert (NF f)) (hT : T.globalCheck = true) (hαL : T.αL = []) (hyL : T.yL = [])
    (hTF : T.Fc = P.Fc) (hTn : T.n = P.n) (hg0 : 0 < baseGenus T) :
    ∃ B, (mmLift T P ζf j₀ B).isSome := by
  classical
  set fZ : ℤ[X] := toPoly (CPoly.intCoeffs f) with hfZdef
  have hd : (CPoly.denProd f : ℚ) ≠ 0 := by exact_mod_cast (CPoly.denProd_pos f).ne'
  have hfZ : fZ.map (Int.castRingHom ℚ) = Polynomial.C (CPoly.denProd f : ℚ) * toPoly f :=
    CPoly.toPoly_intCoeffs f
  have hTf := globalCheck_spec hT
  set ψ0 : NF f →+* Kc := (liftK (Kc := Kc)).comp (rho f hz) with hψ0
  have hSF' : S.F = (toB T.Fc).map (mapRingHom ψ0) := by rw [hTF]; exact hSF
  set D0 := PlCert.Ds P ζf j₀ 0 with hD0
  set bad : Finset Kc := (Finset.range D0.fib.length).image fun j ↦ ψ0 (D0.fα j) with hbad
  obtain ⟨N, hNi, nZ, hnZ, hM⟩ := exists_char0Base_ext f hz S T hT hαL hyL hSF' hg0 bad
  have : Fact (Irreducible (toPoly N)) := ⟨hNi⟩
  obtain ⟨r, hr, xs, ys, lam, Ls, irrP, hC, hxs⟩ := hM
  set ι := embC f N hr with hι
  -- the abscissas: natural numbers away from the special points
  obtain ⟨ms, hms, hmsbad⟩ : ∃ ms : List ℕ, xs = ms.map (fun m : ℕ ↦ (m : NF N)) ∧
      ∀ m ∈ ms, (m : Kc) ∉ bad := by
    clear hC
    induction xs with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons x xs ih =>
      obtain ⟨ms, h1, h2⟩ := ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)
      obtain ⟨m, rfl, hm⟩ := hxs x List.mem_cons_self
      exact ⟨m :: ms, by rw [h1]; rfl, fun m' hm' ↦ by
        rcases List.mem_cons.mp hm' with rfl | hm'
        · exact hm
        · exact h2 m' hm'⟩
  set xsK : List (NF f) := ms.map (fun m : ℕ ↦ (m : NF f)) with hxsK
  have hxsι : xs = xsK.map ι := by
    rw [hms, hxsK, List.map_map]
    exact List.map_congr_left fun m _ ↦ (map_natCast ι m).symm
  -- the place checks in characteristic `0`
  have hpl : Char0Pl T.Fc T.n T.I.Dc xsK D0 := by
    refine ⟨?_, fun j _ ↦ muD_lt_of_ne _ (toPoly_ne_zero_of_getLast hTf.Dlast) _,
      fun j hj i hi heq ↦ ?_⟩
    · rw [hTF, hTn]; exact PlCert.Ds_facts S hSF hV ζf j₀ h hζf 0
    · have hi' : i < ms.length := by simpa [hxsK] using hi
      rw [hxsK, List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map] at heq
      apply hmsbad _ (List.getElem_mem hi')
      rw [← map_natCast ψ0, ← heq]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  -- all large primes are good
  have h1 := ev_primeCheck (T.mapR ι) xs ys lam Ls irrP hC
  have h2 := ev_transport' fZ nZ hd hfZ hnZ hr T hTf hαL hyL
  have h3 := ev_agree' fZ nZ hd hfZ hnZ hr (T.ptsEnts ++ xsK)
  have h4 := evG_goodPl (M := f) T.Fc T.n T.I.Dc xsK D0
  have h5 := ev_nfM (M := f)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and (Filter.Eventually.and h4 h5))))
  -- one good prime
  have hside : ∀ (p : ℕ) (hp : p.Prime), N0 ≤ p → CPoly.denProd f < p → ∀ s' : ZMod p,
      (nZ.map (Int.castRingHom (ZMod p))).eval s' = 0 →
      ((derivative nZ).map (Int.castRingHom (ZMod p))).eval s' ≠ 0 →
      ∃ mmp, ∀ B, mmp ≤ B → p + irrP + 1 ≤ B →
        haveI : Fact p.Prime := ⟨hp⟩
        (sideAt (CPoly.intCoeffs f) T
          (PlCert.Ds P ζf j₀ (tOf T D0 P.pts.length B)) B p).isSome := by
    intro p hp hpN hpd s' hs hs'
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hN0 p hpN
    obtain ⟨φ', hφ'⟩ := nfFns_valid p nZ hnZ s' hs hs'
    have hP1 := hp1 inferInstance (nfFns p s') (nfRed_nfFns p s') φ' hφ'
    obtain ⟨hf0, hf', htr⟩ := hp2 inferInstance s' hs hs'
    have hP2 := htr _ hP1
    have hag := hp3 inferInstance s' hs hs'
    set s := redL p s' r.1 with hsdef
    rw [redPrimeCert_mapR ι T (nfFns p s') (nfFns p s)
      (fun a ha ↦ hag a (List.mem_append_left _ ha))] at hP2
    set Pr := { certOf (nfFns (M := f) p s) T (xs.map (nfFns (M := N) p s').red)
        (ys.map fun l : List (NF N) ↦ l.map (nfFns (M := N) p s').red) irrP with
      lam := lam.map fun l : List (NF N) ↦ l.map (nfFns (M := N) p s').red,
      Ls := Ls.map fun L : List (List (NF N)) ↦
        L.map fun l : List (NF N) ↦ l.map (nfFns (M := N) p s').red } with hPr
    have hPrx : Pr.xs = xsK.map (nfFns (M := f) p s).red := by
      show xs.map (nfFns (M := N) p s').red = _
      rw [hxsι, List.map_map]
      exact List.map_congr_left fun a ha ↦ hag a (List.mem_append_right _ ha)
    obtain ⟨φ, hφ⟩ := nfFns_valid' fZ hd hfZ s hf0 hf'
    obtain ⟨hMp, hlcp⟩ := hp5 inferInstance
    obtain ⟨mmp, -, hauto⟩ := PlCert.prime_side_auto S hSF hV ζf j₀ h hζf T hTF hTn hTf xsK hpl
      (nfFns p s) (nfRed_nfFns p s) φ hφ hMp hlcp Pr hP2 hPrx (hp4 _ (nfRed_nfFns p s))
    refine ⟨mmp, fun B hB hpB ↦ ?_⟩
    obtain ⟨Q, hQ, hQc⟩ := hauto (tOf T D0 P.pts.length B) B hB
      (fun j hj k hk ↦ le_tOf T D0 _ B hj hk)
    obtain ⟨Cd, hCmem, hCok, hCxs⟩ := exists_mem_candidates (nfFns p s) T (B := B) Pr hP2 rfl
      (fun x _ ↦ ⟨x.val, by have := ZMod.val_lt x; omega, ZMod.natCast_zmod_val x⟩)
      (by show irrP < B; omega)
    unfold sideAt
    rw [List.findSome?_isSome_iff]
    refine ⟨s, mem_simpleRootsMod_iff.2 ⟨hf0, hf'⟩, ?_⟩
    rw [List.findSome?_isSome_iff]
    refine ⟨Cd, hCmem, ?_⟩
    rw [if_pos hCok, hQ, Option.bind_some, if_pos (by rw [hCxs, hPrx]; exact hQc)]
    rfl
  -- two good primes
  have hdeg : 0 < nZ.natDegree := by
    have := hNi.natDegree_pos
    rwa [hnZ, natDegree_map_eq_of_injective (RingHom.injective_int _)] at this
  obtain ⟨p, hpN, hp, sp, hsp, hsp'⟩ :=
    exists_simple_root_prime (M := N) nZ hnZ hdeg (max N0 (CPoly.denProd f))
  obtain ⟨q, hqN, hq, sq, hsq, hsq'⟩ := exists_simple_root_prime (M := N) nZ hnZ hdeg p
  obtain ⟨mmp, hmp⟩ := hside p hp (by omega) (by omega) sp hsp hsp'
  obtain ⟨mmq, hmq⟩ := hside q hq (by omega) (by omega) sq hsq hsq'
  set B := max (max mmp mmq) (q + irrP + 1) with hB
  refine ⟨B, ?_⟩
  obtain ⟨ap, hap⟩ := Option.isSome_iff_exists.mp
    (hmp B (by omega) (by omega))
  obtain ⟨aq, haq⟩ := Option.isSome_iff_exists.mp
    (hmq B (by omega) (by omega))
  have hmemp : (p, ap) ∈ sidesAt (CPoly.intCoeffs f) T
      (PlCert.Ds P ζf j₀ (tOf T D0 P.pts.length B)) B :=
    List.mem_filterMap.mpr ⟨p, List.mem_range.mpr (by omega), by rw [dif_pos hp, hap]; rfl⟩
  have hmemq : (q, aq) ∈ sidesAt (CPoly.intCoeffs f) T
      (PlCert.Ds P ζf j₀ (tOf T D0 P.pts.length B)) B :=
    List.mem_filterMap.mpr ⟨q, List.mem_range.mpr (by omega), by rw [dif_pos hq, haq]; rfl⟩
  obtain ⟨x, y, rest, hl⟩ := two_le_of_mem hmemp hmemq (fun he ↦ by
    have := congrArg Prod.fst he; simp only at this; omega)
  unfold mmLift mmAt
  rw [← hD0, hl]
  rfl

/-- **The multiplier search halts** (positive genus, integral defining polynomial): for some size
`B`, `mmLift` finds two primes with prime data for the lifted place certificates. -/
theorem mmLift_halts {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [CharZero Kc]
    [IsAlgClosed Kc] [CharZero E]
    (fZ : ℤ[X]) (hfZ : toPoly f = fZ.map (Int.castRingHom ℚ)) {z : QB}
    (hz : aeval z (toPoly f) = 0) (S : CurveData Kc E) (P : CurveProb (NF f))
    (hSF : S.F = (toB P.Fc).map (mapRingHom ((liftK (Kc := Kc)).comp (rho f hz))))
    (hV : P.ValidFacts) (ζf : NF f × BranchCert (NF f) → NF f)
    (j₀ : Fin (EllQuad.QCoords.dim (NF f))) (h : PlCert.PtsOK P ζf) (hζf : PlCert.ZetaOK ζf)
    (T : GlobalCert (NF f)) (hT : T.globalCheck = true) (hαL : T.αL = []) (hyL : T.yL = [])
    (hTF : T.Fc = P.Fc) (hTn : T.n = P.n) (hg0 : 0 < baseGenus T) :
    ∃ B, (mmLift T P ζf j₀ B).isSome :=
  mmLift_halts' hz S P hSF hV ζf j₀ h hζf T hT hαL hyL hTF hTn hg0

end CurveNF
