import VerifiedRisch.T3RedAgree

/-!
# T3c (11): a prime certificate over a larger number field passes over the smaller one

`ev_transport`: let `θ ↦ r` embed `K = ℚ[θ]/(f)` into `ℚ[γ]/(M)`. At all large primes `p` and
every simple root `s'` of `M` modulo `p`, the point `s = r mod p` is a simple root of `f` modulo
`p`, and a prime certificate that passes for the global certificate carried to `ℚ[γ]/(M)`
(`T.mapR`) at `s'` passes for `T` itself at `s`. This is what lets the base-point search run over
`K` while its halting proof uses base fibres that only exist over `ℚ[γ]/(M)`.
-/

open Polynomial Filter

namespace CurveNF

open CPoly NFC Jac Curves Sup

variable {p : ℕ} [Fact p.Prime] {M : CPoly ℚ} [Fact (Irreducible (toPoly M))]

/-- A `p`-unit has a unit lift. -/
lemma toZMod_ne_zero_of_inv (mZ : ℤ[X]) (hmZ : toPoly M = mZ.map (Int.castRingHom ℚ))
    (z' : ℤ_[p]) (hz' : aeval z' mZ = 0) {x : NF M} (hx0 : x ≠ 0) (hxi : pIntL p x⁻¹.1 = true)
    {w : ℤ_[p]} (hw : (w : ℚ_[p]) = embedZ mZ hmZ z' hz' x) : PadicInt.toZMod w ≠ 0 := by
  obtain ⟨wi, hwi, -⟩ := exists_lift_NF mZ hmZ z' hz' x⁻¹ hxi
  have h1 : w * wi = 1 := by
    refine Subtype.ext ?_
    show (w : ℚ_[p]) * wi = 1
    rw [hw, hwi, ← map_mul, mul_inv_cancel₀ hx0, map_one]
  intro h0
  have := congrArg PadicInt.toZMod h1
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

lemma redL_zero (mZ : ℤ[X]) (hmZ : toPoly M = mZ.map (Int.castRingHom ℚ)) (z' : ℤ_[p])
    (hz' : aeval z' mZ = 0) (h0 : pIntL p (0 : NF M).1 = true) :
    redL p (PadicInt.toZMod z') (0 : NF M).1 = 0 := by
  obtain ⟨w, hw, hws⟩ := exists_lift_NF mZ hmZ z' hz' 0 h0
  rw [map_zero] at hw
  have : w = 0 := Subtype.ext hw
  rw [← hws, this, map_zero]

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))]

/-- The root `r` modulo `p` is a simple root of `fZ` modulo `p`, at a good prime (`fZ` an
integer multiple `d · f`). -/
lemma simple_root_red' (fZ mZ : ℤ[X]) {d : ℚ} (hd : d ≠ 0)
    (hfZ : fZ.map (Int.castRingHom ℚ) = Polynomial.C d * toPoly f)
    (hmZ : toPoly M = mZ.map (Int.castRingHom ℚ)) {r : NF M} (hr : aeval r (toPoly f) = 0)
    (s' : ZMod p) (hs : (mZ.map (Int.castRingHom (ZMod p))).eval s' = 0)
    (hs' : ((derivative mZ).map (Int.castRingHom (ZMod p))).eval s' ≠ 0)
    (hrok : pIntL p r.1 = true)
    (hdi : pIntL p (aeval r (Polynomial.C d * derivative (toPoly f)))⁻¹.1 = true) :
    (fZ.map (Int.castRingHom (ZMod p))).eval (redL p s' r.1) = 0 ∧
      ((derivative fZ).map (Int.castRingHom (ZMod p))).eval (redL p s' r.1) ≠ 0 := by
  obtain ⟨z', hz', hzs'⟩ := hensel_root_red mZ s' hs hs'
  set φ' := embedZ mZ hmZ z' hz' with hφ'
  obtain ⟨wr, hwr, hwrs⟩ := exists_lift_NF mZ hmZ z' hz' r hrok
  rw [hzs'] at hwrs
  have hmap : ∀ G : ℚ[X], φ' (aeval r G) = aeval (φ' r) G := fun G ↦
    (Polynomial.aeval_algHom_apply φ'.toRatAlgHom r G).symm
  have hwr0 : aeval wr fZ = 0 := by
    refine intRoot_of_ratRoot' fZ hfZ wr ?_
    rw [hwr, ← hmap, hr, map_zero]
  refine ⟨by rw [← hwrs, ← toZMod_aeval, hwr0, map_zero], ?_⟩
  have hsep : (toPoly f).Separable := (Fact.out : Irreducible (toPoly f)).separable
  have hd0' : aeval r (derivative (toPoly f)) ≠ 0 := hsep.aeval_derivative_ne_zero hr
  have hd0 : aeval r (Polynomial.C d * derivative (toPoly f)) ≠ 0 := by
    rw [aeval_mul, aeval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℚ (NF M)).injective).2 hd) hd0'
  have hd' : ((aeval wr (derivative fZ) : ℤ_[p]) : ℚ_[p]) =
      φ' (aeval r (Polynomial.C d * derivative (toPoly f))) := by
    rw [coe_aeval_int, hmap, ← hwr, ← derivative_map, hfZ, derivative_C_mul]
  have := toZMod_ne_zero_of_inv mZ hmZ z' hz' hd0 hdi hd'
  rwa [toZMod_aeval, hwrs] at this

/-- **Transport of prime certificates at all large primes** (`fZ` an integer multiple of `f`). -/
theorem ev_transport' (fZ mZ : ℤ[X]) {d : ℚ} (hd : d ≠ 0)
    (hfZ : fZ.map (Int.castRingHom ℚ) = Polynomial.C d * toPoly f)
    (hmZ : toPoly M = mZ.map (Int.castRingHom ℚ)) {r : NF M} (hr : aeval r (toPoly f) = 0)
    (T : GlobalCert (NF f)) (hT : GlobalFacts T) (hαL : T.αL = []) (hyL : T.yL = []) :
    ∀ᶠ p in atTop, ∀ (_ : Fact p.Prime) (s' : ZMod p),
      (mZ.map (Int.castRingHom (ZMod p))).eval s' = 0 →
      ((derivative mZ).map (Int.castRingHom (ZMod p))).eval s' ≠ 0 →
      (fZ.map (Int.castRingHom (ZMod p))).eval (redL p s' r.1) = 0 ∧
      ((derivative fZ).map (Int.castRingHom (ZMod p))).eval (redL p s' r.1) ≠ 0 ∧
      ∀ P : PrimeCert p, primeCheck (nfFns (M := M) p s') (T.mapR (embC f M hr)) P = true →
        primeCheck (nfFns (M := f) p (redL p s' r.1)) T P = true := by
  set dd := aeval r (Polynomial.C d * derivative (toPoly f)) with hdd
  have hd0 : dd ≠ 0 := by
    rw [hdd, aeval_mul, aeval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℚ (NF M)).injective).2 hd)
      ((Fact.out : Irreducible (toPoly f)).separable.aeval_derivative_ne_zero hr)
  filter_upwards [ev_good (M := f) T.ents,
    ev_good (M := M) (0 :: r :: dd :: T.ents.map (embC f M hr))] with p hp1 hp2
  intro _ s' hs hs'
  have g2 := hp2 (nfFns p s') (nfRed_nfFns p s')
  have ok0 : pIntL p (0 : NF M).1 = true := (g2 0 List.mem_cons_self).1
  have okr : pIntL p r.1 = true := (g2 r (by simp)).1
  have okdi : pIntL p dd⁻¹.1 = true := (g2 dd (by simp)).2 hd0
  set s := redL p s' r.1 with hsdef
  obtain ⟨hf0, hf'⟩ := simple_root_red' fZ mZ hd hfZ hmZ hr s' hs hs' okr okdi
  refine ⟨hf0, hf', fun P hP ↦ ?_⟩
  obtain ⟨z', hz', hzs'⟩ := hensel_root_red mZ s' hs hs'
  have red0 : redL p s' (0 : NF M).1 = 0 := by
    rw [← hzs']; exact redL_zero mZ hmZ z' hz' ok0
  have hP' := primeCheck_mapR (embC f M hr) T hT hαL (nfFns p s') ok0 red0 P hP
  rw [primeCheck_congr T hαL hyL _ (nfFns p s) (fun a ha ↦ ?_)] at hP'
  · exact hP'
  have oka : pIntL p a.1 = true := (hp1 (nfFns p s) (nfRed_nfFns p s) a ha).1
  have oka' : pIntL p (embC f M hr a).1 = true :=
    (g2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem ha))))).1
  refine ⟨?_, ?_⟩
  · show pIntL p (embC f M hr a).1 = pIntL p a.1
    rw [oka, oka']
  · show redL p s' (embC f M hr a).1 = redL p s a.1
    exact (redL_embC' fZ mZ hd hfZ hmZ hr s' hs hs' okr hf' a oka oka').symm

/-- **Transport of prime certificates at all large primes.** -/
theorem ev_transport (fZ mZ : ℤ[X]) (hfZ : toPoly f = fZ.map (Int.castRingHom ℚ))
    (hmZ : toPoly M = mZ.map (Int.castRingHom ℚ)) {r : NF M} (hr : aeval r (toPoly f) = 0)
    (T : GlobalCert (NF f)) (hT : GlobalFacts T) (hαL : T.αL = []) (hyL : T.yL = []) :
    ∀ᶠ p in atTop, ∀ (_ : Fact p.Prime) (s' : ZMod p),
      (mZ.map (Int.castRingHom (ZMod p))).eval s' = 0 →
      ((derivative mZ).map (Int.castRingHom (ZMod p))).eval s' ≠ 0 →
      (fZ.map (Int.castRingHom (ZMod p))).eval (redL p s' r.1) = 0 ∧
      ((derivative fZ).map (Int.castRingHom (ZMod p))).eval (redL p s' r.1) ≠ 0 ∧
      ∀ P : PrimeCert p, primeCheck (nfFns (M := M) p s') (T.mapR (embC f M hr)) P = true →
        primeCheck (nfFns (M := f) p (redL p s' r.1)) T P = true :=
  ev_transport' fZ mZ one_ne_zero (intMul_of_eq fZ hfZ) hmZ hr T hT hαL hyL

/-- The root `r` modulo `p` is a simple root of `f` modulo `p`, at a good prime. -/
lemma simple_root_red (fZ mZ : ℤ[X]) (hfZ : toPoly f = fZ.map (Int.castRingHom ℚ))
    (hmZ : toPoly M = mZ.map (Int.castRingHom ℚ)) {r : NF M} (hr : aeval r (toPoly f) = 0)
    (s' : ZMod p) (hs : (mZ.map (Int.castRingHom (ZMod p))).eval s' = 0)
    (hs' : ((derivative mZ).map (Int.castRingHom (ZMod p))).eval s' ≠ 0)
    (hrok : pIntL p r.1 = true)
    (hdi : pIntL p (aeval r (derivative (toPoly f)))⁻¹.1 = true) :
    (fZ.map (Int.castRingHom (ZMod p))).eval (redL p s' r.1) = 0 ∧
      ((derivative fZ).map (Int.castRingHom (ZMod p))).eval (redL p s' r.1) ≠ 0 :=
  simple_root_red' fZ mZ one_ne_zero (intMul_of_eq fZ hfZ) hmZ hr s' hs hs' hrok
    (by rwa [map_one, one_mul])

end CurveNF
