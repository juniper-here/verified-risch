import VerifiedRisch.T3PrimeMap
import VerifiedRisch.CurveEmb
import RischTragerBronstein.Jacobian.CertCheckK

/-!
# T3c (10): reductions agree along an embedding of number fields

Let `θ ↦ r` embed `K = ℚ[θ]/(f)` into `ℚ[γ]/(M)` (`embC`), and reduce `ℚ[γ]/(M)` modulo `p` at a
simple root `s'` of `M`. Then `s = r mod p` is a root of `f` modulo `p`; when it is simple, reducing
`K` at `s` is the pull-back of the reduction at `s'` on every element where both are defined
(`redL_embC`). The reason: both reductions come from embeddings into `ℚ_p`, and those agree on `θ`
because a simple root modulo `p` has only one `p`-adic lift (`hensel_root_unique`).
-/

open Polynomial

namespace CurveNF

open CPoly NFC Jac

variable {p : ℕ} [Fact p.Prime]

/-- **A simple root modulo `p` lifts to at most one `p`-adic root.** -/
lemma hensel_root_unique (F : ℤ[X]) {z1 z2 : ℤ_[p]} (h1 : F.aeval z1 = 0) (h2 : F.aeval z2 = 0)
    (h12 : PadicInt.toZMod z1 = PadicInt.toZMod z2)
    (hs' : ((derivative F).map (Int.castRingHom (ZMod p))).eval (PadicInt.toZMod z1) ≠ 0) :
    z1 = z2 := by
  set s := PadicInt.toZMod z1
  set a : ℤ_[p] := (s.val : ℤ_[p])
  have ha : PadicInt.toZMod a = s := by simp only [a, map_natCast, ZMod.natCast_zmod_val]
  have hev : ∀ (G : ℤ[X]) (b : ℤ_[p]), PadicInt.toZMod b = s →
      PadicInt.toZMod (G.aeval b) = (G.map (Int.castRingHom (ZMod p))).eval s := by
    intro G b hb
    rw [aeval_def, eval_map, ← hb, hom_eval₂]
    congr 1
    ext n
    simp
  have hfa : PadicInt.toZMod (F.aeval a) = 0 := by
    rw [hev F a ha, ← hev F z1 rfl, h1, map_zero]
  have hn1 : ‖(F.aeval a : ℚ_[p])‖ < 1 := by rw [EllDV.norm_lt_one_iff_toZMod]; exact hfa
  have hn2 : ‖((derivative F).aeval a : ℚ_[p])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [EllDV.norm_lt_one_iff_toZMod, hev _ a ha]; exact hs'
  obtain ⟨z, -, -, -, huniq⟩ := hensels_lemma (F := F) (a := a) (by
    change ‖(F.aeval a : ℚ_[p])‖ < ‖((derivative F).aeval a : ℚ_[p])‖ ^ 2
    rw [hn2, one_pow]; exact hn1)
  have hclose : ∀ b : ℤ_[p], PadicInt.toZMod b = s → ‖b - a‖ < ‖(derivative F).aeval a‖ := by
    intro b hb
    have h : ‖((b - a : ℤ_[p]) : ℚ_[p])‖ < 1 := by
      rw [EllDV.norm_lt_one_iff_toZMod, map_sub, hb, ha, sub_self]
    calc ‖b - a‖ < 1 := h
      _ = ‖(derivative F).aeval a‖ := hn2.symm
  rw [huniq z1 h1 (hclose z1 rfl), huniq z2 h2 (hclose z2 h12.symm)]

variable {f M : CPoly ℚ} [Fact (Irreducible (toPoly f))] [Fact (Irreducible (toPoly M))]

lemma toZMod_aeval (G : ℤ[X]) (b : ℤ_[p]) :
    PadicInt.toZMod (G.aeval b) = (G.map (Int.castRingHom (ZMod p))).eval (PadicInt.toZMod b) := by
  rw [aeval_def, eval_map, hom_eval₂]
  congr 1
  ext n
  simp

lemma coe_aeval_int (G : ℤ[X]) (w : ℤ_[p]) :
    ((aeval w G : ℤ_[p]) : ℚ_[p]) = aeval (w : ℚ_[p]) (G.map (Int.castRingHom ℚ)) := by
  rw [show G.map (Int.castRingHom ℚ) = G.map (algebraMap ℤ ℚ) from rfl, aeval_map_algebraMap]
  rw [show (w : ℚ_[p]) = PadicInt.Coe.ringHom w from rfl,
    show ((aeval w G : ℤ_[p]) : ℚ_[p]) = PadicInt.Coe.ringHom (aeval w G) from rfl,
    aeval_def, aeval_def, hom_eval₂]
  congr 1

/-! ### Integer multiples

`fZ` need not be `f` itself: an integer multiple `fZ = d · f` (`d ≠ 0`) has the same roots, so the
embeddings into `ℚ_p` and the reductions work the same way. This covers a field polynomial with
non-integral coefficients, through `CPoly.intCoeffs`. -/

omit [Fact (Irreducible (toPoly f))] in
lemma intMul_of_eq (fZ : ℤ[X]) (hfZ : toPoly f = fZ.map (Int.castRingHom ℚ)) :
    fZ.map (Int.castRingHom ℚ) = Polynomial.C 1 * toPoly f := by
  rw [hfZ, map_one, one_mul]

omit [Fact (Irreducible (toPoly f))] in
lemma root_q' (fZ : ℤ[X]) {d : ℚ} (hd : d ≠ 0)
    (hfZ : fZ.map (Int.castRingHom ℚ) = Polynomial.C d * toPoly f) (z : ℤ_[p])
    (hz : aeval z fZ = 0) : (toPoly f).eval₂ (algebraMap ℚ ℚ_[p]) (z : ℚ_[p]) = 0 := by
  have h0 : aeval (z : ℚ_[p]) (fZ.map (Int.castRingHom ℚ)) = 0 := by
    rw [← coe_aeval_int, hz]; rfl
  rw [hfZ, aeval_def, eval₂_mul, eval₂_C] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd ((algebraMap ℚ ℚ_[p]).injective (h.trans (map_zero _).symm)) hd
  · exact h

/-- The embedding `θ ↦ z` of `ℚ[θ]/(f)` into `ℚ_p`, for a root `z` of an integer multiple of
`f`. -/
noncomputable def embedZ' (fZ : ℤ[X]) {d : ℚ} (hd : d ≠ 0)
    (hfZ : fZ.map (Int.castRingHom ℚ) = Polynomial.C d * toPoly f) (z : ℤ_[p])
    (hz : aeval z fZ = 0) : NF f →+* ℚ_[p] :=
  (AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) (z : ℚ_[p]) (root_q' fZ hd hfZ z hz)).comp (toARHom f)

lemma embedZ'_apply (fZ : ℤ[X]) {d : ℚ} (hd : d ≠ 0)
    (hfZ : fZ.map (Int.castRingHom ℚ) = Polynomial.C d * toPoly f) (z : ℤ_[p])
    (hz : aeval z fZ = 0) (x : NF f) :
    embedZ' fZ hd hfZ z hz x = (toPoly x.1).eval₂ (algebraMap ℚ ℚ_[p]) (z : ℚ_[p]) := by
  simp only [embedZ', RingHom.comp_apply]
  exact AdjoinRoot.lift_mk _ _

lemma exists_lift_NF' (fZ : ℤ[X]) {d : ℚ} (hd : d ≠ 0)
    (hfZ : fZ.map (Int.castRingHom ℚ) = Polynomial.C d * toPoly f) (z : ℤ_[p])
    (hz : aeval z fZ = 0) (x : NF f) (hx : pIntL p x.1 = true) :
    ∃ w : ℤ_[p], (w : ℚ_[p]) = embedZ' fZ hd hfZ z hz x ∧
      PadicInt.toZMod w = redL p (PadicInt.toZMod z) x.1 := by
  rw [embedZ'_apply]
  exact exists_lift_list z x.1 hx

omit [Fact (Irreducible (toPoly f))] in
lemma intRoot_of_ratRoot' (fZ : ℤ[X]) {d : ℚ}
    (hfZ : fZ.map (Int.castRingHom ℚ) = Polynomial.C d * toPoly f) (w : ℤ_[p])
    (h : aeval (w : ℚ_[p]) (toPoly f) = 0) : aeval w fZ = 0 := by
  have hcoe : ((aeval w fZ : ℤ_[p]) : ℚ_[p]) = 0 := by
    rw [coe_aeval_int, hfZ, aeval_mul, h, mul_zero]
  exact PadicInt.coe_eq_zero.mp hcoe

omit [Fact (Irreducible (toPoly f))] in
lemma intRoot_of_ratRoot (fZ : ℤ[X]) (hfZ : toPoly f = fZ.map (Int.castRingHom ℚ)) (w : ℤ_[p])
    (h : aeval (w : ℚ_[p]) (toPoly f) = 0) : aeval w fZ = 0 :=
  intRoot_of_ratRoot' fZ (intMul_of_eq fZ hfZ) w h

/-- **Reductions agree along `θ ↦ r`** (`fZ` an integer multiple of `f`). -/
theorem redL_embC' (fZ mZ : ℤ[X]) {d : ℚ} (hd : d ≠ 0)
    (hfZ : fZ.map (Int.castRingHom ℚ) = Polynomial.C d * toPoly f)
    (hmZ : toPoly M = mZ.map (Int.castRingHom ℚ)) {r : NF M} (hr : aeval r (toPoly f) = 0)
    (s' : ZMod p) (hs : (mZ.map (Int.castRingHom (ZMod p))).eval s' = 0)
    (hs' : ((derivative mZ).map (Int.castRingHom (ZMod p))).eval s' ≠ 0)
    (hrok : pIntL p r.1 = true)
    (hfs' : ((derivative fZ).map (Int.castRingHom (ZMod p))).eval (redL p s' r.1) ≠ 0)
    (x : NF f) (hx : pIntL p x.1 = true) (hx' : pIntL p (embC f M hr x).1 = true) :
    redL p (redL p s' r.1) x.1 = redL p s' (embC f M hr x).1 := by
  obtain ⟨z', hz', hzs'⟩ := hensel_root_red mZ s' hs hs'
  set φ' := embedZ mZ hmZ z' hz' with hφ'
  obtain ⟨wr, hwr, hwrs⟩ := exists_lift_NF mZ hmZ z' hz' r hrok
  rw [hzs'] at hwrs
  -- `r` lifts to a root of `f`
  have hwr0 : aeval wr fZ = 0 := by
    refine intRoot_of_ratRoot' fZ hfZ wr ?_
    rw [hwr]
    have := Polynomial.aeval_algHom_apply φ'.toRatAlgHom r (toPoly f)
    rw [hr, map_zero] at this
    exact this
  -- the embedding of `K` through `ℚ[γ]/(M)` is the one at `wr`
  set φ := embedZ' fZ hd hfZ wr hwr0 with hφ
  have hgen : (φ'.comp (embC f M hr)) (gen f) = φ (gen f) := by
    rw [RingHom.comp_apply, embC_gen, ← hwr]
    have h2 : toARHom f (gen f) = AdjoinRoot.root (toPoly f) := by
      show toAR f (mk f [0, 1]) = _
      rw [toAR_mk]; simp [CPoly.toPoly]
    simp only [hφ, embedZ', RingHom.comp_apply, h2, AdjoinRoot.lift_root]
  have hφφ := ringHom_ext_gen f _ _ hgen
  obtain ⟨w1, hw1, hw1s⟩ := exists_lift_NF' fZ hd hfZ wr hwr0 x hx
  obtain ⟨w2, hw2, hw2s⟩ := exists_lift_NF mZ hmZ z' hz' (embC f M hr x) hx'
  rw [hwrs] at hw1s
  rw [hzs'] at hw2s
  have hw : w1 = w2 := by
    refine Subtype.ext ?_
    show (w1 : ℚ_[p]) = w2
    rw [hw1, hw2, ← RingHom.comp_apply φ' (embC f M hr), hφφ]
  rw [← hw1s, ← hw2s, hw]

/-- **Reductions agree along `θ ↦ r`.** -/
theorem redL_embC (fZ mZ : ℤ[X]) (hfZ : toPoly f = fZ.map (Int.castRingHom ℚ))
    (hmZ : toPoly M = mZ.map (Int.castRingHom ℚ)) {r : NF M} (hr : aeval r (toPoly f) = 0)
    (s' : ZMod p) (hs : (mZ.map (Int.castRingHom (ZMod p))).eval s' = 0)
    (hs' : ((derivative mZ).map (Int.castRingHom (ZMod p))).eval s' ≠ 0)
    (hrok : pIntL p r.1 = true)
    (hfs' : ((derivative fZ).map (Int.castRingHom (ZMod p))).eval (redL p s' r.1) ≠ 0)
    (x : NF f) (hx : pIntL p x.1 = true) (hx' : pIntL p (embC f M hr x).1 = true) :
    redL p (redL p s' r.1) x.1 = redL p s' (embC f M hr x).1 :=
  redL_embC' fZ mZ one_ne_zero (intMul_of_eq fZ hfZ) hmZ hr s' hs hs' hrok hfs' x hx hx'

end CurveNF
