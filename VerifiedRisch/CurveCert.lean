import RischTragerBronstein.Torsion.DecideEnum
import VerifiedRisch.CurveShape

/-!
# Certificates for curves over a number field, and the exhaustive search

A curve problem `P0` over `K = ℚ[θ]/(f)` is checked by RTB's `decideLogTP` over a number field
`ℚ[γ]/(M)` after the base change `θ ↦ r`. A certificate (`CertK`) is RTB's `CertData` for `M`
together with the root `r`; `CertK.run` checks that `r` is a root of `f` and runs RTB's checker.

* `CertK.run_spec`: every answer is correct, for every embedding `K → Kc` into algebraically
  closed constants (`exists_lift_comp` extends it along `θ ↦ r`);
* `decideEnumK`: the search over the first `N` certificates; `decideEnumK_spec` (sound) and
  `decideEnumK_complete` (answers for all large `N` once a certificate exists).
-/

open Polynomial IntermediateField Differential

namespace CurveNF

open CPoly Sup NFC Curves

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- **A certificate over `K`**: a number field, a root of `f` in it, and RTB's data. -/
abbrev CertK : Type := Σ M : IrrQ, NFC.NF M.1 × CertData M

/-- The answer certified by a certificate (`none` if it does not pass). -/
def CertK.run (P0 : CurveProb (NF f)) (c : CertK) : Option Bool :=
  haveI : Fact (Irreducible (toPoly c.1.1)) := ⟨Kron.irredQ_sound _ c.1.2⟩
  if h : EllQuad.evalQK f c.2.1 = 0 then
    let φ := embC f c.1.1 (r := c.2.1) (by rwa [EllQuad.evalQK_eq] at h)
    let d : List (NFC.NF c.1.1 × BranchCert (NFC.NF c.1.1)) × BranchCert (NFC.NF c.1.1) ×
        List (LogWit (NFC.NF c.1.1)) × List (TorsWitP (NFC.NF c.1.1)) ×
        Option (NFC.NF c.1.1 × ℕ × ℕ × ℕ) := c.2.2
    match d.2.2.2.2 with
    | none => decideLogTP (redAtM c.1.1) (P0.baseChange φ P0.k d.1 d.2.1) d.2.2.1 [] d.2.2.2.1
    | some (e, k₀, DA, k') =>
        let P := P0.baseChange φ P0.k [] ⟨1, [], 0⟩
        if mobCheck P (P.mobT e k₀ DA k' d.1 d.2.1) e k₀ DA then
          decideLogTP (redAtM c.1.1) (P.mobT e k₀ DA k' d.1 d.2.1) d.2.2.1 [] d.2.2.2.1
        else none
  else none

/-- **The exhaustive search** over the first `N` certificates. -/
def decideEnumK (P0 : CurveProb (NF f)) (N : ℕ) : Option Bool :=
  (List.range N).findSome? fun k ↦ (Encodable.decode (α := CertK) k).bind (CertK.run f P0)

/-- Valid certificates exist. -/
def CertExistsK (P0 : CurveProb (NF f)) : Prop := ∃ c : CertK, (c.run f P0).isSome

/-- **The search is complete**: once a certificate exists, it answers for every large bound. -/
theorem decideEnumK_complete (P0 : CurveProb (NF f)) (h : CertExistsK f P0) :
    ∃ N₀, ∀ N, N₀ ≤ N → (decideEnumK f P0 N).isSome := by
  obtain ⟨c, hc⟩ := h
  refine ⟨Encodable.encode c + 1, fun N hN ↦ ?_⟩
  unfold decideEnumK
  rw [List.findSome?_isSome_iff]
  refine ⟨Encodable.encode c, List.mem_range.mpr (by omega), ?_⟩
  rw [Encodable.encodek]
  simpa using hc

section Lift

variable (M : CPoly ℚ) [Fact (Irreducible (toPoly M))]

omit [Fact (Irreducible (toPoly f))] in
/-- Every element of a number field is algebraic over `ℚ`. -/
lemma nf_isAlgebraic (x : NF M) : IsAlgebraic ℚ x := by
  have hM0 : toPoly M ≠ 0 := (Fact.out : Irreducible (toPoly M)).ne_zero
  have : Module.Finite ℚ (AdjoinRoot (toPoly M)) := (AdjoinRoot.powerBasis hM0).finite
  have h : IsAlgebraic ℚ ((toARHom M).toRatAlgHom x) := Algebra.IsAlgebraic.isAlgebraic _
  exact (isAlgebraic_algHom_iff _ (toAR_injective M)).mp h

/-- **An embedding of `K` extends along `θ ↦ r`** into any algebraically closed field. -/
theorem exists_lift_comp {Kc : Type*} [Field Kc] [CharZero Kc] [IsAlgClosed Kc]
    (ιc : NF f →+* Kc) {r : NF M} (hr : aeval r (toPoly f) = 0) :
    ∃ ι : NF M →+* Kc, ι.comp (embC f M hr) = ιc := by
  let : Algebra (NF f) (NF M) := (embC f M hr).toAlgebra
  let : Algebra (NF f) Kc := ιc.toAlgebra
  have hq : (embC f M hr).comp (algebraMap ℚ (NF f)) = algebraMap ℚ (NF M) := RingHom.ext_rat _ _
  have : Algebra.IsAlgebraic (NF f) (NF M) := ⟨fun x ↦ by
    obtain ⟨p, hp0, hp⟩ := nf_isAlgebraic M x
    refine ⟨p.map (algebraMap ℚ (NF f)), (Polynomial.map_ne_zero_iff
      (algebraMap ℚ (NF f)).injective).mpr hp0, ?_⟩
    rw [aeval_def, eval₂_map]
    change eval₂ ((embC f M hr).comp (algebraMap ℚ (NF f))) x p = 0
    rw [hq, ← aeval_def]
    exact hp⟩
  exact ⟨(IsAlgClosed.lift (R := NF f) (S := NF M) (M := Kc)).toRingHom,
    RingHom.ext fun c ↦ (IsAlgClosed.lift (R := NF f) (S := NF M) (M := Kc)).commutes c⟩

end Lift

section Sound

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] [IsAlgClosed Kc]

/-- **Every certificate is sound**, for every embedding `ιc : K → Kc`. -/
theorem CertK.run_spec (hC : ∀ c : Kc, c′ = 0) (S : CurveData Kc E) (hx : S.x′ = 1)
    (hgen : ∀ z : E, z ∈ Kc⟮S.x⟯⟮S.y⟯) (P0 : CurveProb (NF f)) (ιc : NF f →+* Kc)
    (hSF : S.F = (toB P0.Fc).map (mapRingHom ιc)) (c : CertK) (b : Bool)
    (h : c.run f P0 = some b) :
    HasElementaryIntegral ((S.fE P0 ιc : Kc⟮S.x⟯⟮S.y⟯) : E) ↔ b = true := by
  obtain ⟨⟨M, hM⟩, r, d⟩ := c
  have : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound _ hM⟩
  unfold CertK.run at h
  split_ifs at h with hr0
  have hr : aeval r (toPoly f) = 0 := by rwa [EllQuad.evalQK_eq] at hr0
  obtain ⟨ι, hι⟩ := exists_lift_comp f M ιc hr
  have hSF' : ∀ pts inf, S.F = (toB (P0.baseChange (embC f M hr) P0.k pts inf).Fc).map
      (mapRingHom ι) := fun pts inf ↦ by
    rw [hSF, CurveProb.baseChange, toB_mapL, Polynomial.map_map, mapRingHom_comp, hι]
  obtain ⟨pts, inf, ws, twps, mob⟩ := d
  cases mob with
  | none =>
    have key := decideLogTP_spec hC S hx hgen (redAtM M) (redAtM_valid M) _ ι (hSF' pts inf) ws []
      twps b h
    rwa [S.fE_baseChange, hι] at key
  | some q =>
    obtain ⟨e, k₀, DA, k'⟩ := q
    simp only at h
    split_ifs at h with hmob
    have key := decideLogTP_mob_spec hC S hx hgen (redAtM M) (redAtM_valid M) _ _ ι
      (hSF' [] ⟨1, [], 0⟩) e k₀ DA hmob ws [] twps b h
    rwa [S.fE_baseChange, hι] at key

/-- **The search is sound.** -/
theorem decideEnumK_spec (hC : ∀ c : Kc, c′ = 0) (S : CurveData Kc E) (hx : S.x′ = 1)
    (hgen : ∀ z : E, z ∈ Kc⟮S.x⟯⟮S.y⟯) (P0 : CurveProb (NF f)) (ιc : NF f →+* Kc)
    (hSF : S.F = (toB P0.Fc).map (mapRingHom ιc)) (N : ℕ) (b : Bool)
    (h : decideEnumK f P0 N = some b) :
    HasElementaryIntegral ((S.fE P0 ιc : Kc⟮S.x⟯⟮S.y⟯) : E) ↔ b = true := by
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp hk
  exact CertK.run_spec f hC S hx hgen P0 ιc hSF c b hc

end Sound

end CurveNF
