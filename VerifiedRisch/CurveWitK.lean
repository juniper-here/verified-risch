import VerifiedRisch.CurveMobWit

/-!
# The curve antiderivative over a number field, from the search

`CertK.runW` and `decideEnumKW` are `CertK.run` and `decideEnumK` returning, with a `true`
answer, RTB's witness (`CurveWQ`: the number field `ℚ[γ]/(M)`, the problem over it, the witness,
and the Möbius data if any) and the root `r` of `f` in `ℚ[γ]/(M)` (`CurveWK`). They answer exactly
as the deciders (`…_isSome`), and every witness comes from RTB's `decideLogW` on the base change
`θ ↦ r` of the problem, or on its Möbius transform (`CurveWK.Src`).

`CurveWK.valid`: for every embedding `ιc : K → Kc`, the witness gives `f = v′ + ∑ⱼ cⱼ uⱼ′/uⱼ`
explicitly, through an embedding `ι` of `ℚ[γ]/(M)` with `ι r = ιc θ`.
`decideEnumKW_decides` puts the decision and the antiderivative together.
-/

open Polynomial IntermediateField EllQuad.QCoords

namespace CurveNF

open CPoly Sup NFC Curves Differential

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- **A curve antiderivative over `K`**: RTB's witness over `ℚ[γ]/(M)` and the root `r` of `f`
there. -/
structure CurveWK where
  W : CurveWQ
  r : NFC.NF W.M.1

/-- `CertK.run` with the witness. -/
def CertK.runW (P0 : CurveProb (NF f)) (c : CertK) : Option (Option CurveWK) :=
  haveI : Fact (Irreducible (toPoly c.1.1)) := ⟨Kron.irredQ_sound _ c.1.2⟩
  if h : EllQuad.evalQK f c.2.1 = 0 then
    let φ := embC f c.1.1 (r := c.2.1) (by rwa [EllQuad.evalQK_eq] at h)
    let d : List (NFC.NF c.1.1 × BranchCert (NFC.NF c.1.1)) × BranchCert (NFC.NF c.1.1) ×
        List (LogWit (NFC.NF c.1.1)) × List (TorsWitP (NFC.NF c.1.1)) ×
        Option (NFC.NF c.1.1 × ℕ × ℕ × ℕ) := c.2.2
    match d.2.2.2.2 with
    | none =>
      (decideLogTPW (redAtM c.1.1) (P0.baseChange φ P0.k d.1 d.2.1) d.2.2.1 [] d.2.2.2.1).map
        (Option.map fun w ↦ ⟨⟨c.1, P0.baseChange φ P0.k d.1 d.2.1, w, none⟩, c.2.1⟩)
    | some (e, k₀, DA, k') =>
        let P := P0.baseChange φ P0.k [] ⟨1, [], 0⟩
        if mobCheck P (P.mobT e k₀ DA k' d.1 d.2.1) e k₀ DA then
          (decideLogTPW (redAtM c.1.1) (P.mobT e k₀ DA k' d.1 d.2.1) d.2.2.1 [] d.2.2.2.1).map
            (Option.map fun w ↦ ⟨⟨c.1, P.mobT e k₀ DA k' d.1 d.2.1, w, some (e, k₀, DA, k')⟩,
              c.2.1⟩)
        else none
  else none

lemma CertK.runW_isSome (P0 : CurveProb (NF f)) (c : CertK) :
    (c.runW f P0).map Option.isSome = c.run f P0 := by
  have : Fact (Irreducible (toPoly c.1.1)) := ⟨Kron.irredQ_sound _ c.1.2⟩
  unfold CertK.runW CertK.run
  split_ifs with h
  · dsimp only
    split
    · rename_i heq
      rw [heq]
      dsimp only
      rw [Option.map_map, ← decideLogTPW_isSome]
      congr 1
      funext o
      cases o <;> rfl
    · rename_i e k₀ DA k' heq
      rw [heq]
      dsimp only
      split_ifs
      · rw [Option.map_map, ← decideLogTPW_isSome]
        congr 1
        funext o
        cases o <;> rfl
      · rfl
  · rfl

/-- **The search with the antiderivative.** -/
def decideEnumKW (P0 : CurveProb (NF f)) (N : ℕ) : Option (Option CurveWK) :=
  (List.range N).findSome? fun k ↦ (Encodable.decode (α := CertK) k).bind (CertK.runW f P0)

lemma decideEnumKW_isSome (P0 : CurveProb (NF f)) (N : ℕ) :
    (decideEnumKW f P0 N).map Option.isSome = decideEnumK f P0 N := by
  unfold decideEnumKW decideEnumK
  rw [findSome?_map']
  congr 1
  funext k
  rw [Option.map_bind]
  congr 1
  funext c
  simp only [Function.comp_apply]
  exact CertK.runW_isSome f P0 c

/-- **Where a witness comes from**: `r` is a root of `f`; for a direct witness, the problem is the
base change of `P0` along `θ ↦ r`; for a Möbius witness, it is the transform (`mobCheck`) of
that base change; in both cases the witness is returned by `decideLogW`. -/
def CurveWK.Src (P0 : CurveProb (NF f)) (V : CurveWK) : Prop :=
  haveI : Fact (Irreducible (toPoly V.W.M.1)) := ⟨Kron.irredQ_sound _ V.W.M.2⟩
  ∃ hr : aeval V.r (toPoly f) = 0,
    (V.W.mob = none →
      ∃ pts inf, V.W.P = P0.baseChange (embC f V.W.M.1 hr) P0.k pts inf) ∧
    (∀ e k₀ DA k', V.W.mob = some (e, k₀, DA, k') →
      mobCheck (P0.baseChange (embC f V.W.M.1 hr) P0.k [] ⟨1, [], 0⟩) V.W.P e k₀ DA = true) ∧
    ∃ ws, V.W.P.decideLogW ws = some (some V.W.w)

lemma CertK.runW_src (P0 : CurveProb (NF f)) (c : CertK) (V : CurveWK)
    (h : c.runW f P0 = some (some V)) : V.Src f P0 := by
  have : Fact (Irreducible (toPoly c.1.1)) := ⟨Kron.irredQ_sound _ c.1.2⟩
  unfold CertK.runW at h
  split_ifs at h with hr0
  dsimp only at h
  have hr : aeval c.2.1 (toPoly f) = 0 := by rwa [EllQuad.evalQK_eq] at hr0
  split at h
  · obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨w, rfl, rfl⟩ := Option.map_eq_some_iff.mp hoe
    exact ⟨hr, fun _ ↦ ⟨_, _, rfl⟩, fun _ _ _ _ h ↦ absurd h (by simp), _, decideLogTPW_src ho⟩
  · rename_i e k₀ DA k' _
    split_ifs at h with hm
    obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨w, rfl, rfl⟩ := Option.map_eq_some_iff.mp hoe
    refine ⟨hr, fun h ↦ absurd h (by simp), fun e' k₀' DA' k'' he ↦ ?_, _, decideLogTPW_src ho⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact hm

lemma decideEnumKW_src (P0 : CurveProb (NF f)) (N : ℕ) (V : CurveWK)
    (h : decideEnumKW f P0 N = some (some V)) : V.Src f P0 := by
  unfold decideEnumKW at h
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp hk
  exact CertK.runW_src f P0 c V hc

section Valid

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] [IsAlgClosed Kc]

/-- **The curve antiderivative, explicitly**: a witness of the search gives, for every embedding
`ιc : K → Kc`, an embedding `ι` of `ℚ[γ]/(M)` with `ι r = ιc θ` such that
`f = v′ (+ ∑ⱼ cⱼ uⱼ′/uⱼ)` on the curve, with `v`, `uⱼ` the functions of the witness; for a Möbius
witness they are read on the transformed curve `S'` (`t = 1/(x − e)`, `y' = y tᵏ⁰`). -/
theorem CurveWK.valid (hC : ∀ c : Kc, c′ = 0) (S : CurveData Kc E) (hx : S.x′ = 1)
    (P0 : CurveProb (NF f)) (ιc : NF f →+* Kc) (hSF : S.F = (toB P0.Fc).map (mapRingHom ιc))
    (V : CurveWK) (hsrc : V.Src f P0) :
    haveI : Fact (Irreducible (toPoly V.W.M.1)) := ⟨Kron.irredQ_sound _ V.W.M.2⟩
    ∃ ι : NFC.NF V.W.M.1 →+* Kc, ι V.r = ιc (gen f) ∧
      (V.W.mob = none → S.fE P0 ιc = S.fE V.W.P ι ∧ V.W.w.Valid S V.W.P ι) ∧
      ∀ e k₀ DA k', V.W.mob = some (e, k₀, DA, k') →
        ∃ S' : CurveData Kc E, S'.x = 1 / (S.x - algebraMap Kc E (ι e)) ∧
          S'.y = S.y * S'.x ^ k₀ ∧
          (S.fE P0 ιc : E) = (S'.vvE V.W.P ι V.W.w.cs : E)′ +
            (if V.W.w.logs then ∑ j : Fin (dim (NFC.NF V.W.M.1)),
              algebraMap Kc E (CurveData.cj ι V.W.w.ws j) *
                ((S'.uE ι (CurveProb.witAt V.W.w.ws j) : E)′ /
                  (S'.uE ι (CurveProb.witAt V.W.w.ws j) : E))
              else 0) ∧
          (V.W.w.logs = true → ∀ j, (S'.uE ι (CurveProb.witAt V.W.w.ws j) : E) ≠ 0) := by
  have : Fact (Irreducible (toPoly V.W.M.1)) := ⟨Kron.irredQ_sound _ V.W.M.2⟩
  obtain ⟨hr, hdir, hmobC, ws, hw⟩ := hsrc
  obtain ⟨ι, hι⟩ := exists_lift_comp f V.W.M.1 ιc hr
  have hSF' : ∀ pts inf, S.F = (toB (P0.baseChange (embC f V.W.M.1 hr) P0.k pts inf).Fc).map
      (mapRingHom ι) := fun pts inf ↦ by
    rw [hSF, CurveProb.baseChange, toB_mapL, Polynomial.map_map, mapRingHom_comp, hι]
  refine ⟨ι, by rw [← hι, RingHom.comp_apply, embC_gen], fun hmob ↦ ?_, fun e k₀ DA k' hmob ↦ ?_⟩
  · obtain ⟨pts, inf, hP⟩ := hdir hmob
    refine ⟨by rw [hP, S.fE_baseChange, hι], ?_⟩
    have h := hSF' pts inf
    rw [← hP] at h
    exact CurveProb.decideLogW_valid S hC hx V.W.P ι h ws V.W.w hw
  · obtain ⟨S', h1, h2, h3, h4⟩ := mobW_valid hC S hx _ V.W.P ι (hSF' [] ⟨1, [], 0⟩) e k₀ DA
      (hmobC e k₀ DA k' hmob) ws V.W.w hw
    refine ⟨S', h1, h2, ?_, h4⟩
    rw [← h3, S.fE_baseChange, hι]

/-- **The decision with the antiderivative, on curves over `K`**: for every large bound the search
answers; it returns a witness exactly when `A(x, y)/D(x)` has an elementary antiderivative, and
every witness it returns gives that antiderivative explicitly (`CurveWK.valid`). -/
theorem decideEnumKW_decides (hC : ∀ c : Kc, c′ = 0) (S : CurveData Kc E) (hx : S.x′ = 1)
    (hgen : ∀ z : E, z ∈ Kc⟮S.x⟯⟮S.y⟯) (P0 : CurveProb (NF f)) (hS : P0.shapeOK = true)
    (ιc : NF f →+* Kc) (hSF : S.F = (toB P0.Fc).map (mapRingHom ιc)) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ o, decideEnumKW f P0 N = some o ∧
      (HasElementaryIntegral ((S.fE P0 ιc : Kc⟮S.x⟯⟮S.y⟯) : E) ↔ o.isSome) ∧
      ∀ V, o = some V → V.Src f P0 := by
  obtain ⟨N₀, hN₀⟩ := decideEnumK_decides f hC S hx hgen P0 hS ιc hSF
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨b, hb, hiff⟩ := hN₀ N hN
  have hmap := decideEnumKW_isSome f P0 N
  rw [hb] at hmap
  obtain ⟨o, ho, hob⟩ := Option.map_eq_some_iff.mp hmap
  refine ⟨o, ho, by rw [hiff, hob], fun V hV ↦ decideEnumKW_src f P0 N V (by rw [ho, hV])⟩

end Valid

end CurveNF
