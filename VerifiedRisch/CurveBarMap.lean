import VerifiedRisch.CurveFirst
import VerifiedRisch.CurveBar

/-!
# The curve over `ℚ(θ)` inside the curve over `K̄`

`FX C0` is the curve over `ℚ(θ)(x)`; the curve level's field is `AdjoinRoot (FX C0)`, with
`x′ = 1` (the base level's derivation) extended to `y`. `ψbar : AdjoinRoot (FX C0) → Ebar` is
coefficientwise on `ℚ(θ)(x) → K̄(x)` and sends `y ↦ y`:

* `fx_irreducible`: the curve over `ℚ(θ)(x)` is irreducible when it is over `K̄`;
* `ψbar_deriv`: `ψbar` commutes with the derivations;
* `decide_bar`: **the search halts**, and if the integrand has an elementary integral on the curve
  over `ℚ(θ)`, the search returns a witness (it has one over `K̄`, by persistence).
-/

open Polynomial CPoly Differential IntermediateField

namespace VerifiedRisch

namespace CurveBar

open Nf

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- `x′ = 1` on `ℚ(θ)(x)`, as the base level writes it. -/
noncomputable def vx : (NFK.NF f)[X] := GPoly.toPoly (nfRischField f).M (xW (nfOps f).O)

noncomputable scoped instance : Differential (RatFunc (NFK.NF f)) := ratFuncOfDeriv (vx f)

/-- `ℚ(θ)(x) → K̄(x)`. -/
noncomputable abbrev ρ : RatFunc (NFK.NF f) →+* RatFunc (Kbar f) :=
  ratFuncMap (algebraMap (NFK.NF f) (Kbar f))

lemma ρ_deriv (r : RatFunc (NFK.NF f)) : ρ f r′ = (ρ f r)′ :=
  ratFuncMap_deriv (fun c ↦ by rw [nf_deriv, map_zero, kbar_deriv]) (vx f) r

/-- The curve over `ℚ(θ)(x)`. -/
noncomputable def FX (C0 : Curves.CurveProb (NFC.NF f)) : (RatFunc (NFK.NF f))[X] :=
  (Sup.toB C0.Fc).map ((algebraMap (NFK.NF f)[X] (RatFunc (NFK.NF f))).comp
    (mapRingHom (nfConv f).symm.toRingHom))

variable (C0 : Curves.CurveProb (NFC.NF f))

lemma fx_map : (FX f C0).map (ρ f) = FbarX f C0 := by
  rw [FX, FbarX, Fbar, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun p ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, ratFuncMap_algebraMap,
    Polynomial.map_map]
  rfl

variable {f C0}

lemma fx_monic (hS : C0.shapeOK = true) : (FX f C0).Monic :=
  (CurveNF.shapeFacts C0 hS).2.1.1.map _

/-- **The curve is irreducible over `ℚ(θ)(x)`** when it is over `K̄`. -/
lemma fx_irreducible (hS : C0.shapeOK = true) (habs : AbsIrr f C0) : Irreducible (FX f C0) :=
  (fx_monic hS).irreducible_of_irreducible_map (ρ f) _ (by rw [fx_map]; exact fbarX_irreducible hS habs)

section Map

variable (f C0)

/-- `ℚ(θ)(x) → K̄(x)` as an algebra. -/
@[instance_reducible]
noncomputable def ρAlg : Algebra (RatFunc (NFK.NF f)) (RatFunc (Kbar f)) := (ρ f).toAlgebra

attribute [local instance] ρAlg

noncomputable instance : DifferentialAlgebra (RatFunc (NFK.NF f)) (RatFunc (Kbar f)) :=
  ⟨fun r ↦ (ρ_deriv f r).symm⟩

variable [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] [Fact (Irreducible (FbarX f C0))]
  [Fact (FbarX f C0).Monic]

omit [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] [Fact (Irreducible (FbarX f C0))]
  [Fact (FbarX f C0).Monic] in
lemma ebar_algebraMapX (r : RatFunc (NFK.NF f)) :
    algebraMap (RatFunc (NFK.NF f)) (Ebar f C0) r = AdjoinRoot.of _ (ρ f r) :=
  IsScalarTower.algebraMap_apply _ (RatFunc (Kbar f)) _ r

noncomputable instance : DifferentialAlgebra (RatFunc (NFK.NF f)) (Ebar f C0) :=
  ⟨fun r ↦ by
    rw [ebar_algebraMapX, ebar_algebraMapX, ← AdjoinRoot.algebraMap_eq, deriv_algebraMap,
      ← ρ_deriv]⟩

omit [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] [Fact (FbarX f C0).Monic] in
lemma aeval_root_fx : aeval (AdjoinRoot.root (FbarX f C0)) (FX f C0) = 0 := by
  rw [aeval_def, show algebraMap (RatFunc (NFK.NF f)) (Ebar f C0) =
    (AdjoinRoot.of _).comp (ρ f) from RingHom.ext (ebar_algebraMapX f C0), ← eval₂_map, fx_map,
    AdjoinRoot.eval₂_root]

/-- **The curve over `ℚ(θ)` inside the curve over `K̄`.** -/
noncomputable def ψbar : AdjoinRoot (FX f C0) →ₐ[RatFunc (NFK.NF f)] Ebar f C0 :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) _ (by rw [← aeval_root_fx f C0, aeval_def]; rfl)

omit [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic] in
lemma root_fx_separable : IsSeparable (RatFunc (NFK.NF f)) (AdjoinRoot.root (FX f C0)) := by
  have hirr : Irreducible (FX f C0) := Fact.out
  have hmon : (FX f C0).Monic := Fact.out
  change (minpoly _ _).Separable
  rw [AdjoinRoot.minpoly_root hirr.ne_zero, hmon.leadingCoeff, inv_one, map_one, mul_one]
  exact hirr.separable

/-- **`ψbar` commutes with the derivations.** -/
lemma ψbar_deriv (a : AdjoinRoot (FX f C0)) : ψbar f C0 a′ = (ψbar f C0 a)′ := by
  refine algHom_deriv_of_aeval _ (ψbar f C0).toRingHom.injective _ (root_fx_separable f C0) a ?_
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective a
  exact ⟨Q, (AdjoinRoot.aeval_eq Q).symm⟩

omit [Fact (FX f C0).Monic] [Fact (FbarX f C0).Monic] in
lemma ψbar_of (r : RatFunc (NFK.NF f)) :
    ψbar f C0 (AdjoinRoot.of _ r) = AdjoinRoot.of _ (ρ f r) := by
  rw [← AdjoinRoot.algebraMap_eq, AlgHom.commutes, ebar_algebraMapX]

omit [Fact (FX f C0).Monic] [Fact (FbarX f C0).Monic] in
lemma ψbar_root : ψbar f C0 (AdjoinRoot.root _) = AdjoinRoot.root _ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

omit [Fact (FX f C0).Monic] [Fact (FbarX f C0).Monic] [Fact (Irreducible (FbarX f C0))] in
instance : CharZero (AdjoinRoot (FX f C0)) :=
  charZero_of_injective_algebraMap (algebraMap (RatFunc (NFK.NF f)) (AdjoinRoot (FX f C0))).injective

variable {f C0}

/-- **The search halts on the curve, and finds every integral**: for every large bound it
answers, and if the integrand has an elementary integral on the curve over `ℚ(θ)`, the answer is a
witness, from RTB's search. -/
theorem decide_bar (hS : C0.shapeOK = true) (habs : AbsIrr f C0) (a : GPoly (GFrac (NFK.NF f))) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ o, CurveNF.decideFirst f (probOf f C0 a) N = some o ∧
      (HasElementaryIntegral (AdjoinRoot.mk (FX f C0)
        (CPoly.toPoly (a.map (GFrac.sem (nfRischField f).M)))) → o.isSome) ∧
      ∀ V, o = some V → V.Src f (probOf f C0 a) := by
  obtain ⟨N₀, h⟩ := CurveNF.decideFirst_decides f (kbar_deriv f) (curveBar hS habs)
    (xb_deriv f C0) (fun z ↦ ebar_gen z) (probOf f C0 a) (shapeOK_probOf f C0 hS a) (ιb f) rfl
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨o, ho, hiff, hsrc⟩ := h N hN
  refine ⟨o, ho, fun hE ↦ hiff.1 ?_, hsrc⟩
  let _ : Algebra (AdjoinRoot (FX f C0)) (Ebar f C0) := (ψbar f C0).toRingHom.toAlgebra
  have : DifferentialAlgebra (AdjoinRoot (FX f C0)) (Ebar f C0) :=
    ⟨fun a ↦ (ψbar_deriv f C0 a).symm⟩
  have hc : ∀ c : NFK.NF f, (ψbar f C0).toRingHom
      (AdjoinRoot.of _ (algebraMap (NFK.NF f) (RatFunc (NFK.NF f)) c)) =
      algebraMap (Kbar f) (Ebar f C0) (ιb f (nfConv f c)) := fun c ↦ by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψbar_of, ratFuncMap_C, ebar_algebraMap,
      ← AdjoinRoot.algebraMap_eq, ιb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  have hx : (ψbar f C0).toRingHom (AdjoinRoot.of _ RatFunc.X) = (curveBar hS habs).x := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψbar_of, ratFuncMap_X]; rfl
  have hy : (ψbar f C0).toRingHom (AdjoinRoot.root _) = (curveBar hS habs).y := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψbar_root]; rfl
  have h2 := hE.over_ext (Ebar f C0)
  rwa [show algebraMap _ (Ebar f C0) _ = _ from
    psi_sem_probOf f (curveBar hS habs) (ιb f) C0 (FX f C0) (ψbar f C0).toRingHom hc hx hy a]
    at h2

end Map

end CurveBar

end VerifiedRisch
