import VerifiedRisch.RootKind
import VerifiedRisch.Realize

/-!
# One root step of a tower, with values in a differential field

A tower stands for functions near a point: a `Realization` maps its top field to a differential field `E`. Let `e ∈ E` be a root of a polynomial `p`
over the tower. `rootStep` takes the factor of `p` that vanishes at `e` and asks `rootKind`, with one of three results (`RootOut`):

* `old`: `e` is the value of an element of the tower;
* `new`: the tower with a root adjoined, realized in `E` with `e` as the value of the root;
* `const`: a constant `c ∈ E` that is algebraic over the tower and not a value of it, with its minimal polynomial. The tower has to be built over a
  larger field of constants.

So `√(−x)` becomes `i √x` or `−i √x`, whichever has the value `e`. The factor is found by a test `vanish`, which says whether a factor vanishes at `e`.
-/

open Polynomial Differential

namespace VerifiedRisch

universe v

variable {E : Type v} [Field E] [Differential E]

section Lift

variable {L : Level} (ρ : Realization L E) {Fc : GPoly L.α} [Fact (Irreducible (GPoly.toPoly L.R.M Fc))] [Fact (GPoly.toPoly L.R.M Fc).Monic] {e : E}
  (he : (GPoly.toPoly L.R.M Fc).eval₂ ρ.hom e = 0)

/-- `K[y]/(F) → E`, `y ↦ e`. -/
noncomputable def Realization.algHom : AL L.R.M Fc →+* E := AdjoinRoot.lift ρ.hom e he

omit [Fact (GPoly.toPoly L.R.M Fc).Monic] in
lemma Realization.algHom_coe (a : L.K) : ρ.algHom he (algebraMap L.K (AL L.R.M Fc) a) = ρ.hom a := AdjoinRoot.lift_of he

omit [Fact (GPoly.toPoly L.R.M Fc).Monic] in
lemma Realization.algHom_root : ρ.algHom he (AdjoinRoot.root _) = e := AdjoinRoot.lift_root he

lemma Realization.algHom_deriv (z : AL L.R.M Fc) : (ρ.algHom he z)′ = ρ.algHom he z′ := by
  let _ := ρ.hom.toAlgebra
  have _ : DifferentialAlgebra L.K E := ⟨ρ.deriv⟩
  have _ := (AdjoinRoot.powerBasis (Fact.out : Irreducible (GPoly.toPoly L.R.M Fc)).ne_zero).finite
  let φ : AL L.R.M Fc →ₐ[L.K] E := ⟨ρ.algHom he, ρ.algHom_coe he⟩
  exact (algHom_deriv' φ φ.toRingHom.injective z).symm

end Lift

/-- **A root** is realized by a root of its polynomial. -/
noncomputable def Realization.alg {L : RootLevel} (ρ : Realization L.toLevel E) {Fc : GPoly L.α} (h1 : Irreducible (GPoly.toPoly L.R.M Fc))
    (h2 : (GPoly.toPoly L.R.M Fc).Monic) (hA : L.Covered Fc) (hF : haveI := Fact.mk h1; haveI := Fact.mk h2; NoNewAlg L.R.M Fc) {e : E}
    (he : (GPoly.toPoly L.R.M Fc).eval₂ ρ.hom e = 0) : Realization (L.alg Fc h1 h2 hA hF).toLevel E :=
  haveI := Fact.mk h1
  haveI := Fact.mk h2
  ⟨ρ.algHom he, ρ.algHom_deriv he⟩

/-- The result of a root step at `e ∈ E`. -/
inductive RootOut (L : RootLevel) (ρ : Realization L.toLevel E) (e : E) : Type (max 1 v)
  /-- `e` is the value of `r`. -/
  | old (r : L.α) (h : ρ.hom (L.R.M.sem r) = e)
  /-- A new level with `e` as the value of `r`; `incl` maps the codes of `L` to it. -/
  | new (L' : RootLevel) (ρ' : Realization L'.toLevel E) (incl : L.α → L'.α) (hincl : ∀ a, ρ'.hom (L'.R.M.sem (incl a)) = ρ.hom (L.R.M.sem a))
      (r : L'.α) (h : ρ'.hom (L'.R.M.sem r) = e) (cov : ∀ G, L'.Covered G) (hM : Function.Surjective L'.R.M.sem)
  /-- A constant `c` that the tower needs first, with its minimal polynomial `m`, which has constant coefficients. -/
  | const (c : E) (hc : c′ = 0) (m : GPoly L.α) (h1 : Irreducible (GPoly.toPoly L.R.M m)) (h2 : (GPoly.toPoly L.R.M m).Monic)
      (h3 : ∀ i, ((GPoly.toPoly L.R.M m).coeff i)′ = 0) (h0 : (GPoly.toPoly L.R.M m).eval₂ ρ.hom c = 0) (hn : c ∉ ρ.hom.range)

section Step

variable (L : RootLevel) (hcov : ∀ G, L.Covered G) (hM : Function.Surjective L.R.M.sem) (ρ : Realization L.toLevel E) (e : E)

/-- The step for an irreducible polynomial `q` that vanishes at `e`. -/
noncomputable def rootStepIrr (q : GPoly L.α) (h1 : Irreducible (GPoly.toPoly L.R.M q)) (h2 : (GPoly.toPoly L.R.M q).Monic)
    (he : (GPoly.toPoly L.R.M q).eval₂ ρ.hom e = 0) : RootOut L ρ e :=
  haveI := Fact.mk h1
  haveI := Fact.mk h2
  have hs : RootKindSpec L.R q (rootKind L.P L.X q) := rootKind_spec L.R q L.spec.sol L.spec.fac
  match rootKind L.P L.X q, hs with
  | .old r, hs => .old r (by rw [show GPoly.toPoly L.R.M q = _ from hs, eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at he; exact he.symm)
  | .new, hs => .new (L.alg q h1 h2 (hcov q) hs.2) (ρ.alg h1 h2 (hcov q) hs.2 he) (fun a ↦ [a])
      (fun a ↦ (congrArg (ρ.algHom he) (sem_singleton L.R.M q a)).trans (ρ.algHom_coe he _)) (R2.tPoly L.P.O)
      ((congrArg (ρ.algHom he) (sem_tPoly L.R.M q)).trans (ρ.algHom_root he)) (L.alg_covered hcov q h1 h2 (hcov q) hs.2)
      (L.alg_surjective hM q h1 h2 (hcov q) hs.2)
  | .const z m, ⟨hz, hm, hi, hmo, hd, hc, _⟩ => .const (ρ.algHom he ((algM L.R.M q).sem z)) (by rw [ρ.algHom_deriv, hz, map_zero]) m hi hmo hc
      (by
        have h := congrArg (ρ.algHom he) (minpoly.aeval L.K ((algM L.R.M q).sem z))
        rw [← hm, map_zero, aeval_def, hom_eval₂] at h
        rwa [show (ρ.algHom he).comp (algebraMap L.K (AL L.R.M q)) = ρ.hom from RingHom.ext (ρ.algHom_coe he)] at h)
      (by
        rintro ⟨k, hk⟩
        have h : (algM L.R.M q).sem z = algebraMap L.K (AL L.R.M q) k := (ρ.algHom he).injective (by rw [ρ.algHom_coe, hk])
        have := (AdjoinRoot.powerBasis h1.ne_zero).finite
        rw [hm] at hd
        exact (minpoly.two_le_natDegree_iff (IsIntegral.of_finite L.K ((algM L.R.M q).sem z))).1 hd ⟨k, h.symm⟩)

/-- **A root step**: `e` is a root of `p ≠ 0`, and `vanish` says which factors of `p` vanish at `e`. -/
noncomputable def rootStep (p : GPoly L.α) (hp : GPoly.toPoly L.R.M p ≠ 0) (he : (GPoly.toPoly L.R.M p).eval₂ ρ.hom e = 0) (vanish : GPoly L.α → Bool)
    (hv : ∀ q ∈ L.X.fac p, vanish q = true ↔ (GPoly.toPoly L.R.M q).eval₂ ρ.hom e = 0) : RootOut L ρ e :=
  match hq : (L.X.fac p).find? vanish with
  | some q => rootStepIrr L hcov hM ρ e q (L.spec.fac.irr p q (List.mem_of_find?_eq_some hq)) (L.spec.fac.monic p q (List.mem_of_find?_eq_some hq))
      ((hv q (List.mem_of_find?_eq_some hq)).1 (List.find?_some hq))
  | none => absurd hq (by
      let _ := ρ.hom.toAlgebra
      have hint : IsIntegral L.K e := IsAlgebraic.isIntegral ⟨_, hp, he⟩
      obtain ⟨q, hq, hqe⟩ := L.spec.fac.complete p hp _ (minpoly.monic hint) (minpoly.irreducible hint) (minpoly.dvd _ _ he)
      intro h
      exact absurd ((hv q hq).2 (by rw [hqe]; exact minpoly.aeval _ _)) (List.find?_eq_none.1 h q hq))

end Step

end VerifiedRisch
