import VerifiedRisch.ParDescent

/-!
# Realizations of a tower

A tower's field `K` is concrete: iterated rational functions. A **realization** is a differential
field `E` with elements that satisfy the tower's equations: `x′ = 1`, and `τ′ = u′/u` or
`τ′ = u′ τ`, `τ ≠ 0`, for every level. It then contains `K`: the evaluation is injective, because
the levels add no new constants (`eval_injective`), and commutes with the derivation. So the
procedures' answers hold in every realization (`Realization.elemMod_eq_none_iff`).
-/

universe u v

open Polynomial Differential

namespace VerifiedRisch

section Eval

variable {K : Type u} {E : Type v} [Field K] [Differential K] [Field E] [Differential E]
  (j : K →+* E) (hj : ∀ a, (j a)′ = j a′) (w : K[X]) (τ : E) (hτ : τ′ = w.eval₂ j τ)

include hj hτ in
/-- Evaluation at `τ` turns the derivation with `t′ = w` into that of `E`. -/
lemma deriv_eval₂ (p : K[X]) : (p.eval₂ j τ)′ = (implicitDeriv w p).eval₂ j τ := by
  let _ : Algebra K E := j.toAlgebra
  have _ : DifferentialAlgebra K E := ⟨hj⟩
  exact deriv_aeval_eq_implicitDeriv τ w hτ p

include hj hτ in
/-- **`τ` is transcendental**, when no irreducible polynomial that vanishes at `τ` divides its
derivative. -/
theorem eval_injective (hn : ∀ p : K[X], Irreducible p → p.eval₂ j τ = 0 → ¬p ∣ implicitDeriv w p) :
    Function.Injective (eval₂RingHom j τ) := by
  refine (injective_iff_map_eq_zero _).2 fun P hP ↦ ?_
  by_contra hP0
  obtain ⟨p, hp, hpP⟩ : ∃ p : K[X], Irreducible p ∧ p.eval₂ j τ = 0 := by
    have h0 : (UniqueFactorizationMonoid.factors P).prod.eval₂ j τ = 0 := by
      obtain ⟨u, hu⟩ := (UniqueFactorizationMonoid.factors_prod hP0).symm
      rw [← hu, eval₂_mul]
      exact mul_eq_zero_of_left hP _
    rw [← coe_eval₂RingHom, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
    obtain ⟨p, hp, h⟩ := h0
    exact ⟨p, UniqueFactorizationMonoid.irreducible_of_factor p hp, h⟩
  have h1 := deriv_eval₂ j hj w τ hτ p
  rw [hpP, map_zero] at h1
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.2 (hn p hp hpP))
  have := congrArg (eval₂ j τ) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, hpP, ← h1, mul_zero, mul_zero, add_zero, eval₂_one] at this
  exact zero_ne_one this

/-- **Evaluation at `τ`** as a map on `K(t)`. -/
noncomputable def evalHom (hinj : Function.Injective (eval₂RingHom j τ)) : RatFunc K →+* E :=
  IsFractionRing.lift (A := K[X]) hinj

omit [Differential K] [Differential E] in
lemma evalHom_algebraMap (hinj : Function.Injective (eval₂RingHom j τ)) (p : K[X]) :
    evalHom j τ hinj (algebraMap K[X] (RatFunc K) p) = p.eval₂ j τ :=
  IsFractionRing.lift_algebraMap hinj p

include hj hτ in
lemma evalHom_deriv (hinj : Function.Injective (eval₂RingHom j τ)) :
    letI := ratFuncOfDeriv w
    ∀ z : RatFunc K, (evalHom j τ hinj z)′ = evalHom j τ hinj z′ := by
  let _ := ratFuncOfDeriv w
  intro z
  have hpoly : ∀ p : K[X], (evalHom j τ hinj (algebraMap K[X] (RatFunc K) p))′ =
      evalHom j τ hinj (algebraMap K[X] (RatFunc K) p)′ := fun p ↦ by
    rw [ratFuncOfDeriv_algebraMap, evalHom_algebraMap, evalHom_algebraMap,
      deriv_eval₂ j hj w τ hτ]
  have hq := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  exact map_deriv_of_mul_eq _ hq ((div_eq_iff hq).1 (RatFunc.num_div_denom z)).symm (hpoly _)
    (hpoly _)

end Eval

/-- **A realization of a level** in the differential field `E`. -/
structure Realization (L : Level) (E : Type v) [Field E] [Differential E] where
  hom : L.K →+* E
  deriv : ∀ a, (hom a)′ = hom a′

variable {E : Type v} [Field E] [Differential E]

section Base

variable {α k : Type} [Field k] [Differential k] [CharZero k] {P : RischOps α}
  (R : RischField k P) (hK : ∀ a : k, a′ = 0) (h1 : R.ldrOk 1) (i : k →+* E)
  (hi : ∀ c, (i c)′ = 0) (x : E) (hx : x′ = 1)

omit [CharZero k] in
include hK hi in
lemma const_comm (a : k) : (i a)′ = i a′ := by rw [hi, hK, map_zero]

include hx in
lemma base_eq : x′ = (GPoly.toPoly R.M (xW P.O)).eval₂ i x := by
  rw [toPoly_xW, hx, eval₂_one]

include R hK hi hx in
lemma base_injective : Function.Injective (eval₂RingHom i x) :=
  eval_injective i (const_comm hK i hi) _ x (base_eq R i x hx) fun p hp _ ↦ by
    have := xConst R.M hK
    rw [toPoly_xW] at this ⊢
    exact normal_prim _ this hp

/-- **The base `k(x)`** is realized by constants `c ↦ i c` and an element `x` with `x′ = 1`. -/
noncomputable def Realization.ofConst : Realization (ParLevel.ofConst R hK h1).toLevel E :=
  ⟨evalHom i x (base_injective R hK i hi x hx),
    evalHom_deriv i (const_comm hK i hi) _ x (base_eq R i x hx) _⟩

lemma Realization.ofConst_x :
    (Realization.ofConst R hK h1 i hi x hx).hom (RatFunc.X : RatFunc k) = x := by
  rw [← RatFunc.algebraMap_X]
  exact (evalHom_algebraMap i x (base_injective R hK i hi x hx) X).trans (eval₂_X _ _)

lemma Realization.ofConst_const (c : k) :
    (Realization.ofConst R hK h1 i hi x hx).hom (algebraMap k (RatFunc k) c) = i c := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
  exact (evalHom_algebraMap i x (base_injective R hK i hi x hx) (C c)).trans (eval₂_C _ _)

end Base

section Ext

variable {L : Level} (ρ : Realization L E) (exp : Bool) (u : L.α)
  (hu : exp = false → L.R.M.sem u ≠ 0)
  (hconst : letI := ratFuncOfDeriv (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u)))
    ∀ a : RatFunc L.K, a′ = 0 → a ∈ Set.range (algebraMap L.K (RatFunc L.K))) (τ : E)

/-- `τ` satisfies the equation of `log u` or `exp u`. -/
def Realization.IsNew : Prop :=
  if exp then τ ≠ 0 ∧ τ′ = (ρ.hom (L.R.M.sem u))′ * τ
  else τ′ = Differential.logDeriv (ρ.hom (L.R.M.sem u))

variable {ρ exp u τ} (hτ : ρ.IsNew exp u τ)

include hτ in
lemma ext_eq : τ′ = (GPoly.toPoly L.R.M (ktW L.P.O exp (ktEta L.P.O exp u))).eval₂ ρ.hom τ := by
  cases exp
  · rw [toPoly_ktW_log L.R u, eval₂_C, Differential.logDeriv, map_div₀, ← ρ.deriv]
    exact hτ
  · rw [toPoly_ktW_exp' L.R u, eval₂_mul, eval₂_C, eval₂_X, ← ρ.deriv]
    exact hτ.2

include hconst hτ in
lemma ext_injective : Function.Injective (eval₂RingHom ρ.hom τ) :=
  eval_injective ρ.hom ρ.deriv _ τ (ext_eq hτ) fun p hp hp0 ↦ by
    cases exp
    · rw [toPoly_ktW_log L.R u] at hconst ⊢
      exact normal_prim _ hconst hp
    · rw [toPoly_ktW_exp' L.R u] at hconst ⊢
      refine normal_exp _ hconst hp fun ⟨q, hq⟩ ↦ ?_
      have hq1 : IsUnit q := (hp.isUnit_or_isUnit hq).resolve_left not_isUnit_X
      rw [hq, eval₂_mul, eval₂_X] at hp0
      exact mul_ne_zero hτ.1 (hq1.map (eval₂RingHom ρ.hom τ)).ne_zero hp0

/-- **A new level** is realized by an element that satisfies its equation. -/
noncomputable def Realization.ext : Realization (L.ext exp u hu hconst) E :=
  ⟨evalHom ρ.hom τ (ext_injective hconst hτ), evalHom_deriv ρ.hom ρ.deriv _ τ (ext_eq hτ) _⟩

lemma Realization.ext_t :
    (Realization.ext hu hconst hτ).hom (RatFunc.X : RatFunc L.K) = τ := by
  rw [← RatFunc.algebraMap_X]
  exact (evalHom_algebraMap ρ.hom τ (ext_injective hconst hτ) X).trans (eval₂_X _ _)

lemma Realization.ext_coe (a : L.K) :
    (Realization.ext hu hconst hτ).hom (algebraMap L.K (RatFunc L.K) a) = ρ.hom a := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
  exact (evalHom_algebraMap ρ.hom τ (ext_injective hconst hτ) (C a)).trans (eval₂_C _ _)

end Ext

/-- **The integrator answers for every realization** `E` generated by the tower and constants. -/
theorem Realization.integrate_spec {L : Level} {E : Type} [Field E] [Differential E]
    (ρ : Realization L E)
    (hgen : ∀ z : E, z ∈ Subfield.closure (Set.range ρ.hom ∪ {c : E | c′ = 0})) (f : L.α) :
    match L.P.integrate f with
    | .elem g logs => letI := ρ.hom.toAlgebra
        Holds (ρ.hom (L.R.M.sem f)) (ρ.hom (L.R.M.sem g)) (logs.map fun l ↦
          LogPoly.mapAlg ⟨GPoly.toPoly L.R.M l.R, GPoly.toPoly L.R.M l.C, GPoly.toPoly L.R.M l.S⟩)
    | .nonElem => ¬ HasElementaryIntegral (ρ.hom (L.R.M.sem f)) := by
  have h := L.decide f
  split
  · rename_i g logs hr
    rw [hr] at h
    let _ := ρ.hom.toAlgebra
    have _ : DifferentialAlgebra L.K E := ⟨ρ.deriv⟩
    have := holds_map (L := E) h
    rwa [List.map_map] at this
  · rename_i hr
    rw [hr] at h
    exact fun hel ↦ h ((hasElementaryIntegral_map_iff ρ.hom ρ.deriv hgen _).1 hel)

/-- **`elemMod` answers for every realization**: if `E` is generated by the tower and constants,
`none` means that no constants of `E` make `f − Σ dᵢ ωᵢ` elementary over `E`. -/
theorem Realization.elemMod_eq_none_iff {L : ParLevel} {E : Type} [Field E] [Differential E]
    (ρ : Realization L.toLevel E)
    (hgen : ∀ z : E, z ∈ Subfield.closure (Set.range ρ.hom ∪ {c : E | c′ = 0}))
    (f : L.α) (ωs : List L.α) :
    L.elemMod f ωs = none ↔ ∀ x : ℕ → E, (∀ i < ωs.length, (x i)′ = 0) →
      ¬ HasElementaryIntegral (ρ.hom (L.R.M.sem f) -
        ∑ i ∈ Finset.range ωs.length, x i * ρ.hom (L.R.M.sem (ωs.getD i L.P.O.zero))) :=
  L.elemMod_eq_none_iff_ext f ωs ρ.hom ρ.deriv hgen

end VerifiedRisch
