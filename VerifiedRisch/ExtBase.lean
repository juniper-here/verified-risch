import VerifiedRisch.FactorKt
import VerifiedRisch.FactorAlgNorm
import VerifiedRisch.AlgLevel
import VerifiedRisch.NormMono
import VerifiedRisch.Realize

/-!
# An extension of `K(t)` as an extension of `K₂(t)`

`L = K(t)[Z]/(F)`, `γ ∈ L` a root of the monic irreducible `G ∈ K[y]` generating the algebraic closure
`K₂ = K[y]/(G)` of `K` in `L`. `L` is `K₂(t)[Z]/(F₂)` for the irreducible factor `F₂` of `F` over
`K₂(t)` that vanishes at the root of `F` (`upPoly`), and `K₂` is algebraically closed in it.
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

section Code

variable (O : COps α) (w : GPoly α) (γ : GPoly (GFrac α)) (Fc : GPoly (GFrac α))

/-- The operations of `L = K(t)[Z]/(F)`. -/
abbrev ebA : COps (GPoly (GFrac α)) := (O.nmonomial w).algExt Fc

/-- A constant of `K` as an element of `K(t)`. -/
def ebConst (a : α) : GFrac α := ([a], [O.one])

/-- The element `t` of `L`. -/
def ebT : GPoly (GFrac α) := [(([O.zero, O.one] : GPoly α), ([O.one] : GPoly α))]

/-- A polynomial in `y` over `K`, evaluated at `γ ∈ L` (Horner's scheme). -/
def ebY (p : GPoly α) : GPoly (GFrac α) :=
  faEval (ebA O w Fc) (p.map fun a ↦ [ebConst O a]) γ

/-- A polynomial in `t` over `K₂`, evaluated at `y = γ`, `t = t`. -/
def ebN (n : GPoly (GPoly α)) : GPoly (GFrac α) :=
  faEval (ebA O w Fc) (n.map (ebY O w γ Fc)) (ebT O)

/-- An element of `K₂(t)` as an element of `L`. -/
def ebCoef (c : GFrac (GPoly α)) : GPoly (GFrac α) :=
  (ebA O w Fc).mul (ebN O w γ Fc c.1) ((ebA O w Fc).inv (ebN O w γ Fc c.2))

/-- The root `Z` of `F` in `L`. -/
def ebZ : GPoly (GFrac α) := [(O.nmonomial w).zero, (O.nmonomial w).one]

/-- An element of `K₂(t)[Z]/(F₂)` as an element of `K(t)[Z]/(F)`. -/
def downCode' (z : GPoly (GFrac (GPoly α))) : GPoly (GFrac α) :=
  faEval (ebA O w Fc) (z.map (ebCoef O w γ Fc)) (ebZ O w)

end Code

section Abstract

variable {E L : Type*} [Field E] [Field L] (ι : E →+* L) (F : E[X]) [Fact (Irreducible F)] (z : L)
  (hz : F.eval₂ ι z = 0)

/-- The map `E[Z]/(F) → L`, `Z ↦ z`. -/
noncomputable def ebLift : AdjoinRoot F →+* L := AdjoinRoot.lift ι z hz

lemma ebLift_mk (p : E[X]) : ebLift ι F z hz (AdjoinRoot.mk F p) = p.eval₂ ι z :=
  AdjoinRoot.lift_mk ..

lemma ebLift_bijective (hs : ∀ x : L, ∃ p : E[X], x = p.eval₂ ι z) :
    Function.Bijective (ebLift ι F z hz) := by
  refine ⟨(ebLift ι F z hz).injective, fun x ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hs x
  exact ⟨AdjoinRoot.mk F p, ebLift_mk _ _ _ _ _⟩

section Deriv

variable [Differential E] [Differential L] [Differential (AdjoinRoot F)]
  [DifferentialAlgebra E (AdjoinRoot F)] [CharZero E]

lemma ebLift_deriv (hι : ∀ a, (ι a)′ = ι a′) (x : AdjoinRoot F) :
    ebLift ι F z hz x′ = (ebLift ι F z hz x)′ := by
  letI : Algebra E L := ι.toAlgebra
  haveI : DifferentialAlgebra E L := ⟨fun a ↦ (hι a).symm ▸ rfl⟩
  have hz' : aeval z F = 0 := hz
  have hF0 : F ≠ 0 := (Fact.out : Irreducible F).ne_zero
  haveI : Module.Finite E (AdjoinRoot F) := (AdjoinRoot.powerBasis hF0).finite
  haveI : Algebra.IsSeparable E (AdjoinRoot F) := inferInstance
  exact algHom_deriv' (AdjoinRoot.liftAlgHom F (Algebra.ofId E L) z hz') (RingHom.injective _) x

end Deriv

end Abstract

section Setup

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)
  (w : GPoly α) (G : GPoly α) [Fact (Irreducible (GPoly.toPoly M G))] [Fact (GPoly.toPoly M G).Monic]
  [Differential (RatFunc K)] (M₁ : CField (GFrac α) (RatFunc K) (O.nmonomial w))
  (hD₁ : ∀ p : K[X], (algebraMap K[X] (RatFunc K) p)′ =
    algebraMap K[X] (RatFunc K) (implicitDeriv (GPoly.toPoly M w) p))
  (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M₁ Fc))] [Fact (GPoly.toPoly M₁ Fc).Monic]
  (γ : GPoly (GFrac α)) (hγ : aeval ((algM M₁ Fc).sem γ) (GPoly.toPoly M G) = 0)

include hD₁ in
lemma ebDA_K : DifferentialAlgebra K (RatFunc K) :=
  ⟨fun a ↦ by
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, hD₁, implicitDeriv_C, RatFunc.algebraMap_C]⟩

/-- The embedding `K₂ → L`, `y ↦ γ`. -/
noncomputable def ebι₀ : AL M G →+* AL M₁ Fc := AdjoinRoot.lift (algebraMap K (AL M₁ Fc)) _ hγ

lemma ebι₀_algebraMap (a : K) : ebι₀ M w G M₁ Fc γ hγ (algebraMap K (AL M G) a) = algebraMap K _ a :=
  AdjoinRoot.lift_of _

lemma ebι₀_root : ebι₀ M w G M₁ Fc γ hγ (AdjoinRoot.root _) = (algM M₁ Fc).sem γ :=
  AdjoinRoot.lift_root _

include hD₁ in
lemma ebι₀_deriv (a : AL M G) : ebι₀ M w G M₁ Fc γ hγ a′ = (ebι₀ M w G M₁ Fc γ hγ a)′ := by
  haveI := ebDA_K M w hD₁
  haveI : DifferentialAlgebra K (AL M₁ Fc) := ⟨fun a ↦ by
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) (AL M₁ Fc), deriv_algebraMap, deriv_algebraMap,
      ← IsScalarTower.algebraMap_apply]⟩
  have hz : aeval ((algM M₁ Fc).sem γ) (GPoly.toPoly M G) = 0 := hγ
  exact algHom_deriv' (AdjoinRoot.liftAlgHom (GPoly.toPoly M G) (Algebra.ofId K (AL M₁ Fc)) _ hz)
    (RingHom.injective _) a

/-- The element `t` of `L`. -/
noncomputable def ebτ : AL M₁ Fc := algebraMap (RatFunc K) (AL M₁ Fc) (algebraMap K[X] (RatFunc K) X)

lemma ebτ_poly (q : K[X]) : algebraMap (RatFunc K) (AL M₁ Fc) (algebraMap K[X] (RatFunc K) q) =
    q.eval₂ (algebraMap K (AL M₁ Fc)) (ebτ w M₁ Fc) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, eval₂_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, eval₂_mul, eval₂_C, eval₂_X_pow,
      RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    simp [ebτ]

include hD₁ in
lemma ebτ_deriv : (ebτ w M₁ Fc)′ = (GPoly.toPoly M w).eval₂ (algebraMap K (AL M₁ Fc)) (ebτ w M₁ Fc) := by
  unfold ebτ
  rw [deriv_algebraMap, hD₁, implicitDeriv_X]
  exact ebτ_poly w M₁ Fc _

lemma ebτ_inj : Function.Injective
    (eval₂RingHom (ebι₀ M w G M₁ Fc γ hγ) (ebτ w M₁ Fc)) := by
  refine (injective_iff_map_eq_zero _).2 fun P hP ↦ ?_
  by_contra hP0
  letI : Algebra (AL M G) (AL M₁ Fc) := (ebι₀ M w G M₁ Fc γ hγ).toAlgebra
  haveI : IsScalarTower K (AL M G) (AL M₁ Fc) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (ebι₀_algebraMap M w G M₁ Fc γ hγ a).symm
  have hint : IsIntegral (AL M G) (ebτ w M₁ Fc) :=
    IsAlgebraic.isIntegral ⟨P, hP0, by rw [aeval_def]; exact hP⟩
  haveI : Module.Finite K (AL M G) :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible (GPoly.toPoly M G)).ne_zero).finite
  have hK : IsIntegral K (ebτ w M₁ Fc) := isIntegral_trans _ hint
  obtain ⟨q, hqm, hq⟩ := hK
  have h1 : algebraMap (RatFunc K) (AL M₁ Fc) (algebraMap K[X] (RatFunc K) q) = 0 := by
    rw [ebτ_poly]; exact hq
  have h2 : algebraMap K[X] (RatFunc K) q = 0 := (algebraMap (RatFunc K) (AL M₁ Fc)).injective
    (by rw [h1, map_zero])
  exact hqm.ne_zero ((IsFractionRing.injective K[X] (RatFunc K)) (by rw [h2, map_zero]))

variable (w₂ : GPoly (GPoly α)) [Differential (RatFunc (AL M G))]

/-- The embedding `K₂(t) → L`, `y ↦ γ`, `t ↦ t`. -/
noncomputable def ebι : RatFunc (AL M G) →+* AL M₁ Fc :=
  evalHom (ebι₀ M w G M₁ Fc γ hγ) (ebτ w M₁ Fc) (ebτ_inj M w G M₁ Fc γ hγ)

lemma ebι_poly (p : (AL M G)[X]) :
    ebι M w G M₁ Fc γ hγ (algebraMap (AL M G)[X] (RatFunc (AL M G)) p) =
      p.eval₂ (ebι₀ M w G M₁ Fc γ hγ) (ebτ w M₁ Fc) :=
  evalHom_algebraMap _ _ _ _

lemma ebι_map (p : K[X]) :
    ebι M w G M₁ Fc γ hγ (algebraMap (AL M G)[X] (RatFunc (AL M G)) (p.map (algebraMap K (AL M G)))) =
      algebraMap (RatFunc K) (AL M₁ Fc) (algebraMap K[X] (RatFunc K) p) := by
  rw [ebι_poly, ebτ_poly, eval₂_map]
  congr 1
  exact RingHom.ext fun a ↦ ebι₀_algebraMap M w G M₁ Fc γ hγ a

include hD₁ in
lemma ebι_deriv
    (hw₂ : GPoly.toPoly (algM M G) w₂ = (GPoly.toPoly M w).map (algebraMap K (AL M G)))
    (hD₂ : ∀ p : (AL M G)[X], (algebraMap (AL M G)[X] (RatFunc (AL M G)) p)′ =
      algebraMap (AL M G)[X] (RatFunc (AL M G)) (implicitDeriv (GPoly.toPoly (algM M G) w₂) p))
    (z : RatFunc (AL M G)) : (ebι M w G M₁ Fc γ hγ z)′ = ebι M w G M₁ Fc γ hγ z′ := by
  have hτ : (ebτ w M₁ Fc)′ = (GPoly.toPoly (algM M G) w₂).eval₂ (ebι₀ M w G M₁ Fc γ hγ)
      (ebτ w M₁ Fc) := by
    rw [hw₂, eval₂_map]
    have : (ebι₀ M w G M₁ Fc γ hγ).comp (algebraMap K (AL M G)) = algebraMap K (AL M₁ Fc) :=
      RingHom.ext fun a ↦ ebι₀_algebraMap M w G M₁ Fc γ hγ a
    rw [this]
    exact ebτ_deriv M w M₁ hD₁ Fc
  have hpoly : ∀ p : (AL M G)[X], (ebι M w G M₁ Fc γ hγ (algebraMap (AL M G)[X] (RatFunc (AL M G)) p))′ =
      ebι M w G M₁ Fc γ hγ (algebraMap (AL M G)[X] (RatFunc (AL M G)) p)′ := fun p ↦ by
    rw [hD₂, ebι_poly, ebι_poly, deriv_eval₂ _ (fun a ↦ (ebι₀_deriv M w G M₁ hD₁ Fc γ hγ a).symm) _ _ hτ]
  have hq := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  exact map_deriv_of_mul_eq _ hq ((div_eq_iff hq).1 (RatFunc.num_div_denom z)).symm (hpoly _) (hpoly _)

end Setup

end VerifiedRisch
