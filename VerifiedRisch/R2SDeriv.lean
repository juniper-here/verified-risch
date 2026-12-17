import VerifiedRisch.R2SModel
import RischTragerBronstein.Differential.Monomial

/-!
# Derivations of the `s`-curve ring (milestone S1)

`ratDiff g`: the derivation of `K(s)` with `c′` on `K` and `s′ = g` (for any `g ∈ K(s)`: the
combination `(1 − g) D₀ + g D₁` of RTB's `ratFuncOfDeriv 0` and `ratFuncOfDeriv 1`).
`rootDiff P`: for `P` coprime to `P′` over a differential field `F`, the derivation of `F[Y]/(P)`
with `Y′ = −P^D(Y)/P′(Y)`. With `g = w` a polynomial this is the `hD`, `hw` setting of
`R2InfOne` on the `s`-curve; with `g = (η/E) s^(1−E)` it is the derivation of `L ↪ B`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

variable {K : Type*} [Field K] [Differential K]

/-- The differential structure of `K(s)` with `c′` on `K` and `s′ = g`. -/
@[instance_reducible] noncomputable def ratDiff (g : RatFunc K) : Differential (RatFunc K) :=
  letI d0 := ratFuncOfDeriv (0 : K[X])
  letI d1 := ratFuncOfDeriv (1 : K[X])
  ⟨d0.deriv + g • (d1.deriv - d0.deriv)⟩

lemma ratDiff_algebraMap (g : RatFunc K) (p : K[X]) :
    letI := ratDiff g
    (algebraMap K[X] (RatFunc K) p)′ =
      algebraMap K[X] (RatFunc K) (mapCoeffs p) +
        g * algebraMap K[X] (RatFunc K) (derivative p) := by
  have h0 : (ratFuncOfDeriv (0 : K[X])).deriv (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (implicitDeriv 0 p) := ratFuncOfDeriv_algebraMap (0 : K[X]) p
  have h1 : (ratFuncOfDeriv (1 : K[X])).deriv (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (implicitDeriv 1 p) := ratFuncOfDeriv_algebraMap (1 : K[X]) p
  show ((ratFuncOfDeriv (0 : K[X])).deriv + g • ((ratFuncOfDeriv (1 : K[X])).deriv -
    (ratFuncOfDeriv (0 : K[X])).deriv)) _ = _
  simp only [Derivation.add_apply, Derivation.smul_apply, Derivation.sub_apply, smul_eq_mul, h0, h1]
  have e1 : implicitDeriv (0 : K[X]) p = mapCoeffs p := by simp [implicitDeriv]
  have e2 : implicitDeriv (1 : K[X]) p = mapCoeffs p + derivative p := by simp [implicitDeriv]
  rw [e1, e2, map_add]
  ring


section Root

variable {F : Type*} [Field F] [Differential F] (P : F[X]) (hP : IsCoprime P (derivative P))

/-- `P′(Y)⁻¹`, as `mk b` with `a P + b P′ = 1`. -/
noncomputable def derivInv : AdjoinRoot P :=
  AdjoinRoot.mk P (Classical.choose (Classical.choose_spec hP))

omit [Differential F] in
lemma derivInv_mul : derivInv P hP * aeval (AdjoinRoot.root P) (derivative P) = 1 := by
  have := Classical.choose_spec (Classical.choose_spec hP)
  have h := congrArg (AdjoinRoot.mk P) this
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at h
  rw [derivInv, AdjoinRoot.aeval_eq]
  exact h

/-- `Y′ = −P^D(Y) / P′(Y)`, as a polynomial. -/
noncomputable def rootDerivPoly : F[X] :=
  Function.surjInv AdjoinRoot.mk_surjective
    (-(aeval (AdjoinRoot.root P) (mapCoeffs P)) * derivInv P hP)

lemma mk_rootDerivPoly : AdjoinRoot.mk P (rootDerivPoly P hP) =
    -(aeval (AdjoinRoot.root P) (mapCoeffs P)) * derivInv P hP :=
  Function.surjInv_eq AdjoinRoot.mk_surjective _

/-- **The derivation of `F[Y]/(P)`** for a separable `P`: `a′` on `F`, `Y′ = −P^D(Y)/P′(Y)`. -/
@[instance_reducible] noncomputable def rootDiff : Differential (AdjoinRoot P) where
  deriv := Derivation.liftOfSurjective (f := (AdjoinRoot.mk P).toIntAlgHom) AdjoinRoot.mk_surjective
    (d := implicitDeriv (rootDerivPoly P hP)) (by
      rintro x hx
      simp only [RingHom.toIntAlgHom_apply, AdjoinRoot.mk_eq_zero] at hx ⊢
      obtain ⟨q, rfl⟩ := hx
      simp only [Derivation.leibniz, smul_eq_mul]
      refine dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ?_ _)
      rw [← AdjoinRoot.mk_eq_zero]
      unfold implicitDeriv
      simp only [Derivation.coe_add, Derivation.coe_smul, Pi.add_apply,
        Pi.smul_apply, Derivation.restrictScalars_apply, derivative'_apply, smul_eq_mul, map_add,
        map_mul]
      rw [mk_rootDerivPoly, ← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq]
      have := derivInv_mul P hP
      linear_combination (-(aeval (AdjoinRoot.root P) (mapCoeffs P))) * this)


lemma rootDiff_mk (q : F[X]) :
    letI := rootDiff P hP
    (AdjoinRoot.mk P q)′ = AdjoinRoot.mk P (implicitDeriv (rootDerivPoly P hP) q) :=
  Derivation.liftOfSurjective_apply (f := (AdjoinRoot.mk P).toIntAlgHom)
    AdjoinRoot.mk_surjective _ q

lemma rootDiff_algebraMap (a : F) :
    letI := rootDiff P hP
    (algebraMap F (AdjoinRoot P) a)′ = algebraMap F (AdjoinRoot P) a′ := by
  let _ := rootDiff P hP
  have := rootDiff_mk P hP (C a)
  rw [implicitDeriv_C] at this
  exact this

lemma rootDiff_root :
    letI := rootDiff P hP
    aeval (AdjoinRoot.root P) (mapCoeffs P) +
      aeval (AdjoinRoot.root P) (derivative P) * (AdjoinRoot.root P)′ = 0 := by
  let _ := rootDiff P hP
  have h1 := rootDiff_mk P hP X
  rw [implicitDeriv_X, mk_rootDerivPoly] at h1
  have h2 : (AdjoinRoot.mk P X)′ = (AdjoinRoot.root P)′ := rfl
  rw [h2] at h1
  rw [h1]
  have := derivInv_mul P hP
  linear_combination (aeval (AdjoinRoot.root P) (mapCoeffs P)) * (-this) 

end Root


namespace SB

variable {K : Type*} [Field K] [Differential K] {k E : ℕ} {p : ℕ → K[X]}

/-- **The derivation of the `s`-curve ring** with `c′` on `K` and `s′ = g`. -/
@[instance_reducible] noncomputable def diff (g : RatFunc K) (hsep : (sPoly K k E p).Separable) :
    Differential (SB K k E p) :=
  letI := ratDiff g
  rootDiff (sPoly K k E p) hsep

/-- **`hD`**: for `s′ = w ∈ K[X]`, `p ↦ p(s)` is `implicitDeriv w`. -/
lemma diff_hD (w : K[X]) (hsep : (sPoly K k E p).Separable) (q : K[X]) :
    letI := diff (algebraMap K[X] (RatFunc K) w) hsep
    (algebraMap K[X] (SB K k E p) q)′ = algebraMap K[X] (SB K k E p) (implicitDeriv w q) := by
  let _ := diff (k := k) (E := E) (p := p) (algebraMap K[X] (RatFunc K) w) hsep
  let _ := ratDiff (algebraMap K[X] (RatFunc K) w)
  have h1 : (algebraMap K[X] (SB K k E p) q)′ =
      algebraMap (RatFunc K) (SB K k E p) ((algebraMap K[X] (RatFunc K) q)′) := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E p)]
    exact rootDiff_algebraMap (sPoly K k E p) hsep _
  rw [h1, ratDiff_algebraMap, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (SB K k E p)]
  simp only [implicitDeriv, Derivation.add_apply, Derivation.smul_apply, map_add, map_mul,
    Derivation.restrictScalars_apply, derivative'_apply, smul_eq_mul]

end SB

end VerifiedRisch.R2
