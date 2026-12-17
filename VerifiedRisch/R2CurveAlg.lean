import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.FieldTheory.Minpoly.Field

/-!
# A finite algebra with a squarefree characteristic polynomial is a curve

`A` a finite-dimensional commutative algebra over a field `K`, `a ∈ A` with squarefree
characteristic polynomial `χ` of multiplication by `a`: every irreducible factor of `χ` divides
the minimal polynomial (an eigenvector over `K[Z]/(p)`), so `minpoly = χ`, `A = K[a] ≅ K[Z]/(χ)`
(`presEquivOf`) and `A` is reduced.
-/

open Polynomial Module TensorProduct

namespace VerifiedRisch.R2

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [FiniteDimensional K A]

/-- Every irreducible factor of the characteristic polynomial of `a` divides its minimal
polynomial. -/
theorem irreducible_dvd_minpoly_of_dvd_charpoly (a : A) {p : K[X]} (hp : Irreducible p)
    (hd : p ∣ (Algebra.lmul K A a).charpoly) : p ∣ minpoly K a := by
  by_contra hnd
  obtain ⟨u, w, huw⟩ := (Irreducible.coprime_iff_not_dvd hp).2 hnd
  set f := Algebra.lmul K A a with hf
  have hμ : aeval f (minpoly K a) = 0 := by
    rw [hf, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hinv : aeval f u * aeval f p = 1 := by
    have := congrArg (aeval f) huw
    simp only [map_add, map_mul, map_one, hμ, mul_zero, add_zero] at this
    exact this
  have := Fact.mk hp
  let L := AdjoinRoot p
  have hroot : (f.baseChange L).charpoly.IsRoot (AdjoinRoot.root p) := by
    obtain ⟨q, hq⟩ := hd
    rw [LinearMap.charpoly_baseChange, hq, Polynomial.map_mul, IsRoot, eval_mul]
    simp
    left; rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 hroot).exists_hasEigenvector
  have h1 : aeval (f.baseChange L) p v = 0 := by
    have := Module.End.aeval_apply_of_hasEigenvector hv (p := p.map (algebraMap K L))
    rw [Polynomial.aeval_map_algebraMap] at this
    rw [this]
    simp
    left; rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self
  have h2 : aeval (f.baseChange L) p = (aeval f p).baseChange L := by
    have := Polynomial.aeval_algHom_apply (Module.End.baseChangeHom K L A) f p
    exact this
  have h3 : (aeval f u).baseChange L * (aeval f p).baseChange L = 1 := by
    rw [← LinearMap.baseChange_mul, hinv, LinearMap.baseChange_one]
  have : v = 0 := by
    have := congrArg (fun g ↦ (aeval f u).baseChange L g) h1
    simp only [h2, map_zero] at this
    rw [← Module.End.mul_apply, h3] at this
    simpa using this
  exact hv.2 this

/-- A squarefree characteristic polynomial is the minimal polynomial. -/
theorem minpoly_eq_charpoly_of_squarefree (a : A) (h : Squarefree (Algebra.lmul K A a).charpoly) :
    minpoly K a = (Algebra.lmul K A a).charpoly := by
  have hint : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hmin : minpoly K (Algebra.lmul K A a) = minpoly K a :=
    minpoly.algHom_eq _ (Algebra.lmul_injective (R := K)) a
  have hdvd : minpoly K a ∣ (Algebra.lmul K A a).charpoly :=
    hmin ▸ LinearMap.minpoly_dvd_charpoly _
  obtain ⟨r, hr⟩ := hdvd
  by_cases hu : IsUnit r
  · exact eq_of_monic_of_associated (minpoly.monic hint) (LinearMap.charpoly_monic _)
      ⟨hu.unit, by rw [hr]; rfl⟩
  · have hr0 : r ≠ 0 := by
      rintro rfl
      exact (LinearMap.charpoly_monic (Algebra.lmul K A a)).ne_zero (by simpa using hr)
    obtain ⟨p, hp, hpr⟩ := WfDvdMonoid.exists_irreducible_factor hu hr0
    have hpχ : p ∣ (Algebra.lmul K A a).charpoly := hr ▸ Dvd.dvd.mul_left hpr _
    obtain ⟨μ', hμ'⟩ := irreducible_dvd_minpoly_of_dvd_charpoly a hp hpχ
    obtain ⟨r', hr'⟩ := hpr
    exact absurd (h p ⟨μ' * r', by rw [hr, hμ', hr']; ring⟩) hp.not_isUnit

theorem aeval_eq_zero_of_charpoly (a : A) {m : K[X]} (hm : (Algebra.lmul K A a).charpoly = m) :
    aeval a m = 0 := by
  have := Polynomial.aeval_algHom_apply (Algebra.lmul K A) a m
  have h0 : aeval (Algebra.lmul K A a) m = 0 := hm ▸ LinearMap.aeval_self_charpoly _
  rw [h0] at this
  exact (Algebra.lmul_injective (R := K) (by simpa using this.symm))

/-- **`A = K[Z]/(m)`** when `m` is the (squarefree) characteristic polynomial of `a`. -/
noncomputable def presEquivOf (a : A) {m : K[X]} (hm : (Algebra.lmul K A a).charpoly = m)
    (h : Squarefree m) : AdjoinRoot m ≃ₐ[K] A := by
  have hint : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hμ : minpoly K a = m := hm ▸ minpoly_eq_charpoly_of_squarefree a (hm ▸ h)
  have hm0 : m ≠ 0 := h.ne_zero
  have haeval : aeval a m = 0 := aeval_eq_zero_of_charpoly a hm
  let φ := AdjoinRoot.liftAlgHom m (Algebra.ofId K A) a haeval
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    have : aeval a g = 0 := by
      have := AdjoinRoot.liftAlgHom_mk m (Algebra.ofId K A) a haeval g
      exact (this.symm.trans hx : eval₂ (↑(Algebra.ofId K A)) a g = 0)
    exact AdjoinRoot.mk_eq_zero.2 (hμ ▸ minpoly.dvd K a this)
  have hdim : Module.finrank K (AdjoinRoot m) = Module.finrank K A := by
    rw [(AdjoinRoot.powerBasis hm0).finrank, AdjoinRoot.powerBasis_dim,
      ← hm, LinearMap.charpoly_natDegree]
  haveI : FiniteDimensional K (AdjoinRoot m) := (AdjoinRoot.powerBasis hm0).finite
  exact AlgEquiv.ofBijective φ ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := φ.toLinearMap)).1 hinj⟩

theorem presEquivOf_root (a : A) {m : K[X]} (hm : (Algebra.lmul K A a).charpoly = m)
    (h : Squarefree m) : presEquivOf a hm h (AdjoinRoot.root m) = a := by
  simp only [presEquivOf]
  exact AdjoinRoot.liftAlgHom_root m (Algebra.ofId K A) a (aeval_eq_zero_of_charpoly a hm)

theorem isReduced_adjoinRoot {m : K[X]} (h : Squarefree m) : IsReduced (AdjoinRoot m) := by
  refine ⟨fun x ⟨k, hk⟩ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow] at hk
  by_cases hk0 : k = 0
  · subst hk0
    rw [pow_zero, map_one] at hk
    exact eq_zero_of_zero_eq_one hk.symm _
  · exact AdjoinRoot.mk_eq_zero.2 ((h.dvd_pow_iff_dvd hk0).1 (AdjoinRoot.mk_eq_zero.1 hk))

theorem isReduced_of_squarefree_charpoly (a : A) (h : Squarefree (Algebra.lmul K A a).charpoly) :
    IsReduced A :=
  have := isReduced_adjoinRoot h
  isReduced_of_injective (presEquivOf a rfl h).symm.toRingEquiv.toRingHom
    (presEquivOf a rfl h).symm.injective

end VerifiedRisch.R2
