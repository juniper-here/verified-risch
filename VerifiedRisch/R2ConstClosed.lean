import VerifiedRisch.R2AbsIrrK

/-!
# The constants stay algebraically closed over an algebraic extension (Piece 4)

`constClosed_map`: if `K` is algebraically closed in `K(t)[Y]/(p)`, then every algebraic extension
`K₁` of `K` is algebraically closed in `K₁(t)[Y]/(p)`.
-/

open Polynomial IntermediateField Module
open scoped nonZeroDivisors

namespace VerifiedRisch

section Aux

variable {K : Type*} [Field K]

/-- An element of `K(t)` integral over `K` is a constant. -/
lemma ratFunc_integral_const {w : RatFunc K} (hw : IsIntegral K w) :
    w ∈ Set.range (algebraMap K (RatFunc K)) := by
  have h1 : IsIntegral K[X] w := hw.tower_top
  obtain ⟨q, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := K[X]) (K := RatFunc K)).mp h1
  have hq : IsAlgebraic K q :=
    (isAlgebraic_algebraMap_iff (IsFractionRing.injective K[X] (RatFunc K))).mp hw.isAlgebraic
  have hdeg : q.natDegree = 0 := by
    by_contra h
    have hq0 : q ≠ 0 := fun h0 ↦ h (by simp [h0])
    exact (Polynomial.transcendental q h (by simpa using hq0)) hq
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  exact ⟨q.coeff 0, by simp [IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]⟩

end Aux

namespace R2

theorem constClosed_map {K K₁ : Type*} [Field K] [Field K₁] [CharZero K] [Algebra K K₁]
    [Algebra.IsAlgebraic K K₁] {p : (RatFunc K)[X]} (hm : p.Monic) (hp : Irreducible p)
    (hc : ∀ x : AdjoinRoot p, IsIntegral K x → x ∈ Set.range (algebraMap K (AdjoinRoot p))) :
    ∀ x : AdjoinRoot (p.map (ratMap K K₁)), IsIntegral K₁ x →
      x ∈ Set.range (algebraMap K₁ (AdjoinRoot (p.map (ratMap K K₁)))) := by
  classical
  have hp₁ : Irreducible (p.map (ratMap K K₁)) := irreducible_map_ratFunc K K₁ hm hp hc
  have : Fact (Irreducible (p.map (ratMap K K₁))) := ⟨hp₁⟩
  intro x hx
  -- the constants `K₂ = K₁(x)`
  let K₂ : IntermediateField K₁ (AdjoinRoot (p.map (ratMap K K₁))) := K₁⟮x⟯
  let : Algebra K K₂ := ((algebraMap K₁ K₂).comp (algebraMap K K₁)).toAlgebra
  have : IsScalarTower K K₁ K₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K₁ K₂ := IntermediateField.adjoin.finiteDimensional hx
  have : Algebra.IsAlgebraic K K₂ := Algebra.IsAlgebraic.trans K K₁ K₂
  have hp₂ : Irreducible (p.map (ratMap K K₂)) := irreducible_map_ratFunc K K₂ hm hp hc
  -- `t` is transcendental over `K₂`
  let τ : AdjoinRoot (p.map (ratMap K K₁)) := algebraMap (RatFunc K₁) _ (algebraMap K₁[X] (RatFunc K₁) Polynomial.X)
  have hτ₁ : Transcendental K₁ τ := by
    have h0 : Transcendental K₁ (algebraMap K₁[X] (RatFunc K₁) Polynomial.X) := by
      exact (transcendental_algebraMap_iff (R := K₁) (S := K₁[X]) (A := RatFunc K₁)
        (a := Polynomial.X) (IsFractionRing.injective K₁[X] (RatFunc K₁))).mpr
        (Polynomial.transcendental_X K₁)
    exact (transcendental_algebraMap_iff (R := K₁) (S := RatFunc K₁) (a := _)
      (RingHom.injective _)).mpr h0
  have hτ₂ : Transcendental K₂ τ := fun h ↦ hτ₁ (h.restrictScalars K₁)
  -- `K₂(t) → A`
  let g : K₂[X] →+* AdjoinRoot (p.map (ratMap K K₁)) := Polynomial.eval₂RingHom (algebraMap K₂ _) τ
  have hg : Function.Injective g := transcendental_iff_injective.mp hτ₂
  have hg' : K₂[X]⁰ ≤ (AdjoinRoot (p.map (ratMap K K₁)))⁰.comap g := fun q hq ↦ by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hq
    exact fun h ↦ hq (hg (by rw [h, map_zero]))
  let ψ : RatFunc K₂ →+* AdjoinRoot (p.map (ratMap K K₁)) := RatFunc.liftRingHom g hg'
  have hψpoly : ∀ q : K₂[X], ψ (algebraMap K₂[X] (RatFunc K₂) q) = g q :=
    fun q ↦ RatFunc.liftRingHom_algebraMap g hg' q
  have hψ₁ : ψ.comp (ratMap K₁ K₂) =
      algebraMap (RatFunc K₁) (AdjoinRoot (p.map (ratMap K K₁))) := by
    refine IsLocalization.ringHom_ext K₁[X]⁰ (Polynomial.ringHom_ext (fun a ↦ ?_) ?_)
    · simp only [RingHom.comp_apply]
      rw [ratMap_poly, hψpoly]
      simp [g, ← IsScalarTower.algebraMap_apply K₁ K₂,
        IsScalarTower.algebraMap_apply K₁ (RatFunc K₁) (AdjoinRoot (p.map (ratMap K K₁)))]
      congr 2
    · simp only [RingHom.comp_apply]
      rw [ratMap_poly, hψpoly]
      simp [g, τ]
  have hcomp : (ratMap K₁ K₂).comp (ratMap K K₁) = ratMap K K₂ :=
    IsLocalization.ringHom_ext K[X]⁰ (RingHom.ext fun q ↦ by
      simp only [RingHom.comp_apply]
      rw [ratMap_poly, ratMap_poly, ratMap_poly, Polynomial.map_map]
      rfl)
  let _ : Algebra (RatFunc K₁) (RatFunc K₂) := (ratMap K₁ K₂).toAlgebra
  let _ : Algebra (RatFunc K₂) (AdjoinRoot (p.map (ratMap K K₁))) := ψ.toAlgebra
  have : IsScalarTower (RatFunc K₁) (RatFunc K₂) (AdjoinRoot (p.map (ratMap K K₁))) :=
    IsScalarTower.of_algebraMap_eq fun f ↦ (RingHom.congr_fun hψ₁ f).symm
  have hρ : aeval (AdjoinRoot.root (p.map (ratMap K K₁))) (p.map (ratMap K K₂)) = 0 := by
    rw [aeval_def, show algebraMap (RatFunc K₂) (AdjoinRoot (p.map (ratMap K K₁))) = ψ from rfl,
      eval₂_map, ← hcomp, ← RingHom.comp_assoc, hψ₁, ← eval₂_map]
    exact AdjoinRoot.eval₂_root _
  -- degrees
  have hd₁ : finrank (RatFunc K₁) (AdjoinRoot (p.map (ratMap K K₁))) = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hp₁.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      Polynomial.natDegree_map]
  have : FiniteDimensional (RatFunc K₁) (AdjoinRoot (p.map (ratMap K K₁))) :=
    (AdjoinRoot.powerBasis hp₁.ne_zero).finite
  have : Fact (Irreducible (p.map (ratMap K K₂))) := ⟨hp₂⟩
  let e := AdjoinRoot.liftAlgHom (p.map (ratMap K K₂))
    (Algebra.ofId (RatFunc K₂) (AdjoinRoot (p.map (ratMap K K₁))))
    (AdjoinRoot.root (p.map (ratMap K K₁))) (by simpa [aeval_def] using hρ)
  have : FiniteDimensional (RatFunc K₂) (AdjoinRoot (p.map (ratMap K K₁))) :=
    Module.Finite.of_restrictScalars_finite (RatFunc K₁) (RatFunc K₂) _
  have hd₂ : p.natDegree ≤ finrank (RatFunc K₂) (AdjoinRoot (p.map (ratMap K K₁))) := by
    have h := LinearMap.finrank_le_finrank_of_injective (f := e.toLinearMap)
      e.toRingHom.injective
    rwa [(AdjoinRoot.powerBasis hp₂.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      Polynomial.natDegree_map] at h
  have hmul := Module.finrank_mul_finrank (RatFunc K₁) (RatFunc K₂)
    (AdjoinRoot (p.map (ratMap K K₁)))
  have hpos : 0 < p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hp)
  have hone : finrank (RatFunc K₁) (RatFunc K₂) = 1 := by
    rw [hd₁] at hmul
    generalize finrank (RatFunc K₁) (RatFunc K₂) = f at hmul ⊢
    generalize finrank (RatFunc K₂) (AdjoinRoot (p.map (ratMap K K₁))) = g at hmul hd₂
    rcases f with _ | _ | f
    · omega
    · rfl
    · nlinarith
  -- so `F₁ = F₂` and `x ∈ K₂ ⊆ F₂` comes from `F₁`
  have hbij : Function.Bijective (algebraMap (RatFunc K₁) (RatFunc K₂)) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hone
  have hxK : x ∈ K₂ := IntermediateField.mem_adjoin_simple_self K₁ x
  obtain ⟨f, hf⟩ := hbij.2 (algebraMap K₂ (RatFunc K₂) ⟨x, hxK⟩)
  have hψK : ψ (algebraMap K₂ (RatFunc K₂) ⟨x, hxK⟩) = x := by
    rw [IsScalarTower.algebraMap_apply K₂ K₂[X] (RatFunc K₂), hψpoly]
    simp [g]
  have hxf : algebraMap (RatFunc K₁) (AdjoinRoot (p.map (ratMap K K₁))) f = x := by
    rw [← hψK, ← hf, ← hψ₁]
    rfl
  have hfi : IsIntegral K₁ f := by
    refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom K₁ (RatFunc K₁)
      (AdjoinRoot (p.map (ratMap K K₁)))) (RingHom.injective _)).mp ?_
    show IsIntegral K₁ (algebraMap (RatFunc K₁) (AdjoinRoot (p.map (ratMap K K₁))) f)
    rw [hxf]; exact hx
  obtain ⟨a, ha⟩ := ratFunc_integral_const hfi
  exact ⟨a, by rw [← hxf, ← ha]; exact (IsScalarTower.algebraMap_apply K₁ (RatFunc K₁) _ a).symm⟩

end R2

end VerifiedRisch
