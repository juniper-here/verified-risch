import VerifiedRisch.R2ConstExt

/-!
# The curve as a field

`CurveField M k fs = K(t)[Y]/(Yᵏ⁺¹ + Σ fsⱼ Yʲ)`, for an irreducible polynomial, is a model of the
curve that the integrator works on: it has the unique derivation that extends the one of `K(t)`, and
meets every hypothesis on the curve (`curveField_setup`, `curveField_span`, `curveField_deriv`).

* `decideCurve_spec`: `decideL` on this model.
* `decideCurve_constExt`: the same with the logarithms over larger constants. The curve has to stay
  irreducible over them. `curveMap` embeds the small curve in the large one.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Model

variable {α K : Type*} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  (k : ℕ) (fs : Row α)

/-- The field `K(t)[Y]/(Yᵏ⁺¹ + Σ fsⱼ Yʲ)`. -/
abbrev CurveField := AdjoinRoot (curvePolyF M (RatFunc K) k fs)

/-- The generator `θ`. -/
noncomputable abbrev curveRoot : CurveField M k fs := AdjoinRoot.root _

variable [Fact (Irreducible (curvePolyF M (RatFunc K) k fs))]

instance : FiniteDimensional (RatFunc K) (CurveField M k fs) :=
  (AdjoinRoot.powerBasis (curvePolyF_monic M (RatFunc K) fs).ne_zero).finite

instance : FaithfulSMul K[X] (CurveField M k fs) := by
  refine (faithfulSMul_iff_algebraMap_injective _ _).2 ?_
  rw [IsScalarTower.algebraMap_eq K[X] (RatFunc K) (CurveField M k fs)]
  exact (algebraMap (RatFunc K) (CurveField M k fs)).injective.comp
    (RatFunc.algebraMap_injective K)

/-- The powers of `θ` are a basis over `K(t)`. -/
lemma curveField_span : ⊤ ≤ Submodule.span (RatFunc K)
    (Set.range fun i : Fin (k + 1) ↦ (curveRoot M k fs) ^ (i : ℕ)) := by
  have hne := (curvePolyF_monic M (RatFunc K) (k := k) fs).ne_zero
  have h := (AdjoinRoot.powerBasis hne).basis.span_eq
  rw [← h, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hi : (i : ℕ) < k + 1 := i.2.trans_eq
    ((AdjoinRoot.powerBasis_dim hne).trans (curvePolyF_natDegree M (RatFunc K) fs))
  rw [PowerBasis.coe_basis]
  exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- The model meets the hypotheses on the curve. -/
theorem curveField_setup (hfs : rsem M fs ∈ supp (k + 1)) :
    Setup M (curveRoot M k fs) k fs where
  hfs := hfs
  hθ := by
    have h : aeval (curveRoot M k fs) (curvePolyF M (RatFunc K) k fs) = 0 := by
      rw [aeval_def]; exact AdjoinRoot.eval₂_root _
    simp only [curvePolyF, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C, alg_tower] at h
    exact eq_neg_of_add_eq_zero_left h
  hli := by
    rw [LinearIndependent.iff_fractionRing K[X] (RatFunc K)]
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (curveField_span M k fs) ?_
    rw [Fintype.card_fin, (AdjoinRoot.powerBasis
      (curvePolyF_monic M (RatFunc K) (k := k) fs).ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      curvePolyF_natDegree]

end Model

/-- The derivation of the curve over the level `K(t)`, `t = log u` or `t = exp u`. -/
@[instance_reducible]
noncomputable def curveDiff (T : XLevel) (exp : Bool) (u : T.α) (k : ℕ) (fs : Row T.α)
    [Fact (Irreducible (curvePolyF T.R.M (RatFunc T.K) k fs))] :
    Differential (CurveField T.R.M k fs) :=
  letI := ratFuncOfDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u)))
  differentialFiniteDimensional (RatFunc T.K) (CurveField T.R.M k fs)

lemma curveDiff_algebra (T : XLevel) (exp : Bool) (u : T.α) (k : ℕ) (fs : Row T.α)
    [Fact (Irreducible (curvePolyF T.R.M (RatFunc T.K) k fs))] :
    letI := ratFuncOfDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u)))
    letI := curveDiff T exp u k fs
    DifferentialAlgebra (RatFunc T.K) (CurveField T.R.M k fs) :=
  letI := ratFuncOfDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u)))
  differentialAlgebraFiniteDimensional

/-- The derivation on polynomials in `t`. -/
lemma curveField_deriv (T : XLevel) (exp : Bool) (u : T.α) (k : ℕ) (fs : Row T.α)
    [Fact (Irreducible (curvePolyF T.R.M (RatFunc T.K) k fs))] (p : T.K[X]) :
    letI := curveDiff T exp u k fs
    (algebraMap T.K[X] (CurveField T.R.M k fs) p)′ = algebraMap T.K[X] (CurveField T.R.M k fs)
      (implicitDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u))) p) := by
  let _ := ratFuncOfDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u)))
  let _ := curveDiff T exp u k fs
  have := curveDiff_algebra T exp u k fs
  rw [IsScalarTower.algebraMap_apply T.K[X] (RatFunc T.K), deriv_algebraMap,
    ratFuncOfDeriv_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- **`decideL` on the curve as a field.** -/
theorem decideCurve_spec (T : XLevel) (exp : Bool) (u : T.α) (hu : exp = false → T.R.M.sem u ≠ 0)
    (hconst : NoNewConst (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u))))
    (k : ℕ) (fs : Row T.α) (hfs : rsem T.R.M fs ∈ supp (k + 1))
    [Fact (Irreducible (curvePolyF T.R.M (RatFunc T.K) k fs))]
    (hcl : ∀ x : CurveField T.R.M k fs, IsIntegral T.K x →
      ∃ c : T.K, x = algebraMap T.K[X] (CurveField T.R.M k fs) (C c))
    (f : El T.α) (hf : ElOk T.R.M k f) (us : List (El T.α)) :
    letI := curveDiff T exp u k fs
    Covers T.R.M (curveRoot T.R.M k fs) k (poleDen T.P.O exp f) us →
    IntSpec (esem T.R.M (curveRoot T.R.M k fs) k) (elPolyL T.R.M (curveRoot T.R.M k fs) k)
      (esem T.R.M (curveRoot T.R.M k fs) k f)
      (decideL (k + 1) fs T.P (T.orc exp (ktEta T.P.O exp u)) exp u us f) := by
  let _ := curveDiff T exp u k fs
  exact fun hcover ↦ decideL_spec T exp u hu hconst (curveField_setup T.R.M k fs hfs)
    (curveField_span T.R.M k fs) (curveField_deriv T exp u k fs) hcl f hf hcover

/-! ### The curve over larger constants -/

section Extend

variable (T T₁ : XLevel) (σ : LevelMap T.toLevel T₁.toLevel) (hσ : σ.hom.IsIntegral)
  (exp : Bool) (u : T.α) (hu : exp = false → T.R.M.sem u ≠ 0)
  (hconst : NoNewConst (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u))))
  (k : ℕ) (fs : Row T.α)

/-- `K(t) → K₁(t)`. -/
noncomputable abbrev nextHom : RatFunc T.K →+* RatFunc T₁.K := (σ.lift hσ exp u hu hconst).hom

lemma nextHom_poly (p : T.K[X]) : nextHom T T₁ σ hσ exp u hu hconst (algebraMap _ _ p) =
    algebraMap T₁.K[X] (RatFunc T₁.K) (p.map σ.hom) := by
  have h : (nextHom T T₁ σ hσ exp u hu hconst).comp (algebraMap T.K[X] (RatFunc T.K)) =
      (algebraMap T₁.K[X] (RatFunc T₁.K)).comp (mapRingHom σ.hom) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · change nextHom T T₁ σ hσ exp u hu hconst (algebraMap _ _ (C a)) =
        algebraMap _ _ ((C a).map σ.hom)
      rw [map_C, RatFunc.algebraMap_C, RatFunc.algebraMap_C]
      exact σ.lift_coe hσ exp u hu hconst a
    · change nextHom T T₁ σ hσ exp u hu hconst (algebraMap _ _ X) = algebraMap _ _ (X.map σ.hom)
      rw [map_X, RatFunc.algebraMap_X, RatFunc.algebraMap_X]
      exact σ.lift_t hσ exp u hu hconst
  exact congrArg (fun g : T.K[X] →+* RatFunc T₁.K ↦ g p) h

/-- The polynomial of the curve, its coefficients mapped. -/
lemma curvePolyF_map : (curvePolyF T.R.M (RatFunc T.K) k fs).map
      (nextHom T T₁ σ hσ exp u hu hconst) =
    curvePolyF T₁.R.M (RatFunc T₁.K) k (fs.map (List.map σ.code)) := by
  simp only [curvePolyF, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
    Polynomial.map_mul, map_C, nextHom_poly,
    rsem_mapCode T.R.M T₁.R.M σ.hom σ.code σ.sem_code]

/-- **The small curve in the large one.** -/
noncomputable def curveMap : CurveField T.R.M k fs →+*
    CurveField T₁.R.M k (fs.map (List.map σ.code)) :=
  AdjoinRoot.map (nextHom T T₁ σ hσ exp u hu hconst) _ _
    (curvePolyF_map T T₁ σ hσ exp u hu hconst k fs).symm.dvd

lemma curveMap_root : curveMap T T₁ σ hσ exp u hu hconst k fs (curveRoot T.R.M k fs) =
    curveRoot T₁.R.M k (fs.map (List.map σ.code)) := AdjoinRoot.map_root ..

lemma curveMap_coe (a : RatFunc T.K) :
    curveMap T T₁ σ hσ exp u hu hconst k fs (algebraMap _ _ a) =
      algebraMap (RatFunc T₁.K) _ (nextHom T T₁ σ hσ exp u hu hconst a) := AdjoinRoot.map_of ..

lemma curveMap_poly (p : T.K[X]) :
    curveMap T T₁ σ hσ exp u hu hconst k fs (algebraMap _ _ p) =
      algebraMap T₁.K[X] _ (p.map σ.hom) := by
  rw [IsScalarTower.algebraMap_apply T.K[X] (RatFunc T.K), curveMap_coe, nextHom_poly,
    ← IsScalarTower.algebraMap_apply]

variable [Fact (Irreducible (curvePolyF T.R.M (RatFunc T.K) k fs))]
  [Fact (Irreducible (curvePolyF T₁.R.M (RatFunc T₁.K) k (fs.map (List.map σ.code))))]

/-- The embedding commutes with the derivations. -/
lemma curveMap_deriv (z : CurveField T.R.M k fs) :
    letI := curveDiff T exp u k fs
    letI := curveDiff T₁ exp (σ.code u) k (fs.map (List.map σ.code))
    (curveMap T T₁ σ hσ exp u hu hconst k fs z)′ = curveMap T T₁ σ hσ exp u hu hconst k fs z′ := by
  let _ := ratFuncOfDeriv (GPoly.toPoly T.R.M (ktW T.P.O exp (ktEta T.P.O exp u)))
  let _ := ratFuncOfDeriv (GPoly.toPoly T₁.R.M (ktW T₁.P.O exp (ktEta T₁.P.O exp (σ.code u))))
  let _ := curveDiff T exp u k fs
  let _ := curveDiff T₁ exp (σ.code u) k (fs.map (List.map σ.code))
  have := curveDiff_algebra T exp u k fs
  have := curveDiff_algebra T₁ exp (σ.code u) k (fs.map (List.map σ.code))
  let _ : Algebra (RatFunc T.K) (CurveField T₁.R.M k (fs.map (List.map σ.code))) :=
    ((algebraMap (RatFunc T₁.K) _).comp (nextHom T T₁ σ hσ exp u hu hconst)).toAlgebra
  have : DifferentialAlgebra (RatFunc T.K) (CurveField T₁.R.M k (fs.map (List.map σ.code))) :=
    ⟨fun a ↦ by
      change (algebraMap (RatFunc T₁.K) _ (nextHom T T₁ σ hσ exp u hu hconst a))′ =
        algebraMap (RatFunc T₁.K) _ (nextHom T T₁ σ hσ exp u hu hconst a′)
      rw [deriv_algebraMap]
      exact congrArg _ ((σ.lift hσ exp u hu hconst).deriv a)⟩
  let jA : CurveField T.R.M k fs →ₐ[RatFunc T.K]
      CurveField T₁.R.M k (fs.map (List.map σ.code)) :=
    { curveMap T T₁ σ hσ exp u hu hconst k fs with
      commutes' := curveMap_coe T T₁ σ hσ exp u hu hconst k fs }
  exact (_root_.Differential.algHom_deriv jA jA.toRingHom.injective z
    (Algebra.IsSeparable.isSeparable _ z)).symm

/-- The large curve is generated by the small one and constants. -/
lemma curveMap_gen (hgen : ∀ z : T₁.K, z ∈ Subfield.closure (Set.range σ.hom ∪ {c | c′ = 0}))
    (z : CurveField T₁.R.M k (fs.map (List.map σ.code))) :
    letI := curveDiff T₁ exp (σ.code u) k (fs.map (List.map σ.code))
    z ∈ Subfield.closure (Set.range (curveMap T T₁ σ hσ exp u hu hconst k fs) ∪ {c | c′ = 0}) := by
  let _ := curveDiff T₁ exp (σ.code u) k (fs.map (List.map σ.code))
  set j := curveMap T T₁ σ hσ exp u hu hconst k fs with hj
  set A := Subfield.closure (Set.range j ∪ {c | c′ = 0}) with hA
  have hjA : ∀ y, j y ∈ A := fun y ↦ Subfield.subset_closure (Or.inl ⟨y, rfl⟩)
  have hK : ∀ c : T₁.K, algebraMap T₁.K[X] (CurveField T₁.R.M k (fs.map (List.map σ.code))) (C c)
      ∈ A := by
    have hle : Subfield.closure (Set.range σ.hom ∪ {c : T₁.K | c′ = 0}) ≤
        A.comap ((algebraMap T₁.K[X] (CurveField T₁.R.M k (fs.map (List.map σ.code)))).comp C) := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | hc)
      · change algebraMap T₁.K[X] _ (C (σ.hom a)) ∈ A
        rw [← Polynomial.map_C, ← curveMap_poly T T₁ σ hσ exp u hu hconst k fs]
        exact hjA _
      · refine Subfield.subset_closure (Or.inr ?_)
        change (algebraMap T₁.K[X] _ (C _))′ = 0
        rw [curveField_deriv, implicitDeriv_C, show _ = (0 : T₁.K) from hc, C_0, map_zero]
    exact fun c ↦ hle (hgen c)
  have hP : ∀ p : T₁.K[X],
      algebraMap T₁.K[X] (CurveField T₁.R.M k (fs.map (List.map σ.code))) p ∈ A := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      refine mul_mem (hK c) (pow_mem ?_ n)
      have := hjA (algebraMap T.K[X] _ X)
      rwa [hj, curveMap_poly, map_X] at this
  have hF : ∀ a : RatFunc T₁.K,
      algebraMap (RatFunc T₁.K) (CurveField T₁.R.M k (fs.map (List.map σ.code))) a ∈ A := fun a ↦ by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := T₁.K[X]) a
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact div_mem (hP p) (hP q)
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def]
    refine mul_mem (hF _) (pow_mem ?_ i)
    have := hjA (curveRoot T.R.M k fs)
    rwa [hj, curveMap_root] at this

/-- **`decideL` with the logarithms over larger constants.** `T₁` is the tower over them. The
answer is about the integrand on the small curve: an antiderivative in the large one, or a proof
that there is no elementary integral at all. -/
theorem decideCurve_constExt (hfs : rsem T.R.M fs ∈ supp (k + 1))
    (hgen : ∀ z : T₁.K, z ∈ Subfield.closure (Set.range σ.hom ∪ {c | c′ = 0}))
    (hcl : ∀ x : CurveField T₁.R.M k (fs.map (List.map σ.code)), IsIntegral T₁.K x →
      ∃ c : T₁.K, x = algebraMap T₁.K[X] _ (C c))
    (f : El T.α) (hf : ElOk T.R.M k f) (us : List (El T₁.α)) :
    letI := curveDiff T exp u k fs
    letI := curveDiff T₁ exp (σ.code u) k (fs.map (List.map σ.code))
    Covers T₁.R.M (curveRoot T₁.R.M k (fs.map (List.map σ.code))) k
      (poleDen T₁.P.O exp (elMap σ.code f)) us →
    match decideL (k + 1) (fs.map (List.map σ.code)) T₁.P
      (T₁.orc exp (ktEta T₁.P.O exp (σ.code u))) exp (σ.code u) us (elMap σ.code f) with
    | .elem g logs => Holds (curveMap T T₁ σ hσ exp u hu hconst k fs
          (esem T.R.M (curveRoot T.R.M k fs) k f))
        (esem T₁.R.M (curveRoot T₁.R.M k (fs.map (List.map σ.code))) k g)
        (logs.map fun l ↦ ⟨elPolyL T₁.R.M (curveRoot T₁.R.M k (fs.map (List.map σ.code))) k l.R,
          elPolyL T₁.R.M (curveRoot T₁.R.M k (fs.map (List.map σ.code))) k l.C,
          elPolyL T₁.R.M (curveRoot T₁.R.M k (fs.map (List.map σ.code))) k l.S⟩)
    | .nonElem => ¬ HasElementaryIntegral (esem T.R.M (curveRoot T.R.M k fs) k f) := by
  let _ := curveDiff T exp u k fs
  let _ := curveDiff T₁ exp (σ.code u) k (fs.map (List.map σ.code))
  intro hcover
  have hfs₁ : rsem T₁.R.M (fs.map (List.map σ.code)) ∈ supp (k + 1) := fun i hi ↦ by
    rw [rsem_mapCode T.R.M T₁.R.M σ.hom σ.code σ.sem_code, hfs i hi, Polynomial.map_zero]
  have _ : CharZero (CurveField T.R.M k fs) :=
    charZero_of_injective_algebraMap (algebraMap (RatFunc T.K) _).injective
  have hr := curveMap_root T T₁ σ hσ exp u hu hconst k fs
  have h := decideL_constExt T T₁ σ (curveMap T T₁ σ hσ exp u hu hconst k fs)
    (curveMap_deriv T T₁ σ hσ exp u hu hconst k fs)
    (curveMap_poly T T₁ σ hσ exp u hu hconst k fs)
    (curveMap_gen T T₁ σ hσ exp u hu hconst k fs hgen) exp (σ.code u) (σ.sem_code_ne exp u hu)
    (σ.noNewConst hσ exp u hconst) (θ := curveRoot T.R.M k fs) (k := k) (fs := fs)
    (by rw [hr]; exact curveField_setup T₁.R.M k _ hfs₁)
    (by rw [hr]; exact curveField_span T₁.R.M k _)
    (curveField_deriv T₁ exp (σ.code u) k _) hcl f hf (us := us) (by rw [hr]; exact hcover)
  rw [hr] at h
  exact h

end Extend

end VerifiedRisch.R2
