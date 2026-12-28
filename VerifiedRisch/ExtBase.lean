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
def downCode (z : GPoly (GFrac (GPoly α))) : GPoly (GFrac α) :=
  faEval (ebA O w Fc) (z.map (ebCoef O w γ Fc)) (ebZ O w)

/-- An element of `K(t)[Z]/(F)` as an element of `K₂(t)[Z]/(F₂)`. -/
def upCode (z : GPoly (GFrac α)) : GPoly (GFrac (GPoly α)) :=
  z.map fun q ↦ (q.1.map fun a ↦ [a], q.2.map fun a ↦ [a])

/-- The factor over `K₂(t)` that defines the extension: the first factor of `F` that vanishes at the root. -/
def upPoly (O : COps α) (w : GPoly α) (w₂ : GPoly (GPoly α)) (G : GPoly α) (γ : GPoly (GFrac α))
    (fac : GPoly (GFrac (GPoly α)) → List (GPoly (GFrac (GPoly α)))) (Fc : GPoly (GFrac α)) :
    GPoly (GFrac (GPoly α)) :=
  ((fac (upCode Fc)).find? fun q ↦ (ebA O w Fc).isZero (downCode O w γ Fc q)).getD []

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

section MapPoly

variable {α' β : Type*} {A' : COps α'} {B' : COps β} {K' L' E' : Type*} [Field K'] [Differential K'] [Field L']
  [Differential L'] [CommRing E'] (M' : CField α' K' A') (N' : CField β L' B') (h : L' →+* E') (j : K' →+* E')
  (f : α' → β) (hf : ∀ a, h (N'.sem (f a)) = j (M'.sem a))

include hf in
lemma toPoly_map_ring (p : GPoly α') : (GPoly.toPoly N' (p.map f)).map h = (GPoly.toPoly M' p).map j := by
  induction p with
  | nil => simp
  | cons a p ih => simp [GPoly.toPoly_cons, ih, hf]

end MapPoly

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

variable {M₂ : CField (GFrac (GPoly α)) (RatFunc (AL M G)) ((O.algExt G).nmonomial w₂)}
  (hM₁ : ∀ a, M₁.sem a = GFrac.sem M a) (hM₂ : ∀ a, M₂.sem a = GFrac.sem (algM M G) a)

local notation "ι₀" => ebι₀ M w G M₁ Fc γ hγ
local notation "ι" => ebι M w G M₁ Fc γ hγ
local notation "N₁" => algM M₁ Fc

omit hM₁ in
lemma sem_const1 (c : GFrac α) (c' : RatFunc K) (hc : M₁.sem c = c') :
    (N₁).sem [c] = algebraMap (RatFunc K) (AL M₁ Fc) c' := by
  rw [algM_sem]
  simp [GPoly.toPoly_cons, hc]

include hM₁ in
lemma sem_ebConst (a : α) : (N₁).sem [ebConst O a] = algebraMap K (AL M₁ Fc) (M.sem a) := by
  have : M₁.sem (ebConst O a) = algebraMap K (RatFunc K) (M.sem a) := by
    rw [hM₁, ebConst, GFrac.sem]
    simp [GPoly.toPoly_cons, M.sem_one, RatFunc.algebraMap_eq_C]
  rw [sem_const1 w M₁ Fc _ _ this, ← IsScalarTower.algebraMap_apply]

include hM₁ in
lemma sem_ebT : (N₁).sem (ebT O) = ebτ w M₁ Fc := by
  have : M₁.sem (([O.zero, O.one], [O.one]) : GFrac α) = algebraMap K[X] (RatFunc K) X := by
    rw [hM₁, GFrac.sem]
    simp [GPoly.toPoly_cons, M.sem_one, M.sem_zero]
  exact sem_const1 w M₁ Fc _ _ this

include hM₁ in
lemma sem_ebY (p : GPoly α) : (N₁).sem (ebY O w γ Fc p) = ι₀ ((algM M G).sem p) := by
  unfold ebY
  rw [faEval_spec (N₁)]
  have h := toPoly_map_ring M (N₁) (RingHom.id _) (algebraMap K (AL M₁ Fc)) (fun a ↦ [ebConst O a])
    (fun a ↦ sem_ebConst M w M₁ Fc hM₁ a) p
  rw [Polynomial.map_id] at h
  rw [h, algM_sem M G p]
  simp only [ebι₀, AdjoinRoot.lift_mk]
  rw [eval_map]
  rfl

include hM₁ in
lemma sem_ebN (n : GPoly (GPoly α)) : (N₁).sem (ebN O w γ Fc n) =
    ι (algebraMap (AL M G)[X] (RatFunc (AL M G)) (GPoly.toPoly (algM M G) n)) := by
  unfold ebN
  rw [faEval_spec (N₁), sem_ebT M w M₁ Fc hM₁, ebι_poly]
  have h := toPoly_map_ring (algM M G) (N₁) (RingHom.id _) (ebι₀ M w G M₁ Fc γ hγ) (ebY O w γ Fc)
    (fun p ↦ sem_ebY M w G M₁ Fc γ hγ hM₁ p) n
  rw [Polynomial.map_id] at h
  rw [h, eval_map]

include hM₁ in
lemma sem_ebCoef (c : GFrac (GPoly α)) :
    (N₁).sem (ebCoef O w γ Fc c) = ι (GFrac.sem (algM M G) c) := by
  unfold ebCoef GFrac.sem
  rw [(N₁).sem_mul, (N₁).sem_inv, sem_ebN M w G M₁ Fc γ hγ hM₁, sem_ebN M w G M₁ Fc γ hγ hM₁,
    map_div₀, div_eq_mul_inv]

include hM₁ hM₂ in
lemma sem_downCode (z : GPoly (GFrac (GPoly α))) :
    (N₁).sem (downCode O w γ Fc z) =
      (GPoly.toPoly M₂ z).eval₂ ι (AdjoinRoot.root (GPoly.toPoly M₁ Fc)) := by
  unfold downCode
  rw [faEval_spec (N₁)]
  have h := toPoly_map_ring M₂ (N₁) (RingHom.id _) ι (ebCoef O w γ Fc)
    (fun c ↦ by rw [hM₂]; exact sem_ebCoef M w G M₁ Fc γ hγ hM₁ c) z
  rw [Polynomial.map_id] at h
  have hZ : (N₁).sem (ebZ O w) = AdjoinRoot.root (GPoly.toPoly M₁ Fc) := by
    rw [algM_sem]
    simp [ebZ, GPoly.toPoly_cons, M₁.sem_zero, M₁.sem_one, AdjoinRoot.mk_X]
  rw [h, hZ, eval_map]

lemma upCode_eq (z : GPoly (GFrac α)) : upCode z = z.map fun q ↦ (q.1.map fun a ↦ [a], q.2.map fun a ↦ [a]) := rfl

include hM₁ hM₂ in
lemma ebι_sem_up (c : GFrac α) : ι (M₂.sem ((c.1.map fun a ↦ [a], c.2.map fun a ↦ [a]) : GFrac (GPoly α))) =
    algebraMap (RatFunc K) (AL M₁ Fc) (M₁.sem c) := by
  have hf : ∀ (u : GPoly α), GPoly.toPoly (algM M G) (u.map fun a ↦ [a]) =
      (GPoly.toPoly M u).map (algebraMap K (AL M G)) := fun u ↦ by
    have h := toPoly_map_ring M (algM M G) (RingHom.id _) (algebraMap K (AL M G)) (fun a ↦ [a])
      (fun a ↦ by
        rw [algM_sem]
        simp [GPoly.toPoly_cons, AdjoinRoot.mk_C]) u
    rwa [Polynomial.map_id] at h
  rw [hM₂, hM₁, GFrac.sem, GFrac.sem, map_div₀, hf, hf, ebι_map, ebι_map, map_div₀]

include hM₁ hM₂ in
lemma lift_upCode (z : GPoly (GFrac α)) :
    (GPoly.toPoly M₂ (upCode z)).eval₂ ι (AdjoinRoot.root (GPoly.toPoly M₁ Fc)) = (N₁).sem z := by
  have h := toPoly_map_ring M₁ M₂ ι (algebraMap (RatFunc K) (AL M₁ Fc))
    (fun q ↦ (q.1.map fun a ↦ [a], q.2.map fun a ↦ [a]))
    (fun c ↦ ebι_sem_up M w G M₁ Fc γ hγ w₂ hM₁ hM₂ c) z
  rw [upCode_eq, ← eval_map, h, eval_map_algebraMap, AdjoinRoot.aeval_eq, algM_sem]

include hM₁ in
lemma ebι_surj (c : RatFunc K) : ∃ c' : RatFunc (AL M G), ι c' = algebraMap (RatFunc K) (AL M₁ Fc) c := by
  refine ⟨algebraMap (AL M G)[X] (RatFunc (AL M G)) (c.num.map (algebraMap K (AL M G))) /
    algebraMap (AL M G)[X] (RatFunc (AL M G)) (c.denom.map (algebraMap K (AL M G))), ?_⟩
  rw [map_div₀, ebι_map, ebι_map, ← map_div₀]
  congr 1
  exact RatFunc.num_div_denom c

include hM₁ in
lemma ebι_gen (x : AL M₁ Fc) :
    ∃ p : (RatFunc (AL M G))[X], x = p.eval₂ ι (AdjoinRoot.root (GPoly.toPoly M₁ Fc)) := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨p, hp⟩ := hP
    obtain ⟨q, hq⟩ := hQ
    exact ⟨p + q, by rw [map_add, hp, hq, eval₂_add]⟩
  | monomial n c =>
    obtain ⟨c', hc'⟩ := ebι_surj M w G M₁ Fc γ hγ hM₁ c
    refine ⟨monomial n c', ?_⟩
    rw [eval₂_monomial, hc', ← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
      AdjoinRoot.mk_X]
    rfl

include hD₁ hM₁ hM₂ in
theorem ext_core
    (hw₂ : GPoly.toPoly (algM M G) w₂ = (GPoly.toPoly M w).map (algebraMap K (AL M G)))
    (hD₂ : ∀ p : (AL M G)[X], (algebraMap (AL M G)[X] (RatFunc (AL M G)) p)′ =
      algebraMap (AL M G)[X] (RatFunc (AL M G)) (implicitDeriv (GPoly.toPoly (algM M G) w₂) p))
    (hint : ∀ x : AL M₁ Fc, IsIntegral K x → ∃ q : K[X], x = aeval ((algM M₁ Fc).sem γ) q)
    (q : GPoly (GFrac (GPoly α))) [Fact (Irreducible (GPoly.toPoly M₂ q))]
    [Fact (GPoly.toPoly M₂ q).Monic]
    (hz : (GPoly.toPoly M₂ q).eval₂ ι (AdjoinRoot.root (GPoly.toPoly M₁ Fc)) = 0) :
    ∃ e : AL M₁ Fc ≃+* AL M₂ q,
      (∀ x, e x′ = (e x)′) ∧ (∀ z, (algM M₂ q).sem (upCode z) = e ((N₁).sem z)) ∧
      (∀ z, e ((N₁).sem (downCode O w γ Fc z)) = (algM M₂ q).sem z) ∧
      ∀ x : AL M₂ q, IsIntegral (AL M G) x → ∃ c : AL M G,
        x = algebraMap (AL M G)[X] _ (C c) := by
  have hbij := ebLift_bijective ι (GPoly.toPoly M₂ q) _ hz (ebι_gen M w G M₁ Fc γ hγ hM₁)
  let e0 := RingEquiv.ofBijective (ebLift ι (GPoly.toPoly M₂ q) _ hz) hbij
  have he0 : ∀ y, e0 y = ebLift ι (GPoly.toPoly M₂ q) _ hz y := fun y ↦ rfl
  refine ⟨e0.symm, ?_, ?_, ?_, ?_⟩
  · intro x
    have h := ebLift_deriv ι (GPoly.toPoly M₂ q) _ hz
      (ebι_deriv M w G M₁ hD₁ Fc γ hγ w₂ hw₂ hD₂) (e0.symm x)
    apply e0.injective
    rw [e0.apply_symm_apply, he0, h, ← he0, e0.apply_symm_apply]
  · intro z
    apply e0.injective
    rw [e0.apply_symm_apply, he0, algM_sem, ebLift_mk,
      lift_upCode M w G M₁ Fc γ hγ w₂ hM₁ hM₂, algM_sem]
  · intro z
    rw [e0.symm_apply_eq, he0, algM_sem M₂ q z, ebLift_mk, sem_downCode M w G M₁ Fc γ hγ w₂ hM₁ hM₂]
  · intro x hx
    have hc : ∀ c : AL M G, ι (algebraMap (AL M G) (RatFunc (AL M G)) c) = ι₀ c := fun c ↦ by
      rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ebι_poly, eval₂_C]
    have hp : ∀ p : (AL M G)[X], e0 (algebraMap (AL M G)[X] (AL M₂ q) p) =
        p.eval₂ ι₀ (ebτ w M₁ Fc) := fun p ↦ by
      rw [he0, IsScalarTower.algebraMap_apply (AL M G)[X] (RatFunc (AL M G)) (AL M₂ q),
        AdjoinRoot.algebraMap_eq, ← ebι_poly M w G M₁ Fc γ hγ]
      exact AdjoinRoot.lift_of _
    have hq : ∀ c : AL M G, e0 (algebraMap (AL M G) (AL M₂ q) c) = ι₀ c := fun c ↦ by
      have h1 : algebraMap (AL M G) (AL M₂ q) c = algebraMap (AL M G)[X] (AL M₂ q) (C c) := by
        rw [IsScalarTower.algebraMap_apply (AL M G) (AL M G)[X] (AL M₂ q), Polynomial.algebraMap_eq]
      rw [h1, hp, eval₂_C]
    letI : Algebra (AL M G) (AL M₁ Fc) := (ebι₀ M w G M₁ Fc γ hγ).toAlgebra
    haveI : IsScalarTower K (AL M G) (AL M₁ Fc) :=
      IsScalarTower.of_algebraMap_eq fun a ↦ (ebι₀_algebraMap M w G M₁ Fc γ hγ a).symm
    haveI : Module.Finite K (AL M G) :=
      (AdjoinRoot.powerBasis (Fact.out : Irreducible (GPoly.toPoly M G)).ne_zero).finite
    have hxL : IsIntegral (AL M G) (e0 x) := by
      obtain ⟨pp, hpm, hpx⟩ := hx
      refine ⟨pp, hpm, ?_⟩
      have h1 := Polynomial.hom_eval₂ pp (algebraMap (AL M G) (AL M₂ q)) (e0 : AL M₂ q →+* AL M₁ Fc) x
      have hcomp : (e0 : AL M₂ q →+* AL M₁ Fc).comp (algebraMap (AL M G) (AL M₂ q)) = ι₀ :=
        RingHom.ext hq
      rw [hcomp, hpx, map_zero] at h1
      exact h1.symm
    obtain ⟨r, hr⟩ := hint _ (isIntegral_trans _ hxL)
    refine ⟨AdjoinRoot.mk (GPoly.toPoly M G) r, e0.injective ?_⟩
    rw [hp, eval₂_C, hr]
    rw [aeval_def]
    exact (AdjoinRoot.lift_mk ..).symm

include hM₁ hM₂ in
lemma exists_factor {fac : GPoly (GFrac (GPoly α)) → List (GPoly (GFrac (GPoly α)))}
    (hfac : FacCl M₂ fac) :
    ∃ q ∈ fac (upCode Fc), (GPoly.toPoly M₂ q).eval₂ ι (AdjoinRoot.root (GPoly.toPoly M₁ Fc)) = 0 := by
  have hF0 : (GPoly.toPoly M₂ (upCode Fc)).eval₂ ι (AdjoinRoot.root (GPoly.toPoly M₁ Fc)) = 0 := by
    rw [lift_upCode M w G M₁ Fc γ hγ w₂ hM₁ hM₂, algM_sem, AdjoinRoot.mk_self]
  have hne : GPoly.toPoly M₂ (upCode Fc) ≠ 0 := by
    intro h0
    have h := toPoly_map_ring M₁ M₂ ι (algebraMap (RatFunc K) (AL M₁ Fc))
      (fun q ↦ (q.1.map fun a ↦ [a], q.2.map fun a ↦ [a]))
      (fun c ↦ ebι_sem_up M w G M₁ Fc γ hγ w₂ hM₁ hM₂ c) Fc
    rw [← upCode_eq, h0, Polynomial.map_zero] at h
    exact (Fact.out : (GPoly.toPoly M₁ Fc).Monic).ne_zero
      ((Polynomial.map_injective (algebraMap (RatFunc K) (AL M₁ Fc))
        (algebraMap (RatFunc K) (AL M₁ Fc)).injective) (by rw [← h, Polynomial.map_zero]))
  letI : Algebra (RatFunc (AL M G)) (AL M₁ Fc) := (ebι M w G M₁ Fc γ hγ).toAlgebra
  have hint : IsIntegral (RatFunc (AL M G)) (AdjoinRoot.root (GPoly.toPoly M₁ Fc)) :=
    IsAlgebraic.isIntegral ⟨_, hne, by rw [aeval_def]; exact hF0⟩
  obtain ⟨q, hq, hqe⟩ := hfac.complete (upCode Fc) hne (minpoly (RatFunc (AL M G))
    (AdjoinRoot.root (GPoly.toPoly M₁ Fc))) (minpoly.monic hint) (minpoly.irreducible hint)
    (minpoly.dvd _ _ (by rw [aeval_def]; exact hF0))
  refine ⟨q, hq, ?_⟩
  rw [hqe]
  have := minpoly.aeval (RatFunc (AL M G)) (AdjoinRoot.root (GPoly.toPoly M₁ Fc))
  rwa [aeval_def] at this

end Setup

section Final

variable {O : COps α} {K : Type*} [Field K] [Differential K] [CharZero K] (M : CField α K O)

/-- **The extension over `K₂(t)`**, `K₂ = K[y]/(G)` the algebraic closure of `K` in it. -/
theorem upPoly_spec (w : GPoly α) (G : GPoly α) [Fact (Irreducible (GPoly.toPoly M G))]
    [Fact (GPoly.toPoly M G).Monic] (w₂ : GPoly (GPoly α))
    (hw₂ : GPoly.toPoly (algM M G) w₂ = (GPoly.toPoly M w).map (algebraMap K (AL M G))) :
    letI := ratFuncOfDeriv (GPoly.toPoly M w)
    letI := ratFuncOfDeriv (GPoly.toPoly (algM M G) w₂)
    let M₁ := CField.nmonomial M w
    let M₂ := CField.nmonomial (algM M G) w₂
    ∀ (Fc : GPoly (GFrac α)) [Fact (Irreducible (GPoly.toPoly M₁ Fc))] [Fact (GPoly.toPoly M₁ Fc).Monic]
      (γ : GPoly (GFrac α)) (_ : aeval ((algM M₁ Fc).sem γ) (GPoly.toPoly M G) = 0)
      (_ : ∀ x : AL M₁ Fc, IsIntegral K x → ∃ q : K[X], x = aeval ((algM M₁ Fc).sem γ) q)
      {fac : GPoly (GFrac (GPoly α)) → List (GPoly (GFrac (GPoly α)))} (_ : FacCl M₂ fac),
      ∃ (_ : Fact (Irreducible (GPoly.toPoly M₂ (upPoly O w w₂ G γ fac Fc))))
        (_ : Fact (GPoly.toPoly M₂ (upPoly O w w₂ G γ fac Fc)).Monic)
        (e : AL M₁ Fc ≃+* AL M₂ (upPoly O w w₂ G γ fac Fc)),
        (∀ x, e x′ = (e x)′) ∧ (∀ z, (algM M₂ (upPoly O w w₂ G γ fac Fc)).sem (upCode z) = e ((algM M₁ Fc).sem z)) ∧
        (∀ z, e ((algM M₁ Fc).sem (downCode O w γ Fc z)) = (algM M₂ (upPoly O w w₂ G γ fac Fc)).sem z) ∧
        ∀ x : AL M₂ (upPoly O w w₂ G γ fac Fc), IsIntegral (AL M G) x →
          ∃ c : AL M G, x = algebraMap (AL M G)[X] _ (C c) := by
  letI D₁ := ratFuncOfDeriv (GPoly.toPoly M w)
  letI D₂ := ratFuncOfDeriv (GPoly.toPoly (algM M G) w₂)
  intro M₁ M₂ Fc _ _ γ hγ hint fac hfac
  have hD₁ : ∀ p : K[X], (algebraMap K[X] (RatFunc K) p)′ =
      algebraMap K[X] (RatFunc K) (implicitDeriv (GPoly.toPoly M w) p) :=
    fun p ↦ ratFuncOfDeriv_algebraMap _ p
  have hD₂ : ∀ p : (AL M G)[X], (algebraMap (AL M G)[X] (RatFunc (AL M G)) p)′ =
      algebraMap (AL M G)[X] (RatFunc (AL M G)) (implicitDeriv (GPoly.toPoly (algM M G) w₂) p) :=
    fun p ↦ ratFuncOfDeriv_algebraMap _ p
  obtain ⟨q, hq, hz⟩ := exists_factor (M₂ := M₂) M w G M₁ Fc γ hγ w₂ (fun _ ↦ rfl) (fun _ ↦ rfl) hfac
  have hex : ∃ x ∈ fac (upCode Fc), (ebA O w Fc).isZero (downCode O w γ Fc x) = true :=
    ⟨q, hq, ((algM M₁ Fc).isZero_iff _).2 (by
      rw [sem_downCode (M₂ := M₂) M w G M₁ Fc γ hγ w₂ (fun _ ↦ rfl) (fun _ ↦ rfl)]; exact hz)⟩
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
  have hmem := List.mem_of_find?_eq_some hq'
  have hpred := List.find?_some hq'
  have hup : upPoly O w w₂ G γ fac Fc = q' := by
    unfold upPoly; rw [hq']; rfl
  have hz' : (GPoly.toPoly M₂ q').eval₂ (ebι M w G M₁ Fc γ hγ)
      (AdjoinRoot.root (GPoly.toPoly M₁ Fc)) = 0 := by
    rw [← sem_downCode (M₂ := M₂) M w G M₁ Fc γ hγ w₂ (fun _ ↦ rfl) (fun _ ↦ rfl)]
    exact ((algM M₁ Fc).isZero_iff _).1 hpred
  rw [hup]
  haveI : Fact (Irreducible (GPoly.toPoly M₂ q')) := ⟨hfac.irr _ _ hmem⟩
  haveI : Fact (GPoly.toPoly M₂ q').Monic := ⟨hfac.monic _ _ hmem⟩
  exact ⟨inferInstance, inferInstance, ext_core (M₂ := M₂) M w G M₁ hD₁ Fc γ hγ w₂ (fun _ ↦ rfl) (fun _ ↦ rfl)
    hw₂ hD₂ hint q' hz'⟩

end Final

end VerifiedRisch
