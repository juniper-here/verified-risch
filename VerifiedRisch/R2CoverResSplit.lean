import VerifiedRisch.R2CoverSplit

/-!
# Residue fields of `L(γ)` without new constants, from the splitting of the residue constants

Let `Q` be a place of `L(γ)` over `e` or infinity, `E = K'[Y]/(m)` its residue field (`K' = K(γ)`), and `P` the place of
`L` below it, with residue field `κ = K[Y]/(m₀)`. Then `E` is spanned by `σ(κ)` and the powers of `γ`, `σ : κ → E` the
induced map (`noNew_of_span`): an element of the integral closure over `K'[t]` is, times the discriminant `δ ∈ K` of
`1, γ, …, γᵈ⁻¹`, a polynomial in `γ` over the integral closure over `K[t]` (`exists_dec`). A constant of `E` is then
`Σ fᵢ γⁱ` with `fᵢ ∈ σ(κ)` constants, and the constants of `κ` are combinations of the solutions that `X.sol` lists, whose
images are roots of `cstPoly`: when `cstPoly` splits over `K'`, they lie in `K'`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch.R2

open GPoly Ech

section Span

variable {K K' E κ : Type*} [Field K] [Field K'] [Field E] [Field κ] [Differential K] [CharZero K]
  [Algebra K K'] [Algebra K E] [Algebra K' E] [IsScalarTower K K' E] [Differential E] [DifferentialAlgebra K E]
  [Algebra K κ] [Differential κ] [DifferentialAlgebra K κ] [Algebra.IsAlgebraic K κ]

/-- **A field spanned by a differential subfield and a constant adds no constants** beyond those of the subfield and `K'`.
`σ : κ → E` over `K`, the constants of `σ(κ)` in `K'`, `c ∈ K'` a constant algebraic over `K`, and `E` spanned by the
`σ(f) cˡ`: every constant of `E` lies in `K'`. -/
theorem noNew_of_span (σ : κ →ₐ[K] E) (hcst : ∀ a : κ, a′ = 0 → σ a ∈ Set.range (algebraMap K' E))
    {c : E} (hc : c ∈ Set.range (algebraMap K' E)) (hc' : c′ = 0) (hcint : IsIntegral K c)
    (hspan : ∀ z : E, ∃ (N : ℕ) (f : ℕ → κ), z = ∑ l ∈ Finset.range N, σ (f l) * c ^ l)
    (z : E) (hz : z′ = 0) : z ∈ Set.range (algebraMap K' E) := by
  classical
  have hσ : ∀ x, σ (x′) = (σ x)′ := fun x ↦
    Differential.algHom_deriv σ σ.toRingHom.injective x (Algebra.IsSeparable.isSeparable K x)
  set F := σ.fieldRange
  set A := (algebraMap K' E).fieldRange
  have hcA : c ∈ A := hc
  have hFint : IsIntegral F c := hcint.tower_top
  set D := (minpoly F c).natDegree
  obtain ⟨N, f, rfl⟩ := hspan z
  -- reduce modulo the minimal polynomial of `c` over `σ(κ)`
  set q : F[X] := ∑ l ∈ Finset.range N, C (⟨σ (f l), f l, rfl⟩ : F) * X ^ l
  have hq : aeval c q = ∑ l ∈ Finset.range N, σ (f l) * c ^ l := by
    simp [q, map_sum]
  set r := q %ₘ minpoly F c
  have hr : aeval c r = aeval c q := aeval_modByMonic_eq_self_of_root (minpoly.aeval F c)
  have hrd : r.natDegree < D := by
    by_cases h0 : r = 0
    · rw [h0, natDegree_zero]; exact minpoly.natDegree_pos hFint
    · exact natDegree_modByMonic_lt _ (minpoly.monic hFint) (minpoly.ne_one F c)
  have hrsum : aeval c r = ∑ i : Fin D, (r.coeff i : E) * c ^ (i : ℕ) := by
    rw [aeval_eq_sum_range' (n := D) hrd, ← Fin.sum_univ_eq_sum_range (fun i ↦ r.coeff i • c ^ i)]
    simp [Algebra.smul_def]
  -- the coefficients are constants
  choose w hw using fun i : Fin D ↦ (r.coeff i).2
  have hw' : ∀ i, σ (w i) = (r.coeff i : E) := fun i ↦ hw i
  have hder : ∑ i : Fin D, (⟨σ ((w i)′), (w i)′, rfl⟩ : F) • c ^ (i : ℕ) = 0 := by
    have h := congrArg Differential.deriv (hrsum.symm.trans (hr.trans hq))
    rw [hz] at h
    rw [← h, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, hc', ← hw', ← hσ]
    simp [Algebra.smul_def, mul_comm]
  have hli := linearIndependent_pow (K := F) c
  have h0 := Fintype.linearIndependent_iff.1 hli _ hder
  have hwc : ∀ i, (w i)′ = 0 := fun i ↦ by
    have := congrArg Subtype.val (h0 i)
    exact σ.toRingHom.injective (by simpa using this)
  rw [← hq, ← hr, hrsum]
  refine A.sum_mem fun i _ ↦ A.mul_mem ?_ (A.pow_mem hcA _)
  rw [← hw']
  exact hcst _ (hwc i)

end Span

section Dec

variable {K F FG R : Type*} [Field K] [CharZero K] [Field F] [Field FG] [Algebra F FG]
  [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra R F] [IsFractionRing R F] [Algebra R FG]
  [IsScalarTower R F FG]

/-- **Integral elements of `F(γ)` are, times a constant `δ ≠ 0` of `K`, polynomials in `γ` over `R`**, when the minimal
polynomial of `γ` over `F` comes from `K`: `δ` is the discriminant of `1, γ, …`, whose trace matrix has entries in `K`. -/
theorem exists_dec (f : K →+* F) (pb : PowerBasis F FG) {h : K[X]} (hmin : minpoly F pb.gen = h.map f)
    (hint : IsIntegral R pb.gen) :
    ∃ δ : K, δ ≠ 0 ∧ ∀ z : FG, IsIntegral R z →
      ∃ q : R[X], aeval pb.gen q = algebraMap F FG (f δ) * z := by
  classical
  have : CharZero F := charZero_of_injective_ringHom f.injective
  have : FiniteDimensional F FG := pb.finite
  have : Algebra.IsSeparable F FG := Algebra.IsSeparable.of_integral _ _
  -- the matrix of `γ` has entries in `K`
  set A : Matrix (Fin pb.dim) (Fin pb.dim) K :=
    Matrix.of fun i j ↦ if (j : ℕ) + 1 = pb.dim then -h.coeff i else if (i : ℕ) = j + 1 then 1 else 0
  have hA : Algebra.leftMulMatrix pb.basis pb.gen = A.map f := by
    rw [pb.leftMulMatrix]
    ext i j
    simp only [Matrix.of_apply, Matrix.map_apply, A, pb.minpolyGen_eq, hmin, coeff_map]
    split_ifs <;> simp
  have htr : ∀ n : ℕ, Algebra.trace F FG (pb.gen ^ n) = f (Matrix.trace (A ^ n)) := fun n ↦ by
    rw [Algebra.trace_eq_matrix_trace pb.basis, map_pow, hA, ← Matrix.map_pow, Matrix.trace,
      Matrix.trace, map_sum]
    rfl
  set T : Matrix (Fin pb.dim) (Fin pb.dim) K := Matrix.of fun i j ↦ Matrix.trace (A ^ ((i : ℕ) + j))
  have hT : Algebra.discr F pb.basis = f T.det := by
    rw [Algebra.discr_def, RingHom.map_det]
    congr 1
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, pb.coe_basis, ← pow_add, htr]
    rfl
  refine ⟨T.det, fun h0 ↦ Algebra.discr_not_zero_of_basis F pb.basis (by rw [hT, h0, map_zero]), fun z hz ↦ ?_⟩
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin F (R := R) hint hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨q, hq⟩ := hmem
  refine ⟨q, ?_⟩
  rw [show aeval pb.gen q = _ from hq, hT, Algebra.smul_def]

end Dec

section Place

variable {α K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  (H : GPoly α) [Fact (Irreducible (GPoly.toPoly M H))] [Fact (GPoly.toPoly M H).Monic]

local notation "tp" => GPoly.toPoly M

/-- **The residue field `E = K'[Y]/(m)` of a place of `L(γ)` has no new constants** when `cstPoly` splits over `K'`. The
data: rings `B → B'` (the integral closures over `K[t]` and `K'[t]`, at the finite places or at infinity), the residue map
`ψ : B' → E`, the residue map `φ : B → K[Y]/(m₀)` of the place below (same kernel on `B`), whose listed constants are roots
of `P = cstPoly`, and the decomposition of `B'` over `B` in `γ` (`hdec`, from `exists_dec`). -/
theorem noNewAlg_of_place {X : ExtOps α} (hfac : FacCl M X.fac) (hsol : PrdeCl M X.sol)
    (hHc : ∀ n, ((tp H).coeff n)′ = 0) {Ps : List (GPoly α)} (hPs : ∀ q ∈ Ps, tp q ≠ 0)
    (hsplit : splitChk O X H Ps = true)
    (m₀ : GPoly α) [Fact (Irreducible (tp m₀))] [Fact (tp m₀).Monic]
    (hroots : ∀ s ∈ X.sol m₀ [] [], aeval ((algM M m₀).sem s.2) (tp (prodC O Ps)) = 0)
    (m : GPoly (GPoly α)) [Fact (Irreducible (GPoly.toPoly (algM M H) m))] [Fact (GPoly.toPoly (algM M H) m).Monic]
    {B B' : Type*} [CommRing B] [CommRing B'] (j : B →+* B') (cB : K →+* B) (cB' : AL M H →+* B')
    (hj : ∀ d, j (cB d) = cB' (algebraMap K (AL M H) d))
    (ψ : B' →+* AL (algM M H) m) (hψ : Function.Surjective ψ) (hψc : ∀ a, ψ (cB' a) = algebraMap (AL M H) _ a)
    (φ : B →+* AL M m₀) (hφ : Function.Surjective φ) (hφc : ∀ d, φ (cB d) = algebraMap K _ d)
    (hker : RingHom.ker φ = RingHom.ker (ψ.comp j))
    {γB : B'} (hγ : ψ γB = algebraMap (AL M H) _ (AdjoinRoot.root (tp H)))
    {δ : K} (hδ : δ ≠ 0) (hdec : ∀ x : B', ∃ (N : ℕ) (b : ℕ → B),
      cB' (algebraMap K (AL M H) δ) * x = ∑ l ∈ Finset.range N, j (b l) * γB ^ l) :
    NoNewAlg (algM M H) m := by
  classical
  set E := AL (algM M H) m
  have : DifferentialAlgebra K E := ⟨fun k ↦ by
    rw [IsScalarTower.algebraMap_apply K (AL M H) E, deriv_algebraMap, deriv_algebraMap,
      ← IsScalarTower.algebraMap_apply]⟩
  have : FiniteDimensional K (AL M m₀) := (AdjoinRoot.powerBasis (Fact.out : Irreducible (tp m₀)).ne_zero).finite
  -- the map `σ` of the residue fields
  let σr : AL M m₀ →+* E := (Ideal.Quotient.lift (RingHom.ker φ) (ψ.comp j) (fun a ha ↦ by
      rw [hker] at ha; exact ha)).comp (RingHom.quotientKerEquivOfSurjective hφ).symm.toRingHom
  have hσφ : ∀ x, σr (φ x) = ψ (j x) := fun x ↦ by
    have : (RingHom.quotientKerEquivOfSurjective hφ).symm (φ x) = Ideal.Quotient.mk _ x :=
      (RingEquiv.symm_apply_eq _).2 rfl
    simp only [σr, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this]
    exact Ideal.Quotient.lift_mk _ _ _
  have hcomm : ∀ d, σr (algebraMap K (AL M m₀) d) = algebraMap K E d := fun d ↦ by
    rw [← hφc, hσφ, hj, hψc, ← IsScalarTower.algebraMap_apply]
  let σ : AL M m₀ →ₐ[K] E := { toRingHom := σr, commutes' := hcomm }
  have hσ : ∀ x, σ (φ x) = ψ (j x) := hσφ
  -- the constants of `K[Y]/(m₀)` go into `K'`
  have hcst : ∀ a : AL M m₀, a′ = 0 → σ a ∈ Set.range (algebraMap (AL M H) E) := fun a ha ↦ by
    obtain ⟨π, hπ, -, rfl⟩ := ((hsol m₀ [] []).2 (fun _ ↦ 0) a (by simp)).1 (by simp [algM_sem, ha])
    set A := (algebraMap (AL M H) E).fieldRange
    rw [map_sum]
    refine A.sum_mem fun p hp ↦ ?_
    rw [map_mul, AlgHom.commutes, IsScalarTower.algebraMap_apply K (AL M H) E]
    refine A.mul_mem ⟨_, rfl⟩ ?_
    have hp' : p < (X.sol m₀ [] []).length := Finset.mem_range.1 hp
    have hs : (X.sol m₀ [] []).getD p ([], (O.algExt m₀).zero) ∈ X.sol m₀ [] [] := by
      rw [List.getD_eq_getElem _ _ hp']; exact List.getElem_mem hp'
    exact mem_range_of_split M hfac H hPs hsplit (by rw [aeval_algHom_apply, hroots _ hs, map_zero])
  -- the constant `c = γ`
  set c : E := algebraMap (AL M H) E (AdjoinRoot.root (tp H))
  have hy : (AdjoinRoot.root (tp H))′ = 0 :=
    deriv_root_zero (Fact.out : Irreducible (tp H)) hHc (AdjoinRoot.eval₂_root _)
  have hc' : c′ = 0 := by rw [deriv_algebraMap, hy, map_zero]
  have hcint : IsIntegral K c := ⟨tp H, Fact.out, by
    show aeval c (tp H) = 0
    rw [aeval_algebraMap_apply, show aeval (AdjoinRoot.root (tp H)) (tp H) = 0 from AdjoinRoot.eval₂_root _, map_zero]⟩
  -- `E` is spanned by `σ(K[Y]/(m₀))` and the powers of `c`
  have hspan : ∀ z : E, ∃ (N : ℕ) (f : ℕ → AL M m₀), z = ∑ l ∈ Finset.range N, σ (f l) * c ^ l := fun z ↦ by
    obtain ⟨x, rfl⟩ := hψ z
    obtain ⟨N, b, hb⟩ := hdec x
    have hδE : algebraMap K E δ ≠ 0 := (map_ne_zero_iff _ (algebraMap K E).injective).2 hδ
    refine ⟨N, fun l ↦ (algebraMap K (AL M m₀) δ)⁻¹ * φ (b l), ?_⟩
    have h : algebraMap K E δ * ψ x = ∑ l ∈ Finset.range N, σ (φ (b l)) * c ^ l := by
      have h := congrArg ψ hb
      rw [map_mul, hψc, ← IsScalarTower.algebraMap_apply, map_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, map_pow, hγ, hσ]
    simp only [map_mul, map_inv₀, AlgHom.commutes, mul_assoc]
    rw [← Finset.mul_sum, ← h, ← mul_assoc, inv_mul_cancel₀ hδE, one_mul]
  exact fun z hz ↦ noNew_of_span σ hcst ⟨_, rfl⟩ hc' hcint hspan z hz

end Place

section Ext

variable {α K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  (H : GPoly α) [Fact (Irreducible (GPoly.toPoly M H))] [Fact (GPoly.toPoly M H).Monic]

local notation "tp" => GPoly.toPoly M

/-- **`K'[t]` is integral over `K[t]`**: `p = Σ C(γˡ) pₗ` with `C γ` a root of `H`. -/
lemma isIntegral_polyK' : letI := (Polynomial.mapRingHom (algebraMap K (AL M H))).toAlgebra
    Algebra.IsIntegral K[X] (AL M H)[X] := by
  letI := (Polynomial.mapRingHom (algebraMap K (AL M H))).toAlgebra
  have hC : IsIntegral K[X] (C (AdjoinRoot.root (tp H)) : (AL M H)[X]) := by
    refine ⟨(tp H).map C, (Fact.out : (tp H).Monic).map C, ?_⟩
    rw [eval₂_map]
    have : (algebraMap K[X] (AL M H)[X]).comp C = C.comp (algebraMap K (AL M H)) :=
      RingHom.ext fun d ↦ by simp [RingHom.algebraMap_toAlgebra]
    rw [this, ← hom_eval₂, show eval₂ (algebraMap K (AL M H)) (AdjoinRoot.root (tp H)) (tp H) = 0 from
      AdjoinRoot.eval₂_root _, C_0]
  refine ⟨fun p ↦ ?_⟩
  rw [eq_sum_comp M H p]
  refine IsIntegral.sum _ fun l _ ↦ IsIntegral.mul ?_ (isIntegral_algebraMap (x := comp M H p l))
  rw [C_pow]; exact hC.pow l

variable {F FG : Type} [Field F] [Field FG] [Algebra K[X] F] [FaithfulSMul K[X] F] [Algebra (AL M H)[X] FG]
  [Algebra F FG] [IsDedekindDomain (integralClosure K[X] F)] [IsFractionRing (integralClosure K[X] F) F]

local notation "BF" => integralClosure K[X] F
local notation "BG" => integralClosure (AL M H)[X] FG

/-- **The residue fields of the places of `FG` (over `K'[t]`) have no new constants**, for `FG = F(γ)` over `F` (over `K[t]`),
when `cstPoly` splits. Used with `F = L`, `FG = L(γ)` and, at infinity, with both through `1/t`. `hres0`: each place of
`F` over `p` has a residue field `K[Y]/(m₀)` whose listed constants are roots of `P`. -/
theorem noNewAlg_of_ext {X : ExtOps α} (hfac : FacCl M X.fac) (hsol : PrdeCl M X.sol)
    (hHc : ∀ n, ((tp H).coeff n)′ = 0) {Ps : List (GPoly α)} (hPs : ∀ q ∈ Ps, tp q ≠ 0)
    (hsplit : splitChk O X H Ps = true)
    (hcomp : ∀ q : K[X], algebraMap (AL M H)[X] FG (q.map (algebraMap K (AL M H))) = algebraMap F FG (algebraMap K[X] F q))
    (pb : PowerBasis F FG) (hgen : pb.gen = algebraMap (AL M H)[X] FG (C (AdjoinRoot.root (tp H))))
    (hmin : minpoly F pb.gen = (tp H).map ((algebraMap K[X] F).comp C))
    {p : K[X]} (hp : p ≠ 0)
    (hres0 : ∀ w : IsDedekindDomain.HeightOneSpectrum (BF),
      algebraMap K[X] (BF) p ∈ w.asIdeal →
      ∃ m₀ : GPoly α, ∃ (_ : Fact (Irreducible (tp m₀))) (_ : Fact (tp m₀).Monic),
        (∀ s ∈ X.sol m₀ [] [], aeval ((algM M m₀).sem s.2) (tp (prodC O Ps)) = 0) ∧
        ∃ φ : BF →+* AL M m₀, Function.Surjective φ ∧
          (∀ d : K, φ (algebraMap K[X] _ (C d)) = algebraMap K _ d) ∧ RingHom.ker φ = w.asIdeal)
    (v : IsDedekindDomain.HeightOneSpectrum (BG))
    (hv : algebraMap (AL M H)[X] _ (p.map (algebraMap K (AL M H))) ∈ v.asIdeal)
    (m : GPoly (GPoly α)) [Fact (Irreducible (GPoly.toPoly (algM M H) m))] [Fact (GPoly.toPoly (algM M H) m).Monic]
    (ψ : BG →+* AL (algM M H) m) (hψ : Function.Surjective ψ)
    (hψc : ∀ a, ψ (algebraMap (AL M H)[X] _ (C a)) = algebraMap (AL M H) _ a) (hker : RingHom.ker ψ = v.asIdeal) :
    NoNewAlg (algM M H) m := by
  classical
  -- `B → BG`
  have hint : ∀ x : BF, IsIntegral (AL M H)[X] (algebraMap F FG (x : F)) := fun x ↦
    x.2.map_of_comp_eq (Polynomial.mapRingHom (algebraMap K (AL M H))) (algebraMap F FG) (RingHom.ext hcomp)
  let j : BF →+* BG := ((algebraMap F FG).comp (algebraMap BF F)).codRestrict BG fun x ↦ hint x
  have hjv : ∀ x : BF, (j x : FG) = algebraMap F FG (x : F) := fun _ ↦ rfl
  have hjq : ∀ q : K[X], j (algebraMap K[X] BF q) = algebraMap (AL M H)[X] BG (q.map (algebraMap K (AL M H))) :=
    fun q ↦ Subtype.ext ((hcomp q).symm)
  -- the place of `F` below
  set P0 := RingHom.ker (ψ.comp j)
  have hP0 : P0.IsPrime := RingHom.ker_isPrime _
  have hpP0 : algebraMap K[X] BF p ∈ P0 := by
    rw [RingHom.mem_ker, RingHom.comp_apply, hjq, ← RingHom.mem_ker, hker]; exact hv
  have hne : P0 ≠ ⊥ := fun h0 ↦ by
    rw [h0, Ideal.mem_bot] at hpP0
    have : algebraMap K[X] F p = 0 := by
      rw [IsScalarTower.algebraMap_apply K[X] BF F, hpP0, map_zero]
    exact hp ((FaithfulSMul.algebraMap_injective K[X] F) (this.trans (map_zero _).symm))
  obtain ⟨m₀, _, _, hroots, φ, hφ, hφc, hkerφ⟩ := hres0 ⟨P0, hP0, hne⟩ hpP0
  -- the decomposition
  have : IsScalarTower BF F FG := inferInstance
  letI : Algebra K[X] FG := ((algebraMap F FG).comp (algebraMap K[X] F)).toAlgebra
  have : IsScalarTower K[X] BF FG := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : Algebra K[X] (AL M H)[X] := (Polynomial.mapRingHom (algebraMap K (AL M H))).toAlgebra
  have : IsScalarTower K[X] (AL M H)[X] FG := IsScalarTower.of_algebraMap_eq fun q ↦ (hcomp q).symm
  have := isIntegral_polyK' M H
  have hgenB : IsIntegral BF pb.gen := by
    refine ⟨(tp H).map ((algebraMap K[X] BF).comp C), (Fact.out : (tp H).Monic).map _, ?_⟩
    have h0 := minpoly.aeval F pb.gen
    rw [hmin, aeval_def, eval₂_map] at h0
    rw [eval₂_map]
    exact h0
  obtain ⟨δ, hδ, hdec0⟩ := exists_dec (R := BF) ((algebraMap K[X] F).comp C) pb hmin hgenB
  set γB : BG := algebraMap (AL M H)[X] BG (C (AdjoinRoot.root (tp H)))
  refine noNewAlg_of_place M H hfac hsol hHc hPs hsplit m₀ hroots m j ((algebraMap K[X] BF).comp C)
    ((algebraMap (AL M H)[X] BG).comp C) (fun d ↦ by simpa using hjq (C d)) ψ hψ hψc φ hφ hφc
    (by rw [hkerφ]) (γB := γB) (hψc _) hδ fun x ↦ ?_
  have hxB : IsIntegral BF (x : FG) := isIntegral_trans (R := K[X]) (A := (AL M H)[X]) _ x.2 |>.tower_top
  obtain ⟨q, hq⟩ := hdec0 x hxB
  refine ⟨q.natDegree + 1, q.coeff, Subtype.ext ?_⟩
  have hδv : ((algebraMap (AL M H)[X] BG (C (algebraMap K (AL M H) δ)) : BG) : FG) =
      algebraMap F FG (algebraMap K[X] F (C δ)) := by
    rw [← hcomp, Polynomial.map_C]; rfl
  simp only [RingHom.comp_apply, MulMemClass.coe_mul, hδv, AddSubmonoidClass.coe_finsetSum,
    SubmonoidClass.coe_pow, hjv]
  rw [show algebraMap F FG (algebraMap K[X] F (C δ)) = algebraMap F FG (((algebraMap K[X] F).comp C) δ) from rfl, ← hq,
    aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Algebra.smul_def, hgen]; rfl

end Ext

section LG

variable {α K : Type} [Field K] [Differential K] [CharZero K] {O : COps α} (M : CField α K O)
  (H : GPoly α) [Fact (Irreducible (GPoly.toPoly M H))] [Fact (GPoly.toPoly M H).Monic]
  {L : Type} [Field L] [Differential L] [CharZero L] [Algebra K L] [DifferentialAlgebra K L]
  [Fact (Irreducible ((GPoly.toPoly M H).map (algebraMap K L)))]
  [Algebra K[X] L] [IsScalarTower K K[X] L] [FaithfulSMul K[X] L] [Algebra (RatFunc K) L]
  [IsScalarTower K[X] (RatFunc K) L] [FiniteDimensional (RatFunc K) L]

local notation "tp" => GPoly.toPoly M

/-- `L → L(γ)` at infinity. -/
noncomputable abbrev algInfLG : Algebra (AtInf L) (AtInf (LG M H L)) := inferInstanceAs (Algebra L (LG M H L))

attribute [local instance] algInfLG

/-- **The residue fields of `L(γ)` over `e` and infinity add no constants** when `cstPoly` splits over `K' = K(γ)`. -/
theorem plcResCl_lg {X : ExtOps α} (hfac : FacCl M X.fac) (hsol : PrdeCl M X.sol) (hHc : ∀ n, ((tp H).coeff n)′ = 0)
    {θ : L} {k : ℕ} {fs : Row α} (S : Setup M θ k fs)
    (hsp : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (k + 1) ↦ θ ^ (i : ℕ)))
    (e : GPoly α) (he : tp e ≠ 0) (hsplit : splitChk O X H (cstPolys O X (k + 1) fs e) = true) :
    letI : DifferentialAlgebra (AL M H) (LG M H L) := diffAlg_kg hHc
    PlcResCl (AL M H) (LG M H L) (GPoly.toPoly (algM M H) (liftK e)) := by
  classical
  letI : DifferentialAlgebra (AL M H) (LG M H L) := diffAlg_kg hHc
  have : NzUnit K L := nzUnit_field
  have : NoZeroSMulDivisors K[X] L := NzUnit.noZeroSMulDivisors (K := K)
  have : Algebra.IsSeparable (RatFunc K) L := Algebra.IsSeparable.of_integral _ _
  have := (intClosure_insts (K := K) (L := L) (RatFunc K)).1
  have := (intClosure_insts (K := K) (L := L) (RatFunc K)).2.2
  have := (atInf_inst (K := K) (RatFunc K) (E := L)).1
  have := (atInf_inst (K := K) (RatFunc K) (E := L)).2.1
  have := (atInf_inst (K := K) (RatFunc K) (E := L)).2.2
  have : NzUnit (AL M H) (LG M H L) := nzUnit_field
  -- over `K`
  obtain ⟨oW₀, hoW₀, G₀, hOW₀⟩ := intBasisT_spec (RatFunc K) S hsp
  have hoW0 : oW0 O (k + 1) fs = oW₀ := by rw [oW0, hoW₀]; rfl
  have hO₀ : ∀ x, x ∈ integralClosure K[X] L ↔ x ∈ ordOf M θ k oW₀ :=
    fun x ↦ (mem_integralClosure_iff _ _).trans (hOW₀ x).symm
  have hirr := resW_irr (codeOf M) S hsp G₀ hO₀ hfac e
  rw [← hoW0] at hirr
  obtain ⟨-, -, hroots⟩ := cstPoly_spec M hfac hsol hirr
  have hPs := cstPolys_ne M hfac hsol hirr
  rw [hoW0] at hroots
  -- over `K'`
  obtain ⟨oW, -, G, hOW⟩ := intBasisT_spec (RatFunc (AL M H)) (setup_lg (M := M) (H := H) S) (span_lg hsp)
  have hO : ∀ x, x ∈ integralClosure (AL M H)[X] (LG M H L) ↔ x ∈ ordOf (algM M H) (thG M H L θ) k oW :=
    fun x ↦ (mem_integralClosure_iff _ _).trans (hOW x).symm
  have he' : GPoly.toPoly (algM M H) (liftK e) ≠ 0 := by
    rw [toPoly_liftK]; exact (Polynomial.map_ne_zero_iff (algebraMap K (AL M H)).injective).2 he
  have hmon : ((tp H).map (algebraMap K L)).Monic := (Fact.out : (tp H).Monic).map _
  have hKL : (algebraMap K[X] L).comp C = algebraMap K L :=
    RingHom.ext fun d ↦ (IsScalarTower.algebraMap_apply K K[X] L d).symm
  have hgen : AdjoinRoot.root ((tp H).map (algebraMap K L)) =
      algebraMap (AL M H)[X] (LG M H L) (C (AdjoinRoot.root (tp H))) := by
    show _ = polyMap M H L _
    rw [polyMap_C, kgMap_root]; rfl
  have hmin : minpoly L (AdjoinRoot.root ((tp H).map (algebraMap K L))) = (tp H).map (algebraMap K L) :=
    (minpoly.eq_of_irreducible_of_monic Fact.out (aeval_gm M H L) hmon).symm
  refine plcResCl_of_places (codeOf (algM M H)) (setup_lg S) (span_lg hsp) G hO (facAlg_spec M hfac H) he' ?_ ?_
  · intro v hv m _ _ ψ hψ hψc hker
    refine noNewAlg_of_ext M H (F := L) (FG := LG M H L) hfac hsol hHc hPs hsplit (algebraMap_lg_map M H)
      (AdjoinRoot.powerBasis hmon.ne_zero) hgen (by rw [hKL]; exact hmin) he (fun w hw ↦ ?_) v
      (by rw [← toPoly_liftK]; exact hv) m ψ hψ hψc hker
    obtain ⟨q, hq, hqw⟩ := exists_dedupP_mem hfac he w hw
    obtain ⟨m₀, hm₀, hmm, hmi, φ, hφ, hφc, hkerφ⟩ :=
      exists_resPolysP S G₀ hO₀ hfac (hfac.monic e q (ResF.dedupP_subset _ q hq)) w hqw
    have : Fact (Irreducible (tp m₀)) := ⟨hmi⟩
    have : Fact (tp m₀).Monic := ⟨hmm⟩
    exact ⟨m₀, ‹_›, ‹_›, hroots m₀ (List.mem_append_left _ (List.mem_flatMap.2 ⟨q, hq, hm₀⟩)), φ, hφ, hφc, hkerφ⟩
  · intro v hv m _ _ ψ hψ hψc hker
    have hcomp : ∀ q : K[X], algebraMap (AL M H)[X] (AtInf (LG M H L)) (q.map (algebraMap K (AL M H))) =
        algebraMap (AtInf L) (AtInf (LG M H L)) (algebraMap K[X] (AtInf L) q) := fun q ↦ zMap_lg M H q
    have hKI : (algebraMap K[X] (AtInf L)).comp C = algebraMap K L :=
      RingHom.ext fun d ↦ by
        show zMap K L (C d) = _
        rw [zMap_C]; exact (IsScalarTower.algebraMap_apply K K[X] L d).symm
    let pb : PowerBasis (AtInf L) (AtInf (LG M H L)) := AdjoinRoot.powerBasis hmon.ne_zero
    have hgenI : pb.gen = algebraMap (AL M H)[X] (AtInf (LG M H L)) (C (AdjoinRoot.root (tp H))) := by
      rw [algebraMap_atInf, zMap_C]; exact hgen
    have hminI : minpoly (AtInf L) pb.gen = (tp H).map ((algebraMap K[X] (AtInf L)).comp C) := by
      rw [hKI]; exact hmin
    refine noNewAlg_of_ext M H (F := AtInf L) (FG := AtInf (LG M H L)) hfac hsol hHc hPs hsplit hcomp pb hgenI hminI
      X_ne_zero (fun w hw ↦ ?_) v (by rw [Polynomial.map_X]; exact hv) m ψ hψ hψc hker
    have hX : (tp [O.zero, O.one]).Monic := by
      rw [show tp [O.zero, O.one] = Polynomial.X by simp [GPoly.toPoly_cons, M.sem_zero, M.sem_one]]
      exact monic_X
    have hXw : algebraMap K[X] (integralClosure K[X] (AtInf L)) (tp [O.zero, O.one]) ∈ w.asIdeal := by
      rw [show tp [O.zero, O.one] = Polynomial.X by simp [GPoly.toPoly_cons, M.sem_zero, M.sem_one]]; exact hw
    set S' := setupInf M (RatFunc K) S
    obtain ⟨oB, hoB, GB, hOB⟩ := intBasisT_spec (AtInf (RatFunc K)) S' (span_inf M (RatFunc K) S hsp)
    have hoB' : oBInf O (k + 1) fs = oB := by rw [oBInf, hoB]; rfl
    have hOI : ∀ x, x ∈ integralClosure K[X] (AtInf L) ↔ x ∈ ordOf M (etaInf K θ (mC (k + 1) fs)) k oB :=
      fun x ↦ (mem_integralClosure_iff K[X] (AtInf L)).trans (hOB x).symm
    obtain ⟨m₀, hm₀, hmm, hmi, φ, hφ, hφc, hkerφ⟩ := exists_resPolysP S' GB hOI hfac hX w hXw
    have : Fact (Irreducible (tp m₀)) := ⟨hmi⟩
    have : Fact (tp m₀).Monic := ⟨hmm⟩
    exact ⟨m₀, ‹_›, ‹_›, hroots m₀ (List.mem_append_right _ (by rw [hoB']; exact hm₀)), φ, hφ, hφc, hkerφ⟩

end LG

end VerifiedRisch.R2
