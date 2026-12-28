import VerifiedRisch.ParLevel
import RischTragerBronstein.Elementary.ConstDescent
import RischTragerBronstein.Elementary.ConstExt
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# A parametric "no" survives new constants

Let `E ⊇ F` be differential fields, `E` generated over `F` by constants, and `fᵢ ∈ F`. If constants
`cᵢ` of `E`, with `c_{i₀} = 1`, make `Σ cᵢ fᵢ` elementary over `E`, then constants of `F` do so over
`F` (`Descends`, `descends_of_constGen`). One constant is adjoined at a time.

* Algebraic step (`descends_algebraic`): apply all embeddings into the algebraic closure and add.
  The coefficients become traces.
* Transcendental step (`descends_ratFunc`): after clearing denominators the `cᵢ` are polynomials in
  `t` with constant coefficients, and the combination is `Σₖ tᵏ gₖ` with `gₖ ∈ F`. The map
  `t ↦ 2 t` preserves elementary integrals, so the `gₖ` can be separated: each is elementary.
-/

universe u v

open Polynomial Differential

namespace VerifiedRisch

/-- Constants of `E` that make a combination of elements of `F` elementary can be replaced by
constants of `F`, the coefficient at `i₀` being `1` in both. -/
def Descends (F : Type u) (E : Type v) [Field F] [Differential F] [Field E] [Differential E]
    [Algebra F E] : Prop :=
  ∀ (n : ℕ) (i₀ : Fin n) (f : Fin n → F) (c : Fin n → E), (∀ i, (c i)′ = 0) → c i₀ = 1 →
    HasElementaryIntegral (∑ i, c i * algebraMap F E (f i)) →
    ∃ d : Fin n → F, (∀ i, (d i)′ = 0) ∧ d i₀ = 1 ∧ HasElementaryIntegral (∑ i, d i * f i)

variable {F : Type u} [Field F] [Differential F]

/-- It is enough that the coefficient at `i₀` is a nonzero constant. -/
lemma descends_scale {n : ℕ} {i₀ : Fin n} {f d : Fin n → F} (hd : ∀ i, (d i)′ = 0) (h0 : d i₀ ≠ 0)
    (h : HasElementaryIntegral (∑ i, d i * f i)) :
    ∃ d : Fin n → F, (∀ i, (d i)′ = 0) ∧ d i₀ = 1 ∧ HasElementaryIntegral (∑ i, d i * f i) := by
  refine ⟨fun i ↦ (d i₀)⁻¹ * d i, fun i ↦ ?_, inv_mul_cancel₀ h0, ?_⟩
  · rw [deriv_const_mul (deriv_inv_eq_zero (hd i₀)), hd, mul_zero]
  · simp only [mul_assoc, ← Finset.mul_sum]
    exact h.const_mul _ (deriv_inv_eq_zero (hd i₀))

lemma deriv_pow_eq_zero {a : F} (ha : a′ = 0) (n : ℕ) : (a ^ n)′ = 0 := by
  rw [Derivation.leibniz_pow, ha, smul_zero, smul_zero]

lemma deriv_prod_eq_zero {ι : Type*} (s : Finset ι) (g : ι → F) (hg : ∀ i, (g i)′ = 0) :
    (∏ i ∈ s, g i)′ = 0 :=
  Finset.prod_induction g (fun x ↦ x′ = 0)
    (fun a b ha hb ↦ by rw [deriv_const_mul ha, hb, mul_zero])
    (Derivation.map_one_eq_zero _) fun i _ ↦ hg i

variable [CharZero F]

section Algebraic

variable {E : Type v} [Field E] [Differential E] [Algebra F E] [DifferentialAlgebra F E]

/-- Embeddings of an algebraic extension commute with the derivation. -/
lemma algHom_deriv [Algebra.IsAlgebraic F E] (σ : E →ₐ[F] AlgebraicClosure F) (z : E) :
    (σ z)′ = σ z′ := by
  have hz : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  rw [deriv_eq_algDerivFun z hz, deriv_eq_algDerivFun (E := F) (σ z) (hz.map σ)]
  simp only [algDerivFun, minpoly.algHom_eq σ σ.injective, aeval_algHom_apply, map_div₀, map_neg]

/-- **Algebraic constants.** -/
theorem descends_algebraic [FiniteDimensional F E] : Descends F E := by
  intro n i₀ f c hc h0 h
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have htr : ∀ x : E, x′ = 0 → (Algebra.trace F E x)′ = 0 := fun x hx ↦ by
    apply (algebraMap F (AlgebraicClosure F)).injective
    rw [← deriv_algebraMap, trace_eq_sum_embeddings (AlgebraicClosure F), map_sum, map_zero]
    exact Finset.sum_eq_zero fun σ _ ↦ by rw [algHom_deriv, hx, map_zero]
  refine descends_scale (d := fun i ↦ Algebra.trace F E (c i)) (fun i ↦ htr _ (hc i)) ?_ ?_
  · rw [h0, ← map_one (algebraMap F E), Algebra.trace_algebraMap, nsmul_one, Nat.cast_ne_zero]
    exact Module.finrank_pos.ne'
  · refine HasElementaryIntegral.of_isAlgebraic (K := AlgebraicClosure F) inferInstance ?_
    have hσ : ∀ σ : E →ₐ[F] AlgebraicClosure F,
        HasElementaryIntegral (σ (∑ i, c i * algebraMap F E (f i))) := fun σ ↦ by
      let _ : Algebra E (AlgebraicClosure F) := σ.toRingHom.toAlgebra
      have _ : DifferentialAlgebra E (AlgebraicClosure F) := ⟨algHom_deriv σ⟩
      exact h.over_ext (AlgebraicClosure F)
    have := HasElementaryIntegral.sum Finset.univ _ fun σ _ ↦ hσ σ
    convert this using 1
    simp only [map_sum, map_mul, AlgHom.commutes, trace_eq_sum_embeddings (AlgebraicClosure F)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]

end Algebraic

section Transcendental

local notation "φ" => algebraMap F[X] (RatFunc F)

/-- The derivation of `F(t)` with `t′ = 0`. -/
@[reducible] noncomputable def constRatFunc (F : Type u) [Field F] [Differential F] :
    Differential (RatFunc F) := ratFuncOfDeriv (0 : F[X])

attribute [local instance] constRatFunc

local instance : DifferentialAlgebra F (RatFunc F) := differentialAlgebra_ratFuncOfDeriv 0

omit [CharZero F] in
lemma implicitDeriv_zero_coeff (p : F[X]) (i : ℕ) : (implicitDeriv 0 p).coeff i = (p.coeff i)′ := by
  simp [implicitDeriv]

omit [CharZero F] in
/-- An element of `F[t]` is a constant when its coefficients are. -/
lemma polyConst_iff (p : F[X]) : (φ p)′ = 0 ↔ ∀ i, (p.coeff i)′ = 0 := by
  rw [ratFuncOfDeriv_algebraMap, map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F)),
    Polynomial.ext_iff]
  simp only [implicitDeriv_zero_coeff, coeff_zero]

omit [CharZero F] in
lemma X_const : (RatFunc.X : RatFunc F)′ = 0 := by rw [ratFuncOfDeriv_X, map_zero]

omit [CharZero F] in
/-- The denominator of a constant of `F(t)` is a constant. -/
lemma denom_const {c : RatFunc F} (hc : c′ = 0) : (φ c.denom)′ = 0 := by
  have hq : φ c.denom ≠ 0 := RatFunc.algebraMap_ne_zero c.denom_ne_zero
  have h1 : c * φ c.denom = φ c.num := (div_eq_iff hq).1 (RatFunc.num_div_denom c) |>.symm
  have h2 : c * φ (implicitDeriv 0 c.denom) = φ (implicitDeriv 0 c.num) := by
    rw [← ratFuncOfDeriv_algebraMap, ← ratFuncOfDeriv_algebraMap, ← h1, deriv_const_mul hc]
  have h3 : c.num * implicitDeriv 0 c.denom = c.denom * implicitDeriv 0 c.num := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    rw [map_mul, map_mul, ← h1, ← h2]; ring
  have h4 : c.denom ∣ implicitDeriv 0 c.denom :=
    (RatFunc.isCoprime_num_denom c).symm.dvd_of_dvd_mul_left ⟨_, h3⟩
  rw [ratFuncOfDeriv_algebraMap, eq_zero_of_dvd_of_degree_lt h4 ?_, map_zero]
  refine (degree_lt_iff_coeff_zero _ _).2 (fun i hi ↦ ?_) |>.trans_eq
    (degree_eq_natDegree c.denom_ne_zero).symm
  rw [implicitDeriv_zero_coeff]
  rcases hi.eq_or_lt with rfl | hi
  · rw [coeff_natDegree, RatFunc.monic_denom c]; exact Derivation.map_one_eq_zero _
  · rw [coeff_eq_zero_of_natDegree_lt hi, map_zero]

omit [Differential F] in
lemma comp_two_mul_injective : Function.Injective (compRingHom (C 2 * X : F[X])) := by
  refine (injective_iff_map_eq_zero _).2 fun p h ↦ ?_
  rw [coe_compRingHom_apply, comp_eq_zero_iff] at h
  refine h.resolve_right fun h ↦ ?_
  have := congrArg (fun p ↦ p.coeff 1) h.2
  simp [coeff_C] at this

/-- `t ↦ 2 t` on `F(t)`. -/
noncomputable def dbl : RatFunc F →+* RatFunc F :=
  RatFunc.mapRingHom (compRingHom (C 2 * X : F[X]))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ comp_two_mul_injective)

omit [Differential F] in
lemma dbl_algebraMap (p : F[X]) : dbl (φ p) = φ (p.comp (C 2 * X)) := by
  have := RatFunc.map_apply_div (compRingHom (C 2 * X : F[X])) (K := F)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ comp_two_mul_injective) p 1
  rw [map_one, map_one, div_one, map_one, div_one] at this
  exact this

omit [CharZero F] in
lemma deriv_two : (2 : F)′ = 0 := by
  rw [← Nat.cast_ofNat]; exact Derivation.map_natCast _ _

omit [CharZero F] in
/-- A field morphism that commutes with the derivation on `p` and `q` does so on `p / q`. -/
lemma map_deriv_of_mul_eq {L : Type*} [Field L] [Differential L] (j : F →+* L) {z q p : F}
    (hq : q ≠ 0) (h : z * q = p) (hjq : (j q)′ = j q′) (hjp : (j p)′ = j p′) :
    (j z)′ = j z′ := by
  subst h
  have hq' : j q ≠ 0 := (map_ne_zero j).2 hq
  rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add] at hjp
  simp only [smul_eq_mul, map_mul, hjq] at hjp
  exact mul_left_cancel₀ hq' (add_left_cancel hjp)

lemma dbl_deriv (z : RatFunc F) : (dbl z)′ = dbl z′ := by
  have hpoly : ∀ p : F[X], (dbl (φ p))′ = dbl (φ p)′ := fun p ↦ by
    rw [dbl_algebraMap, ratFuncOfDeriv_algebraMap, ratFuncOfDeriv_algebraMap, dbl_algebraMap]
    congr 1
    ext n
    rw [implicitDeriv_zero_coeff, comp_C_mul_X_coeff, comp_C_mul_X_coeff, implicitDeriv_zero_coeff,
      mul_comm, deriv_const_mul (deriv_pow_eq_zero deriv_two n), mul_comm]
  have hq : φ z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  exact map_deriv_of_mul_eq dbl hq ((div_eq_iff hq).1 (RatFunc.num_div_denom z)).symm (hpoly _)
    (hpoly _)

omit [CharZero F] in
/-- `F(t)` is generated over `F` by a constant. -/
lemma ratFunc_constGen (z : RatFunc F) :
    z ∈ IntermediateField.adjoin F {c : RatFunc F | c′ = 0} :=
  IntermediateField.adjoin.mono F {RatFunc.X} _ (Set.singleton_subset_iff.2 X_const)
    (RatFunc.adjoin_X (K := F) ▸ IntermediateField.mem_top)

lemma dbl_elem_iff (z : RatFunc F) : HasElementaryIntegral (dbl z) ↔ HasElementaryIntegral z := by
  refine hasElementaryIntegral_map_iff dbl dbl_deriv (fun z ↦ ?_) z
  refine Subfield.closure_mono (Set.union_subset_union_left _ ?_) (ratFunc_constGen z)
  rintro _ ⟨a, rfl⟩
  refine ⟨algebraMap F _ a, ?_⟩
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, dbl_algebraMap, C_comp]

/-- **The coefficients of an elementary polynomial in `t` are elementary.** -/
lemma elem_coeff : ∀ (N : ℕ) (G : F[X]), G.degree < N → HasElementaryIntegral (φ G) →
    ∀ i, HasElementaryIntegral (G.coeff i)
  | 0, G, hG, _, i => by
    rw [degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 hG), coeff_zero, ← map_zero Differential.deriv]
    exact hasElementaryIntegral_of_deriv 0
  | N + 1, G, hG, h, i => by
    have hφC : ∀ a : F, φ (C a) = algebraMap F (RatFunc F) a := fun a ↦ by
      rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    -- `G(2t) - 2^N G(t)` has no coefficient at `N`
    have hne : ∀ k, k ≠ N → HasElementaryIntegral (G.coeff k) := fun k hk ↦ by
      have hc : ((2 : F) ^ k - 2 ^ N)′ = 0 := by
        rw [map_sub, deriv_pow_eq_zero deriv_two, deriv_pow_eq_zero deriv_two, sub_zero]
      have hc0 : (2 : F) ^ k - 2 ^ N ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast fun h ↦ hk (Nat.pow_right_injective le_rfl h)
      have hcoeff : ∀ k, (G.comp (C 2 * X) - C (2 ^ N) * G).coeff k =
          ((2 : F) ^ k - 2 ^ N) * G.coeff k := fun k ↦ by
        rw [coeff_sub, comp_C_mul_X_coeff, coeff_C_mul]; ring
      have := elem_coeff N (G.comp (C 2 * X) - C (2 ^ N) * G)
        ((degree_lt_iff_coeff_zero _ _).2 fun m hm ↦ by
          rw [hcoeff]
          rcases hm.eq_or_lt with rfl | hm
          · rw [sub_self, zero_mul]
          · rw [(degree_lt_iff_coeff_zero _ _).1 hG m hm, mul_zero])
        (by
          rw [map_sub, map_mul, ← dbl_algebraMap]
          exact ((dbl_elem_iff _).2 h).sub (h.const_mul _ (by
            rw [hφC, deriv_algebraMap, deriv_pow_eq_zero deriv_two, map_zero]))) k
      rw [hcoeff] at this
      have := this.const_mul _ (deriv_inv_eq_zero hc)
      rwa [inv_mul_cancel_left₀ hc0] at this
    by_cases hi : i = N
    swap; · exact hne i hi
    subst hi
    have hXc : ∀ k : ℕ, ((RatFunc.X : RatFunc F) ^ k)′ = 0 := deriv_pow_eq_zero X_const
    have hsum : φ G = ∑ k ∈ Finset.range i, RatFunc.X ^ k * algebraMap F (RatFunc F) (G.coeff k) +
        RatFunc.X ^ i * algebraMap F (RatFunc F) (G.coeff i) := by
      conv_lhs => rw [G.as_sum_range' (i + 1) (Nat.lt_succ_of_le (natDegree_le_of_degree_le
        (Order.le_of_lt_succ (by exact_mod_cast hG))))]
      rw [map_sum, Finset.sum_range_succ]
      simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, hφC, mul_comm]
    have h1 := h.sub (HasElementaryIntegral.sum (Finset.range i) _ fun k hk ↦
      ((hne k (Finset.mem_range.1 hk).ne).over_ext (RatFunc F)).const_mul _ (hXc k))
    rw [hsum, add_sub_cancel_left] at h1
    have h2 := h1.const_mul _ (deriv_inv_eq_zero (hXc i))
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ RatFunc.X_ne_zero)] at h2
    exact (hasElementaryIntegral_const_ext_iff ratFunc_constGen _).1 h2

/-- **A transcendental constant.** -/
theorem descends_ratFunc : Descends F (RatFunc F) := by
  intro n i₀ f c hc h0 h
  set Q : F[X] := ∏ i, (c i).denom with hQ
  set P : Fin n → F[X] := fun i ↦ (c i).num * ∏ j ∈ Finset.univ.erase i, (c j).denom
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ (c i).denom_ne_zero
  have hP : ∀ i, φ (P i) = c i * φ Q := fun i ↦ by
    have hq : φ (c i).denom ≠ 0 := RatFunc.algebraMap_ne_zero (c i).denom_ne_zero
    rw [hQ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, map_mul, ← mul_assoc,
      (div_eq_iff hq).1 (RatFunc.num_div_denom (c i))]
  have hQc : (φ Q)′ = 0 := by
    rw [hQ, map_prod]
    exact deriv_prod_eq_zero _ _ fun i ↦ denom_const (hc i)
  have hPc : ∀ i k, ((P i).coeff k)′ = 0 := fun i ↦ (polyConst_iff _).1 (by
    rw [hP, deriv_const_mul (hc i), hQc, mul_zero])
  have hP0 : P i₀ = Q := IsFractionRing.injective F[X] (RatFunc F) (by rw [hP, h0, one_mul])
  have hG : HasElementaryIntegral (φ (∑ i, P i * C (f i))) := by
    have := h.const_mul _ hQc
    rw [Finset.mul_sum] at this
    convert this using 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hP, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]; ring
  have := elem_coeff _ _ (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (Nat.lt_succ_self _))) hG
    Q.natDegree
  refine descends_scale (d := fun i ↦ (P i).coeff Q.natDegree) (fun i ↦ hPc i _) ?_ ?_
  · rw [hP0]; exact leadingCoeff_ne_zero.2 hQ0
  · simpa only [finsetSum_coeff, coeff_mul_C] using this

end Transcendental

section General

omit [CharZero F] in
lemma descends_trans {M E : Type v} [Field M] [Differential M] [Field E] [Differential E]
    [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    (h₁ : Descends F M) (h₂ : Descends M E) : Descends F E := by
  intro n i₀ f c hc h0 h
  simp only [IsScalarTower.algebraMap_apply F M E] at h
  obtain ⟨d, hd, hd0, h'⟩ := h₂ n i₀ (fun i ↦ algebraMap F M (f i)) c hc h0 h
  exact h₁ n i₀ f d hd hd0 h'

omit [CharZero F] in
/-- Transport along a differential isomorphism over `F`. -/
lemma descends_of_equiv {E₁ : Type u} {E₂ : Type v} [Field E₁] [Differential E₁] [CharZero E₁]
    [Field E₂] [Differential E₂] [Algebra F E₁] [Algebra F E₂] (e : E₁ ≃ₐ[F] E₂)
    (he : ∀ z, (e z)′ = e z′) (h : Descends F E₁) : Descends F E₂ := by
  intro n i₀ f c hc h0 hel
  refine h n i₀ f (fun i ↦ e.symm (c i)) (fun i ↦ e.injective ?_)
    (by rw [h0, map_one]) ?_
  · rw [← he, e.apply_symm_apply, hc, map_zero]
  · refine (hasElementaryIntegral_map_iff (e : E₁ →+* E₂) he (fun z ↦ ?_) _).1 ?_
    · exact Subfield.subset_closure (.inl ⟨e.symm z, e.apply_symm_apply z⟩)
    · convert hel using 1
      simp only [RingHom.coe_coe, map_sum, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.commutes]

/-- **One constant.** -/
lemma descends_adjoin_const {E : Type v} [Field E] [Differential E] [Algebra F E]
    [DifferentialAlgebra F E] (s : E) (hs : s′ = 0) :
    letI := differentialOfDerivClosed
      (derivClosed_adjoin_simple (F := F) s 0 (by rw [hs, map_zero]))
    Descends F (IntermediateField.adjoin F {s}) := by
  let _ := differentialOfDerivClosed (derivClosed_adjoin_simple (F := F) s 0 (by rw [hs, map_zero]))
  have _ : DifferentialAlgebra F (IntermediateField.adjoin F {s}) :=
    ⟨fun a ↦ Subtype.ext (deriv_algebraMap (B := E) a)⟩
  by_cases halg : IsAlgebraic F s
  · have _ := IntermediateField.adjoin.finiteDimensional halg.isIntegral
    exact descends_algebraic
  · have halg : Transcendental F s := halg
    let _ : Differential (RatFunc F) := constRatFunc F
    set e := RatFunc.algEquivOfTranscendental s halg with he
    refine descends_of_equiv e (fun z ↦ ?_) descends_ratFunc
    have hX : (IntermediateField.AdjoinSimple.gen F s)′ =
        aeval (IntermediateField.AdjoinSimple.gen F s) (0 : F[X]) := by
      rw [map_zero]; exact Subtype.ext hs
    have hpoly : ∀ p : F[X], (e (algebraMap F[X] (RatFunc F) p))′ =
        e (algebraMap F[X] (RatFunc F) p)′ := fun p ↦ by
      rw [ratFuncOfDeriv_algebraMap, he, RatFunc.algEquivOfTranscendental_algebraMap,
        RatFunc.algEquivOfTranscendental_algebraMap]
      exact deriv_aeval_eq_implicitDeriv _ 0 hX p
    have hq := RatFunc.algebraMap_ne_zero z.denom_ne_zero
    exact map_deriv_of_mul_eq (e : RatFunc F →+* IntermediateField.adjoin F {s}) hq
      ((div_eq_iff hq).1 (RatFunc.num_div_denom z)).symm (hpoly _) (hpoly _)

/-- Finitely many constants. -/
lemma descends_adjoin_list {E : Type v} [Field E] [Differential E] : ∀ (l : List E) (A : Type v)
    [Field A] [Differential A] [CharZero A] [Algebra A E] [DifferentialAlgebra A E],
    (∀ s ∈ l, s′ = 0) → IntermediateField.adjoin A {x | x ∈ l} = ⊤ → Descends A E
  | [], A, _, _, _, _, _, _, hgen => by
    have hsurj : Function.Surjective (algebraMap A E) := fun z ↦ by
      have hz : z ∈ (⊥ : IntermediateField A E) := by
        rw [← IntermediateField.adjoin_empty, ← show {x : E | x ∈ ([] : List E)} = ∅ by simp, hgen]
        exact IntermediateField.mem_top
      exact IntermediateField.mem_bot.1 hz
    have _ : FiniteDimensional A E :=
      Module.Finite.of_surjective (Algebra.linearMap A E) hsurj
    exact descends_algebraic
  | s :: l, A, _, _, _, _, _, hconst, hgen => by
    have hs := hconst s List.mem_cons_self
    have hcl := derivClosed_adjoin_simple (F := A) s 0 (by rw [hs, map_zero])
    let _ := differentialOfDerivClosed hcl
    have _ : DifferentialAlgebra (IntermediateField.adjoin A {s}) E :=
      differentialAlgebra_of_derivClosed hcl
    have _ : CharZero (IntermediateField.adjoin A {s}) :=
      charZero_of_injective_algebraMap (algebraMap A _).injective
    refine descends_trans (descends_adjoin_const s hs)
      (descends_adjoin_list l (IntermediateField.adjoin A {s})
        (fun t ht ↦ hconst t (List.mem_cons_of_mem _ ht)) ?_)
    apply IntermediateField.restrictScalars_injective A
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← hgen]
    congr 1
    ext x
    simp

/-- **Descent of the constants in a parametric problem.** If `E` is generated over `F` by constants
and constants of `E` make a combination of elements of `F` elementary over `E`, then constants of
`F` make it elementary over `F`. -/
theorem descends_of_constGen {F E : Type u} [Field F] [Differential F] [CharZero F] [Field E]
    [Differential E] [Algebra F E] [DifferentialAlgebra F E]
    (hgen : ∀ z : E, z ∈ IntermediateField.adjoin F {c : E | c′ = 0}) : Descends F E := by
  classical
  intro n i₀ f c hc h0 h
  set S : Finset E := Finset.univ.image c
  have hS : ∀ t ∈ S, t′ = 0 := fun t ht ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact hc i
  set M := IntermediateField.adjoin F (S : Set E)
  have hcl : DerivClosed M := (isElementaryTower_adjoin_consts S hS).derivClosed
  let _ := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hcl
  have _ : DifferentialAlgebra F M := ⟨fun a ↦ Subtype.ext (deriv_algebraMap (B := E) a)⟩
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  have hcM : ∀ i, c i ∈ M := fun i ↦
    IntermediateField.subset_adjoin F _
      (Finset.mem_coe.2 (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  -- over `M` already
  have hM : HasElementaryIntegral (∑ i, (⟨c i, hcM i⟩ : M) * algebraMap F M (f i)) := by
    refine (hasElementaryIntegral_const_ext_iff (E := E) (fun z ↦ ?_) _).1 ?_
    · have hle : IntermediateField.adjoin F {c : E | c′ = 0} ≤
          (IntermediateField.adjoin M {c : E | c′ = 0}).restrictScalars F :=
        IntermediateField.adjoin_le_iff.2 fun t ht ↦
          IntermediateField.subset_adjoin M _ ht
      exact hle (hgen z)
    · convert h using 1
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; rfl
  refine descends_adjoin_list (List.ofFn fun i ↦ (⟨c i, hcM i⟩ : M)) F ?_ ?_ n i₀ f
    (fun i ↦ ⟨c i, hcM i⟩) (fun i ↦ Subtype.ext (hc i)) (Subtype.ext h0) hM
  · intro t ht
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ht
    exact Subtype.ext (hc i)
  · refine IntermediateField.lift_injective M ?_
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    refine congrArg _ (Set.ext fun x ↦ ?_)
    simp [S, List.mem_ofFn]

end General

/-- **`ParLevel.elemMod` is exact in every differential field with more constants.** Let `j`
embed the tower's field in a differential field `E` that is generated by its image and constants.
Then `elemMod` answers `none` exactly when no constants of `E` make `f − Σ dᵢ ωᵢ` elementary
over `E`. -/
theorem ParLevel.elemMod_eq_none_iff_ext (L : ParLevel) (f : L.α) (ωs : List L.α) {E : Type}
    [Field E] [Differential E] (j : L.K →+* E) (hj : ∀ a, (j a)′ = j a′)
    (hgen : ∀ z : E, z ∈ Subfield.closure (Set.range j ∪ {c : E | c′ = 0})) :
    L.elemMod f ωs = none ↔ ∀ x : ℕ → E, (∀ i < ωs.length, (x i)′ = 0) →
      ¬ HasElementaryIntegral (j (L.R.M.sem f) -
        ∑ i ∈ Finset.range ωs.length, x i * j (L.R.M.sem (ωs.getD i L.P.O.zero))) := by
  rw [L.elemMod_eq_none]
  constructor
  · intro h x hx hel
    let _ : Algebra L.K E := j.toAlgebra
    have _ : DifferentialAlgebra L.K E := ⟨hj⟩
    obtain ⟨d, hd, hd0, hel'⟩ := descends_of_constGen (F := L.K) (E := E) hgen (ωs.length + 1) 0
      (Fin.cons (L.R.M.sem f) fun i ↦ L.R.M.sem (ωs.getD i L.P.O.zero))
      (Fin.cons 1 fun i ↦ -x i)
      (Fin.cases (Derivation.map_one_eq_zero _) fun i ↦ by
        rw [Fin.cons_succ, map_neg, hx i i.2, neg_zero]) rfl (by
        convert hel using 1
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul,
          Finset.sum_neg_distrib, ← sub_eq_add_neg, Finset.sum_range]
        rfl)
    refine h (fun i ↦ if hi : i < ωs.length then -d (Fin.succ ⟨i, hi⟩) else 0) (fun i hi ↦ ?_) ?_
    · simp only [hi, dite_true]
      rw [map_neg, hd, neg_zero]
    · convert hel' using 1
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hd0, one_mul, lsum,
        Finset.sum_range, Fin.is_lt, dite_true, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  · intro h x hx hel
    refine h (fun i ↦ j (x i)) (fun i hi ↦ by rw [hj, hx i hi, map_zero]) ?_
    convert (hasElementaryIntegral_map_iff j hj hgen _).2 hel using 1
    simp only [lsum, map_sub, map_sum, map_mul]

end VerifiedRisch
