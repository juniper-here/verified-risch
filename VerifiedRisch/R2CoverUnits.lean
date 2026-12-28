import VerifiedRisch.R2Cover
import VerifiedRisch.NewAlg

/-!
# Covering logarithms from the units of `L` alone

`LogCover` speaks about every finite extension `E` of `L` by constants.  If `us` generates the units of `L` away from `e` (up to
powers and constants) and conjugate units differ by elements algebraic over `K`, then `us` covers (`logCover_of_units`).  The
simplest case, `L = K(t)` and `e = t`, shows that the contract can be met (`logCover_ratFunc_X`).
-/

open Polynomial Differential IntermediateField
open VerifiedRisch (NoNewConst)

namespace VerifiedRisch.R2

section Closure

variable {L : Type} [Field L] [Differential L] [CharZero L]

/-- A finite extension of `L` by constants embeds in a finite Galois extension of `L` by constants. -/
theorem exists_galois_const_closure (E : Type) [Field E] [Differential E] [Algebra L E]
    [DifferentialAlgebra L E] [FiniteDimensional L E] (hgen : adjoin L {c : E | c′ = 0} = ⊤) :
    ∃ (E' : Type) (_ : Field E') (_ : Differential E') (_ : Algebra L E')
      (_ : DifferentialAlgebra L E') (_ : FiniteDimensional L E') (_ : IsGalois L E'),
      adjoin L {c : E' | c′ = 0} = ⊤ ∧ Nonempty (E →ₐ[L] E') := by
  classical
  obtain ⟨σ0⟩ : Nonempty (E →ₐ[L] AlgebraicClosure L) := ⟨IsAlgClosed.lift⟩
  set M : IntermediateField L (AlgebraicClosure L) := normalClosure L E (AlgebraicClosure L) with hM
  have hcl : DerivClosed M := fun x hx ↦ by
    have h1 := derivClosed_adjoin_algebraic (F := L) (E := AlgebraicClosure L) x x
      (mem_adjoin_simple_self L x)
    exact (adjoin_simple_le_iff.2 hx) h1
  let _ : Differential M := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra L M := ⟨fun a ↦ Subtype.ext (deriv_algebraMap a)⟩
  have _ : Normal L M := normalClosure.normal L E _
  have _ : FiniteDimensional L M := normalClosure.is_finiteDimensional L E _
  have _ : IsGalois L M := {}
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · apply map_injective M.val
    rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    refine le_antisymm (adjoin_le_iff.2 ?_) ?_
    · rintro _ ⟨y, -, rfl⟩; exact y.2
    · refine normalClosure_le_iff.2 fun σ ↦ ?_
      rw [AlgHom.fieldRange_eq_map, ← hgen, adjoin_map]
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨c, hc, rfl⟩
      have hσ : (σ c)′ = 0 := by rw [algHom_deriv σ c, hc, map_zero]
      exact subset_adjoin L _ ⟨⟨σ c, σ.fieldRange_le_normalClosure ⟨c, rfl⟩⟩, Subtype.ext hσ, rfl⟩
  · exact ⟨(inclusion σ0.fieldRange_le_normalClosure).comp
      (AlgEquiv.ofInjectiveField σ0).toAlgHom⟩

end Closure

section AwayLemmas

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]

lemma awayInt_map (f : R →+* S) (g : S →+* A) (e : R) {x : S} (h : AwayInt f e x) :
    AwayInt (g.comp f) e (g x) := by
  obtain ⟨N, p, hp, hx⟩ := h
  refine ⟨N, p, hp, ?_⟩
  have h1 : (g.comp f) e ^ N * g x = g (f e ^ N * x) := by simp
  rw [h1, ← Polynomial.hom_eval₂, hx, map_zero]

lemma awayInt_of_map (f : R →+* S) (g : S →+* A) (hg : Function.Injective g) (e : R) {x : S}
    (h : AwayInt (g.comp f) e (g x)) : AwayInt f e x := by
  obtain ⟨N, p, hp, hx⟩ := h
  refine ⟨N, p, hp, hg ?_⟩
  have h1 : (g.comp f) e ^ N * g x = g (f e ^ N * x) := by simp
  rw [h1, ← Polynomial.hom_eval₂] at hx
  rw [hx, map_zero]

lemma awayInt_mul (φ : R →+* A) (e : R) {x y : A} (hx : AwayInt φ e x) (hy : AwayInt φ e y) :
    AwayInt φ e (x * y) := by
  obtain ⟨N, hN⟩ := hx
  obtain ⟨M, hM⟩ := hy
  refine ⟨N + M, ?_⟩
  have : φ e ^ (N + M) * (x * y) = (φ e ^ N * x) * (φ e ^ M * y) := by ring
  rw [this]
  exact RingHom.IsIntegralElem.mul _ hN hM

lemma awayInt_one (φ : R →+* A) (e : R) : AwayInt φ e 1 := ⟨0, by simpa using φ.isIntegralElem_one⟩

lemma awayInt_prod (φ : R →+* A) (e : R) {ι : Type*} (s : Finset ι) (x : ι → A)
    (h : ∀ i ∈ s, AwayInt φ e (x i)) : AwayInt φ e (∏ i ∈ s, x i) :=
  Finset.prod_induction x (AwayInt φ e) (fun _ _ ↦ awayInt_mul φ e) (awayInt_one φ e) h

lemma isIntegralElem_of_map (f : R →+* S) (g : S →+* A) (hg : Function.Injective g) {x : S}
    (h : (g.comp f).IsIntegralElem (g x)) : f.IsIntegralElem x := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p, hp, hg ?_⟩
  rw [Polynomial.hom_eval₂, hx, map_zero]

end AwayLemmas

section Line

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- **Units away from `t` over a transcendental.**  If `E = K'(t)` for the algebraic closure `K'` of `K` in `E`, a unit of `E` away
from `t` (integral over `K[t]` after a power of `t`, and so is its inverse) is a constant times a power of `t`. -/
theorem awayUnit_X_form (t : E) (ht : Transcendental K t)
    (hfrac : (algebraicClosure K E)⟮t⟯ = ⊤) {u : E}
    (hu : AwayUnit ((aeval t : K[X] →ₐ[K] E) : K[X] →+* E) X u) :
    ∃ (c : E) (m : ℤ), c ∈ algebraicClosure K E ∧ c ≠ 0 ∧ u = c * t ^ m := by
  classical
  set K' := algebraicClosure K E with hK'
  have ht' : Transcendental K' t := ht.algebraicClosure
  have hinj : Function.Injective (aeval t : K'[X] →ₐ[K'] E) := transcendental_iff_injective.1 ht'
  have ht0 : t ≠ 0 := fun h0 ↦ ht (by rw [h0]; exact isAlgebraic_zero)
  let _ : Algebra K'[X] E := (aeval t : K'[X] →ₐ[K'] E).toRingHom.toAlgebra
  have hfr : IsFractionRing K'[X] E := by
    refine ⟨fun y ↦ ?_, fun z ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · have hy : (y : K'[X]) ≠ 0 := nonZeroDivisors.coe_ne_zero y
      refine isUnit_iff_ne_zero.2 fun h0 ↦ hy (hinj ?_)
      rw [map_zero]; exact h0
    · have hz : z ∈ K'⟮t⟯ := by rw [hfrac]; trivial
      obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K' z).1 hz
      by_cases hs : aeval t s = 0
      · refine ⟨(0, 1), ?_⟩
        rw [hrs, hs, div_zero]; simp
      · refine ⟨(r, ⟨s, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hs (by rw [h0, map_zero])⟩), ?_⟩
        show z * aeval t s = aeval t r
        rw [hrs, div_mul_cancel₀ _ hs]
    · exact ⟨1, by rw [hinj hxy]⟩
  have hmap : (algebraMap K'[X] E).comp (Polynomial.mapRingHom (algebraMap K K')) =
      ((aeval t : K[X] →ₐ[K] E) : K[X] →+* E) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C]
      show (aeval t : K'[X] →ₐ[K'] E) (Polynomial.C (algebraMap K K' a)) =
        (aeval t : K[X] →ₐ[K] E) (Polynomial.C a)
      rw [aeval_C, aeval_C]
      exact (IsScalarTower.algebraMap_apply K K' E a).symm
    · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X]
      show (aeval t : K'[X] →ₐ[K'] E) X = (aeval t : K[X] →ₐ[K] E) X
      rw [aeval_X, aeval_X]
  have hint : ∀ x : E, ((aeval t : K[X] →ₐ[K] E) : K[X] →+* E).IsIntegralElem x →
      ∃ p : K'[X], aeval t p = x := fun x hx ↦ by
    have h1 : IsIntegral K'[X] x := by
      refine RingHom.IsIntegralElem.of_comp (f := Polynomial.mapRingHom (algebraMap K K')) ?_
      rw [hmap]; exact hx
    exact IsIntegrallyClosed.algebraMap_eq_of_integral h1
  obtain ⟨hu0, ⟨N, hN⟩, ⟨M, hM⟩⟩ := hu
  have hXt : ((aeval t : K[X] →ₐ[K] E) : K[X] →+* E) X = t := by simp
  rw [hXt] at hN hM
  obtain ⟨p, hp⟩ := hint _ hN
  obtain ⟨q, hq⟩ := hint _ hM
  have hpq : p * q = X ^ (N + M) := by
    apply hinj
    rw [map_mul, hp, hq, map_pow, aeval_X, pow_add]
    field_simp
  obtain ⟨i, hi, v, hv⟩ := (dvd_prime_pow Polynomial.prime_X (N + M)).1 ⟨q, hpq.symm⟩
  obtain ⟨r, hr, hrv⟩ := Polynomial.isUnit_iff.1 v.isUnit
  have hr0 : r ≠ 0 := hr.ne_zero
  have hpX : p = Polynomial.C r⁻¹ * X ^ i := by
    have h1 : p * Polynomial.C r = X ^ i := by rw [← hv, ← hrv]
    calc p = p * Polynomial.C r * Polynomial.C r⁻¹ := by
          rw [mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hr0, Polynomial.C_1, mul_one]
      _ = _ := by rw [h1, mul_comm]
  refine ⟨(r⁻¹ : K') , (i : ℤ) - N, (r⁻¹ : K').2, ?_, ?_⟩
  · exact (_root_.map_ne_zero (algebraMap K' E)).2 (inv_ne_zero hr0)
  · have h2 : t ^ N * u = (r⁻¹ : K') * t ^ i := by
      rw [← hp, hpX]; simp
    have htN : t ^ N ≠ 0 := pow_ne_zero _ ht0
    rw [zpow_sub₀ ht0, zpow_natCast, zpow_natCast, ← mul_div_assoc, ← h2]
    field_simp

end Line

section Main

variable {K L : Type} [Field K] [Field L] [Differential L] [CharZero L] [Algebra K[X] L]

/-- **`LogCover` from the units of `L` alone.** -/
theorem logCover_of_units (e : K[X]) (r : ℕ) (us : ℕ → L)
    (hus : ∀ i < r, AwayUnit (algebraMap K[X] L) e (us i))
    (hgen : ∀ u : L, AwayUnit (algebraMap K[X] L) e u → ∃ n : ℕ, n ≠ 0 ∧ ∃ a : K, a ≠ 0 ∧
      ∃ m : ℕ → ℤ, u ^ n = algebraMap K[X] L (C a) * ∏ i ∈ Finset.range r, us i ^ m i)
    (hsplit : ∀ (E : Type) [Field E] [Differential E] [Algebra L E] [DifferentialAlgebra L E]
      [FiniteDimensional L E] [IsGalois L E], adjoin L {c : E | c′ = 0} = ⊤ →
      ∀ u : E, AwayUnit ((algebraMap L E).comp (algebraMap K[X] L)) e u → ∀ σ : E ≃ₐ[L] E,
        ((algebraMap L E).comp ((algebraMap K[X] L).comp C)).IsIntegralElem (σ u / u)) :
    LogCover K e r us := by
  classical
  refine ⟨fun i hi ↦ (hus i hi).1, ?_⟩
  intro E _ _ _ _ _ hgenE u hu
  obtain ⟨E', _, _, _, _, _, _, hgen', ⟨ι⟩⟩ := exists_galois_const_closure (L := L) E hgenE
  set φL : K[X] →+* L := algebraMap K[X] L with hφL
  set φE : K[X] →+* E := (algebraMap L E).comp φL with hφE
  set φE' : K[X] →+* E' := (algebraMap L E').comp φL with hφE'
  set κ : K →+* E' := φE'.comp C with hκ
  have hιc : (ι : E →+* E').comp (algebraMap L E) = algebraMap L E' := by
    ext x; exact ι.commutes x
  have hιφ : (ι : E →+* E').comp φE = φE' := by rw [hφE, ← RingHom.comp_assoc, hιc]
  have hι : Function.Injective ι := ι.toRingHom.injective
  -- the unit in `E'`
  have hu' : AwayUnit φE' e (ι u) := by
    refine ⟨(_root_.map_ne_zero ι).2 hu.1, ?_, ?_⟩
    · have := awayInt_map φE (ι : E →+* E') e hu.2.1
      rwa [hιφ] at this
    · have := awayInt_map φE (ι : E →+* E') e hu.2.2
      rwa [hιφ, map_inv₀] at this
  set u' := ι u with hu'def
  -- the norm
  set g := Fintype.card (E' ≃ₐ[L] E') with hg
  have hgpos : 0 < g := Fintype.card_pos
  set N : L := Algebra.norm L u' with hN
  have hNprod : algebraMap L E' N = ∏ σ : E' ≃ₐ[L] E', σ u' := Algebra.norm_eq_prod_automorphisms L u'
  have hσφ : ∀ σ : E' ≃ₐ[L] E', (σ : E' →+* E').comp φE' = φE' := fun σ ↦ by
    rw [hφE', ← RingHom.comp_assoc]
    congr 1
    ext x; exact σ.commutes x
  have hσu : ∀ σ : E' ≃ₐ[L] E', σ u' ≠ 0 := fun σ ↦ (_root_.map_ne_zero σ).2 hu'.1
  have hN0 : N ≠ 0 := fun h0 ↦ by
    have := hNprod
    rw [h0, map_zero] at this
    exact (Finset.prod_ne_zero_iff.2 fun σ _ ↦ hσu σ) this.symm
  have hNa : AwayUnit φL e N := by
    refine ⟨hN0, ?_, ?_⟩
    · refine awayInt_of_map φL (algebraMap L E') (algebraMap L E').injective e ?_
      rw [hNprod]
      have h1 : ∀ σ : E' ≃ₐ[L] E', AwayInt φE' e (σ u') := fun σ ↦ by
        have := awayInt_map φE' (σ : E' →+* E') e hu'.2.1
        rwa [hσφ σ] at this
      exact awayInt_prod _ e _ _ fun σ _ ↦ h1 σ
    · refine awayInt_of_map φL (algebraMap L E') (algebraMap L E').injective e ?_
      rw [map_inv₀, hNprod, ← Finset.prod_inv_distrib]
      have h1 : ∀ σ : E' ≃ₐ[L] E', AwayInt φE' e (σ u')⁻¹ := fun σ ↦ by
        have := awayInt_map φE' (σ : E' →+* E') e hu'.2.2
        rwa [hσφ σ, map_inv₀] at this
      exact awayInt_prod _ e _ _ fun σ _ ↦ h1 σ
  obtain ⟨n, hn0, a, ha0, m, hm⟩ := hgen N hNa
  -- the quotient `T = ∏ u' / σ u'` is algebraic over `K`
  set T : E' := ∏ σ : E' ≃ₐ[L] E', u' / σ u' with hT
  have hTint : κ.IsIntegralElem T := by
    let : Algebra K E' := κ.toAlgebra
    have h1 : ∀ σ : E' ≃ₐ[L] E', IsIntegral K (u' / σ u') := fun σ ↦ by
      rw [← inv_div]
      exact (show IsIntegral K (σ u' / u') from hsplit E' hgen' u' hu' σ).inv
    exact IsIntegral.prod _ fun σ _ ↦ h1 σ
  have hTN : u' ^ g = T * algebraMap L E' N := by
    rw [hNprod, hT, ← Finset.prod_mul_distrib, hg, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    rw [div_mul_cancel₀ _ (hσu σ)]
  -- the result in `E`
  have hus0 : ∀ i ∈ Finset.range r, algebraMap L E (us i) ^ m i ≠ 0 := fun i hi ↦
    zpow_ne_zero _ ((_root_.map_ne_zero _).2 (hus i (Finset.mem_range.1 hi)).1)
  set P : E := ∏ i ∈ Finset.range r, algebraMap L E (us i) ^ m i with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 hus0
  set Q : E' := ∏ i ∈ Finset.range r, algebraMap L E' (us i) ^ m i with hQ
  have hιP : ι P = Q := by
    rw [hP, hQ, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_zpow₀, ι.commutes]
  have hQ0 : Q ≠ 0 := by rw [← hιP]; exact (_root_.map_ne_zero ι).2 hP0
  have hNn : (algebraMap L E' N) ^ n = κ a * Q := by
    rw [← map_pow, hm, map_mul, hQ, map_prod]
    simp only [map_zpow₀]
    rfl
  have hι1 : ι (u ^ (g * n) * P⁻¹) = T ^ n * κ a := by
    rw [map_mul, map_pow, map_inv₀, hιP, pow_mul, ← hu'def, hTN, mul_pow, hNn, mul_assoc,
      mul_assoc, mul_inv_cancel₀ hQ0, mul_one]
  refine ⟨g * n, Nat.mul_ne_zero hgpos.ne' hn0, u ^ (g * n) * P⁻¹, ?_, ?_, m, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ hu.1) (inv_ne_zero hP0)
  · refine isIntegralElem_of_map ((algebraMap L E).comp ((algebraMap K[X] L).comp C))
      (ι : E →+* E') hι ?_
    have hc : (ι : E →+* E').comp ((algebraMap L E).comp ((algebraMap K[X] L).comp C)) = κ := by
      rw [hκ, hφE', hφL, ← RingHom.comp_assoc, hιc]
      rfl
    rw [hc]
    show κ.IsIntegralElem (ι (u ^ (g * n) * P⁻¹))
    rw [hι1]
    let _ : Algebra K E' := κ.toAlgebra
    exact (IsIntegral.pow (show IsIntegral K T from hTint) n).mul isIntegral_algebraMap
  · rw [mul_assoc, inv_mul_cancel₀ hP0, mul_one]

end Main

section Line2

/-- The contract is met on the line: `t` covers the units away from `t`. -/
theorem logCover_ratFunc_X {K : Type} [Field K] [Differential K] [CharZero K] (W : K[X])
    (hW : NoNewConst W) :
    letI := ratFuncOfDeriv W
    LogCover K (X : K[X]) 1 (fun _ ↦ (RatFunc.X : RatFunc K)) := by
  classical
  let := ratFuncOfDeriv W
  have _ : DifferentialAlgebra K (RatFunc K) := differentialAlgebra_ratFuncOfDeriv W
  refine ⟨fun _ _ ↦ RatFunc.X_ne_zero, ?_⟩
  intro E _ _ _ _ _ hgen u hu
  let _ : Algebra K E := ((algebraMap (RatFunc K) E).comp (algebraMap K (RatFunc K))).toAlgebra
  have _ : IsScalarTower K (RatFunc K) E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : DifferentialAlgebra K E := ⟨fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) E, deriv_algebraMap, deriv_algebraMap,
      ← IsScalarTower.algebraMap_apply]⟩
  set t : E := algebraMap (RatFunc K) E RatFunc.X with htdef
  have ht : Transcendental K t :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc K) E).injective).2 RatFunc.transcendental_X
  -- the constants of `E` are algebraic over `K`
  have hconst : ∀ a : RatFunc K, a′ = 0 → a ∈ Set.range (algebraMap K (RatFunc K)) := hW
  have hcint : ∀ c : E, c′ = 0 → c ∈ algebraicClosure K E := fun c hc ↦
    mem_algebraicClosure_iff.2 (isIntegral_of_const (F := RatFunc K) hconst hc
      (Algebra.IsIntegral.isIntegral c)).isAlgebraic
  -- `E = K'(t)`
  set K' := algebraicClosure K E with hK'
  have hφ : (algebraMap (RatFunc K) E).comp (algebraMap K[X] (RatFunc K)) =
      ((aeval t : K[X] →ₐ[K] E) : K[X] →+* E) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [RatFunc.algebraMap_C]
      rfl
    · simp [htdef, RatFunc.algebraMap_X]
  have hmemS : ∀ p : K[X], ((aeval t : K[X] →ₐ[K] E) p) ∈ K'⟮t⟯ := fun p ↦
    (mem_adjoin_simple_iff K' _).2 ⟨p.map (algebraMap K K'), 1, by simp [aeval_map_algebraMap]⟩
  have hfrac : K'⟮t⟯ = ⊤ := by
    let S : IntermediateField (RatFunc K) E :=
      Subfield.toIntermediateField (K'⟮t⟯).toSubfield (fun y ↦ by
        have h1 : algebraMap (RatFunc K) E y =
            algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) y.num) /
              algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) y.denom) := by
          rw [← map_div₀, RatFunc.num_div_denom]
        have h2 : ∀ p : K[X], algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) p) =
            (aeval t : K[X] →ₐ[K] E) p := fun p ↦ by
          have := congrArg (fun f : K[X] →+* E ↦ f p) hφ
          exact this
        show algebraMap (RatFunc K) E y ∈ K'⟮t⟯
        rw [h1, h2, h2]
        exact div_mem (hmemS _) (hmemS _))
    have hle : adjoin (RatFunc K) {c : E | c′ = 0} ≤ S := by
      refine adjoin_le_iff.2 fun c hc ↦ ?_
      exact (K'⟮t⟯).algebraMap_mem (⟨c, hcint c hc⟩ : K')
    rw [eq_top_iff]
    intro x _
    exact hle (by rw [hgen]; trivial)
  have hu' : AwayUnit ((aeval t : K[X] →ₐ[K] E) : K[X] →+* E) X u := by
    rw [← hφ]; exact hu
  obtain ⟨c, m, hc, hc0, hum⟩ := awayUnit_X_form t ht hfrac hu'
  refine ⟨1, one_ne_zero, c, hc0, ?_, fun _ ↦ m, ?_⟩
  · have : ((algebraMap (RatFunc K) E).comp ((algebraMap K[X] (RatFunc K)).comp C)) = algebraMap K E := by
      ext a
      simp
      rfl
    rw [this]
    exact (mem_algebraicClosure_iff.1 hc).isIntegral
  · simp [hum, htdef]

end Line2

end VerifiedRisch.R2
