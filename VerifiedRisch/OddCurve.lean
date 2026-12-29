import VerifiedRisch.R2ConstCover
import VerifiedRisch.R2CoverUnits
import VerifiedRisch.SqrtLevel

/-!
# The units of `K[t, √a]`, `a` of odd degree, are constants

`y² = a(t)` with `a` of odd degree has one place at infinity. So an element without poles whose inverse has no poles is a constant
(`const_of_unit_odd`), over every constant extension too, and the empty list covers the units away from a constant (`logCover_odd`).
-/

open Polynomial Differential IntermediateField

namespace VerifiedRisch.R2

section Units

variable {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K[X] E] [Algebra (RatFunc K) E] [IsScalarTower K[X] (RatFunc K) E]

/-- An element of `K(t)(y)`, `y² = a` of odd degree, that is integral over `K[t]` together with its inverse is in `K`. -/
theorem const_of_unit_odd {a : K[X]} (ha : Odd a.natDegree) {y : E} (hy : y ^ 2 = algebraMap K[X] E a) (htop : (RatFunc K)⟮y⟯ = ⊤) {u : E} (hu0 : u ≠ 0)
    (hu : IsIntegral K[X] u) (hu' : IsIntegral K[X] u⁻¹) : ∃ c : K, u = algebraMap K[X] E (C c) := by
  set F := RatFunc K
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hinj : Function.Injective (algebraMap K[X] F) := RatFunc.algebraMap_injective K
  have hy2 : y ^ 2 = algebraMap F E (algebraMap K[X] F a) := by rw [hy, ← IsScalarTower.algebraMap_apply]
  have hdeg : Odd (algebraMap K[X] F a).intDegree := by rw [RatFunc.intDegree_polynomial]; exact_mod_cast ha
  have hsq : ∀ b : F, b ^ 2 ≠ algebraMap K[X] F a := fun b hb ↦ not_const_mul_sq hdeg 1 b (by rw [map_one, one_mul, hb])
  have hirr : Irreducible (X ^ 2 - C (algebraMap K[X] F a)) := X_pow_sub_C_irreducible_of_prime Nat.prime_two hsq
  have hy0 : aeval y (X ^ 2 - C (algebraMap K[X] F a)) = 0 := by rw [map_sub, map_pow, aeval_X, aeval_C, hy2, sub_self]
  have hyi : IsIntegral F y := ⟨_, monic_X_pow_sub_C _ two_ne_zero, hy0⟩
  have hmin : minpoly F y = X ^ 2 - C (algebraMap K[X] F a) := (minpoly.eq_of_irreducible_of_monic hirr hy0 (monic_X_pow_sub_C _ two_ne_zero)).symm
  -- `u = p + q y`
  obtain ⟨p, q, hpq⟩ : ∃ p q : F, u = algebraMap F E p + algebraMap F E q * y := by
    let pb : PowerBasis F E := (adjoin.powerBasis hyi).map ((equivOfEq htop).trans topEquiv)
    have hgen : pb.gen = y := rfl
    obtain ⟨g, hg, h⟩ := pb.exists_eq_aeval u
    rw [← pb.natDegree_minpoly, hgen, hmin, natDegree_X_pow_sub_C] at hg
    obtain ⟨v, w, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (p := g) (by omega)
    exact ⟨w, v, by rw [h, hgen]; simp [add_comm]⟩
  -- the coefficients of the minimal polynomial are polynomials
  have hpoly : ∀ x : E, IsIntegral K[X] x → ∀ i, ∃ P : K[X], (minpoly F x).coeff i = algebraMap K[X] F P := fun x hx i ↦
    ⟨(minpoly K[X] x).coeff i, by rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hx, coeff_map]⟩
  have hq0 : q = 0 := by
    by_contra hq
    have hli : ∀ v w : F, algebraMap F E v + algebraMap F E w * y = 0 → v = 0 ∧ w = 0 := fun v w h0 ↦ by
      by_cases hw : w = 0
      · subst hw; simpa using h0
      · refine absurd ?_ (hsq (-v / w))
        apply (algebraMap F E).injective
        have hw' : algebraMap F E w ≠ 0 := (_root_.map_ne_zero _).2 hw
        rw [← hy2, map_pow, map_div₀, map_neg]
        congr 1
        rw [div_eq_iff hw', mul_comm y]
        linear_combination -h0
    -- the minimal polynomial of `p + q y`
    have key : ∀ (p q : F), q ≠ 0 → ∀ x : E, x = algebraMap F E p + algebraMap F E q * y →
        minpoly F x = X ^ 2 - C (2 * p) * X + C (p ^ 2 - q ^ 2 * algebraMap K[X] F a) := fun p q hq x hx ↦ by
      set g : F[X] := X ^ 2 - C (2 * p) * X + C (p ^ 2 - q ^ 2 * algebraMap K[X] F a) with hg
      have hgd : g.natDegree = 2 := by rw [hg]; compute_degree!
      have hgm : g.Monic := by rw [hg]; monicity!
      have hg0 : aeval x g = 0 := by
        rw [hg, hx]
        simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, ← hy2, map_ofNat]
        ring
      refine (minpoly.unique' F x hgm hg0 fun r hr ↦ ?_).symm
      rw [or_iff_not_imp_left]
      intro hr0 h0
      have hr1 : r.natDegree ≤ 1 := by
        have := (natDegree_lt_natDegree_iff hr0).2 hr
        omega
      obtain ⟨v, w, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hr1
      have h1 := hli (v * p + w) (v * q) (by
        rw [hx] at h0
        simp only [map_add, map_mul, aeval_C, aeval_X] at h0 ⊢
        linear_combination h0)
      have hv : v = 0 := (mul_eq_zero.1 h1.2).resolve_right hq
      have hw : w = 0 := by simpa [hv] using h1.1
      exact hr0 (by simp [hv, hw])
    set N := p ^ 2 - q ^ 2 * algebraMap K[X] F a with hN
    have hN0 : N ≠ 0 := fun h0 ↦ hsq (p / q) (by rw [div_pow, div_eq_iff (pow_ne_zero 2 hq)]; linear_combination h0)
    have h1 := key p q hq u hpq
    have hui : u⁻¹ = algebraMap F E (p / N) + algebraMap F E (-q / N) * y := by
      have hN' : algebraMap F E N ≠ 0 := (_root_.map_ne_zero _).2 hN0
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      have h3 : algebraMap F E N = algebraMap F E p ^ 2 - algebraMap F E q ^ 2 * y ^ 2 := by rw [hN, hy2]; simp only [map_sub, map_mul, map_pow]
      rw [hpq, map_div₀, map_div₀, map_neg]
      field_simp
      rw [h3]
      ring
    have h2 := key (p / N) (-q / N) (div_ne_zero (neg_ne_zero.2 hq) hN0) _ hui
    obtain ⟨T, hT⟩ := hpoly u hu 1
    obtain ⟨P, hP⟩ := hpoly u hu 0
    obtain ⟨P', hP'⟩ := hpoly _ hu' 0
    have hc1 : ∀ v w : F, (X ^ 2 - C v * X + C w).coeff 1 = -v := fun v w ↦ by simp [coeff_X_pow, coeff_C]
    have hc0 : ∀ v w : F, (X ^ 2 - C v * X + C w).coeff 0 = w := fun v w ↦ by simp
    rw [h1, hc1] at hT
    rw [h1, hc0] at hP
    rw [h2, hc0, show (p / N) ^ 2 - (-q / N) ^ 2 * algebraMap K[X] F a = N⁻¹ by
      rw [div_pow, div_pow, neg_sq, div_mul_eq_mul_div, ← sub_div, ← hN, pow_two, div_mul_cancel_left₀ hN0]] at hP'
    have hPP : P * P' = 1 := hinj (by
      rw [map_mul, map_one, ← hP, ← hP', mul_inv_cancel₀ hN0])
    obtain ⟨c, hc, hcP⟩ := isUnit_iff.1 (IsUnit.of_mul_eq_one _ hPP)
    -- `a q² = p² − c` has odd and even degree
    set p₀ : K[X] := C (-1 / 2) * T with hp₀
    have hp : p = algebraMap K[X] F p₀ := by
      rw [hp₀, map_mul, ← hT]
      have : algebraMap K[X] F (C (-1 / 2 : K)) = -1 / 2 := by
        rw [← algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X] F, map_div₀, map_neg, map_one, map_ofNat]
      rw [this]; ring
    have hodd : q ^ 2 * algebraMap K[X] F a = algebraMap K[X] F (p₀ ^ 2 - C c) := by
      rw [map_sub, map_pow, ← hp, hcP, ← hP]; ring
    have hr0 : p₀ ^ 2 - C c ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hodd
      exact mul_ne_zero (pow_ne_zero 2 hq) ((map_ne_zero_iff _ hinj).2 ha0) hodd
    have h3 := congrArg RatFunc.intDegree hodd
    rw [RatFunc.intDegree_mul (pow_ne_zero 2 hq) ((map_ne_zero_iff _ hinj).2 ha0), pow_two, RatFunc.intDegree_mul hq hq, RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial, natDegree_sub_C, natDegree_pow] at h3
    obtain ⟨m, hm⟩ := ha
    rw [hm] at h3
    push_cast at h3
    omega
  -- `u = p` is a unit of `K[t]`
  have hup : u = algebraMap F E p := by rw [hpq, hq0]; simp
  have hint : ∀ x : F, IsIntegral K[X] (algebraMap F E x) → ∃ P : K[X], algebraMap K[X] F P = x := fun x hx ↦
    IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.tower_bot (algebraMap F E).injective hx)
  obtain ⟨P, hP⟩ := hint p (hup ▸ hu)
  obtain ⟨P', hP'⟩ := hint p⁻¹ (by rw [map_inv₀, ← hup]; exact hu')
  have hp0 : p ≠ 0 := fun h0 ↦ hu0 (by rw [hup, h0, map_zero])
  obtain ⟨c, -, hc⟩ := isUnit_iff.1 (IsUnit.of_mul_eq_one P' (hinj (by rw [map_mul, hP, hP', mul_inv_cancel₀ hp0, map_one])))
  exact ⟨c, by rw [hup, ← hP, ← hc, ← IsScalarTower.algebraMap_apply]⟩

end Units

section Cover

variable {K L : Type} [Field K] [Differential K] [CharZero K] [Field L] [Differential L] [Algebra K[X] L] [Algebra K L] [IsScalarTower K K[X] L]
  [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]

/-- **The empty list covers** the units away from a constant on `θ² = a`, `a` of odd degree. -/
theorem logCover_odd {w : K[X]} (hW : NoNewConst w) (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p)) {a : K[X]}
    (ha : Odd a.natDegree) {θ : L} (hθ : θ ^ 2 = algebraMap K[X] L a)
    (hspan : ∀ x : L, ∃ p q : RatFunc K, x = algebraMap (RatFunc K) L p + algebraMap (RatFunc K) L q * θ) {c₀ : K} (hc₀ : c₀ ≠ 0) (us : ℕ → L) :
    LogCover K (C c₀) 0 us := by
  classical
  let _ := ratFuncOfDeriv w
  have hDA : DifferentialAlgebra (RatFunc K) L := differentialAlgebra_ratFunc _ hD
  refine ⟨fun i hi ↦ absurd hi (by omega), ?_⟩
  intro E _ _ _ _ _ hgen u hu
  set φ : K[X] →+* E := (algebraMap L E).comp (algebraMap K[X] L) with hφ
  let _ : Algebra K E := (φ.comp C).toAlgebra
  let _ : Algebra (RatFunc K) E := ((algebraMap L E).comp (algebraMap (RatFunc K) L)).toAlgebra
  have : IsScalarTower (RatFunc K) L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hφF : ∀ p : K[X], algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) p) = φ p := fun p ↦ by
    rw [IsScalarTower.algebraMap_apply (RatFunc K) L E, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]; rfl
  have : IsScalarTower K (RatFunc K) E := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), hφF]; rfl
  have : DifferentialAlgebra (RatFunc K) E := ⟨fun c ↦ by
    rw [IsScalarTower.algebraMap_apply (RatFunc K) L E, deriv_algebraMap, deriv_algebraMap, ← IsScalarTower.algebraMap_apply]⟩
  have hKF : DifferentialAlgebra K (RatFunc K) := differentialAlgebra_ratFuncOfDeriv w
  have : DifferentialAlgebra K E := ⟨fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) E, deriv_algebraMap, deriv_algebraMap, ← IsScalarTower.algebraMap_apply]⟩
  have : FiniteDimensional (RatFunc K) L := by
    refine ⟨⟨{1, θ}, eq_top_iff.2 fun x _ ↦ ?_⟩⟩
    obtain ⟨p, q, rfl⟩ := hspan x
    rw [Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair]
    exact ⟨p, q, by rw [Algebra.smul_def, Algebra.smul_def, mul_one]⟩
  have : FiniteDimensional (RatFunc K) E := FiniteDimensional.trans (RatFunc K) L E
  -- the constants of `E`, and `t`
  set K' := algebraicClosure K E with hK'
  have hcint : ∀ c : E, c′ = 0 → c ∈ K' := fun c hc ↦
    mem_algebraicClosure_iff.2 (isIntegral_of_const (F := RatFunc K) hW hc (Algebra.IsIntegral.isIntegral c)).isAlgebraic
  set t : E := φ X with ht
  have hφt : ∀ p : K[X], φ p = aeval t p := fun p ↦ by
    have : φ = ((aeval t : K[X] →ₐ[K] E) : K[X] →+* E) := Polynomial.ringHom_ext (fun a ↦ by simp; rfl) (by simp [ht])
    exact congrArg (fun f : K[X] →+* E ↦ f p) this
  have hinj : Function.Injective φ := by
    have h : φ = (algebraMap (RatFunc K) E).comp (algebraMap K[X] (RatFunc K)) := RingHom.ext fun p ↦ (hφF p).symm
    rw [h]; exact (algebraMap (RatFunc K) E).injective.comp (RatFunc.algebraMap_injective K)
  have htr : Transcendental K' t := (transcendental_iff_injective.2 fun p q h ↦ hinj (by rw [hφt, hφt]; exact h) : Transcendental K t).algebraicClosure
  let _ : Algebra K'[X] E := (aeval t : K'[X] →ₐ[K'] E).toRingHom.toAlgebra
  have hinj' : Function.Injective (algebraMap K'[X] E) := transcendental_iff_injective.1 htr
  let _ : Algebra (RatFunc K') E := (IsFractionRing.lift (K := RatFunc K') hinj').toAlgebra
  have hst : IsScalarTower K'[X] (RatFunc K') E := IsScalarTower.of_algebraMap_eq fun p ↦ (IsFractionRing.lift_algebraMap hinj' p).symm
  have hmap : ∀ p : K[X], algebraMap K'[X] E (p.map (algebraMap K K')) = φ p := fun p ↦ by
    rw [hφt]; exact aeval_map_algebraMap K' t p
  have hφint : ∀ x : E, φ.IsIntegralElem x → IsIntegral K'[X] x := fun x hx ↦ by
    refine RingHom.IsIntegralElem.of_comp (f := Polynomial.mapRingHom (algebraMap K K')) ?_
    rwa [show (algebraMap K'[X] E).comp (Polynomial.mapRingHom (algebraMap K K')) = φ from RingHom.ext hmap]
  -- `E = K'(t)(θ)`
  set y : E := algebraMap L E θ with hy
  have hy2 : y ^ 2 = algebraMap K'[X] E (a.map (algebraMap K K')) := by rw [hmap, hy, ← map_pow, hθ]; rfl
  have htop : (RatFunc K')⟮y⟯ = ⊤ := by
    have hF : ∀ r : RatFunc K, algebraMap (RatFunc K) E r ∈ (RatFunc K')⟮y⟯ := fun r ↦ by
      rw [← RatFunc.num_div_denom r, map_div₀, hφF, hφF, ← hmap, ← hmap, IsScalarTower.algebraMap_apply K'[X] (RatFunc K') E,
        IsScalarTower.algebraMap_apply K'[X] (RatFunc K') E]
      exact div_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.algebraMap_mem _ _)
    let S : IntermediateField L E := Subfield.toIntermediateField ((RatFunc K')⟮y⟯).toSubfield fun x ↦ by
      obtain ⟨p, q, rfl⟩ := hspan x
      rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact add_mem (hF p) (mul_mem (hF q) (mem_adjoin_simple_self _ _))
    have hle : adjoin L {c : E | c′ = 0} ≤ S := adjoin_le_iff.2 fun c hc ↦ by
      have h : c = algebraMap (RatFunc K') E (algebraMap K'[X] (RatFunc K') (C ⟨c, hcint c hc⟩)) := by
        rw [← IsScalarTower.algebraMap_apply]; exact (aeval_C t (⟨c, hcint c hc⟩ : K')).symm
      rw [h]
      exact ((RatFunc K')⟮y⟯).algebraMap_mem _
    exact eq_top_iff.2 fun x _ ↦ hle (by rw [hgen]; trivial)
  -- away from a constant is everywhere
  have haway : ∀ x : E, AwayInt φ (C c₀) x → φ.IsIntegralElem x := fun x ⟨N, hN⟩ ↦ by
    have h0 : φ (C c₀) ≠ 0 := (map_ne_zero_iff φ hinj).2 (C_ne_zero.2 hc₀)
    have h := (φ.isIntegralElem_map (x := C c₀⁻¹ ^ N)).mul φ hN
    rwa [map_pow, ← mul_assoc, ← mul_pow, ← map_mul, ← C_mul, inv_mul_cancel₀ hc₀, C_1, map_one, one_pow, one_mul] at h
  obtain ⟨c, hc⟩ := const_of_unit_odd (by rwa [natDegree_map]) hy2 htop hu.1 (hφint u (haway u hu.2.1)) (hφint _ (haway _ hu.2.2))
  have hcu : u = (c : E) := hc.trans (aeval_C t c)
  refine ⟨1, one_ne_zero, u, hu.1, ?_, fun _ ↦ 0, by simp⟩
  rw [hcu]
  exact (mem_algebraicClosure_iff.1 c.2).isIntegral

/-- `logCover_odd` in codes: the list `(X, [])` for the curve `θ² + c₁ θ + c₀ = 0` with `c₁ = 0` and `c₀` of odd degree, and a constant `e`. -/
theorem constCovers_odd [FaithfulSMul K[X] L] {α : Type} {O : COps α} {M : CField α K O} {θ : L} {fs : Ech.Row α} (S : Setup M θ 1 fs)
    (hspan : ⊤ ≤ Submodule.span (RatFunc K) (Set.range fun i : Fin (1 + 1) ↦ θ ^ (i : ℕ))) {w : K[X]} (hW : NoNewConst w)
    (hD : ∀ p : K[X], (algebraMap K[X] L p)′ = algebraMap K[X] L (implicitDeriv w p)) (h1 : Ech.rsem M fs 1 = 0)
    (h0 : Odd (Ech.rsem M fs 0).natDegree) {e : GPoly α} {c₀ : K} (hc₀ : c₀ ≠ 0) (he : GPoly.toPoly M e = C c₀) :
    ConstCovers M θ 1 e [O.zero, O.one] [] := by
  refine constCovers_of_logCover (us := []) (by simp) ?_
  rw [he]
  refine logCover_odd hW hD (a := -Ech.rsem M fs 0) (by rwa [natDegree_neg]) (θ := θ) ?_ (fun x ↦ ?_) hc₀ _
  · have := S.hθ
    simpa [Finset.sum_range_succ, h1] using this
  · have hx := hspan (Submodule.mem_top (x := x))
    rw [show (Set.range fun i : Fin (1 + 1) ↦ θ ^ (i : ℕ)) = {1, θ} by ext z; simp [Fin.exists_fin_two, eq_comm], Submodule.mem_span_pair] at hx
    obtain ⟨p, q, rfl⟩ := hx
    exact ⟨p, q, by rw [Algebra.smul_def, Algebra.smul_def, mul_one]⟩

end Cover

end VerifiedRisch.R2
