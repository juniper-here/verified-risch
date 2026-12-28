import VerifiedRisch.FlatResidue
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Derivatives with respect to a uniformizer are regular

Let `L` be a function field of one variable over a field `K` of characteristic zero, `v` a place of
`L/K` with uniformizer `π`, and `δ` a `K`-derivation of `L` with `δ π = 1`. Then `δ` maps `v` into
`v`. Consequently, for every `K`-derivation `dX` of `L`, `dX x / dX π ∈ v` for `x ∈ v`
(`div_dX_mem`), and a logarithmic derivative `dX u / u` has residue `ord_v u` (`hasResidue_logDeriv`).

The proof never chooses elements of `L` lifting residues.
1. `π` is transcendental over `K`, and `L` is algebraic over `K(π)` (transcendence degree one).
2. Every `x ∈ v` satisfies a primitive relation `P(π, x) = 0` with `P ∈ K[T][S]`; reducing it at
   `π = 0` shows that some `g ∈ K[S]` has `g(x)` in the maximal ideal and `g'(x)` a unit.
3. A uniform bound: `π^N δ x ∈ v` for all `x ∈ v`. Elements integral over `K[π]` lie in the
   `K[π]`-span of a trace-dual basis, so `δ` is bounded on them; every `x ∈ v` is a quotient `b / s`
   of such elements with `s` a unit of `v` (partial sums of the primitive relation).
4. Descent: from `g(x) = π u` and `δ (g x) = g'(x) δ x = u + π δ u`, the bound `N + 1` gives `N`.
-/

namespace VerifiedRisch.FlatResidue

open Polynomial

section Basic

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {v : ValuationSubring L}

theorem val_algebraMap_eq_one (hK : ∀ k : K, algebraMap K L k ∈ v) {k : K} (hk : k ≠ 0) :
    v.valuation (algebraMap K L k) = 1 := by
  refine le_antisymm ((v.valuation_le_one_iff _).2 (hK k)) ?_
  have h1 : v.valuation (algebraMap K L k) * v.valuation (algebraMap K L k⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hk, map_one, map_one]
  have h2 := (v.valuation_le_one_iff _).2 (hK k⁻¹)
  calc (1 : _) = _ := h1.symm
    _ ≤ v.valuation (algebraMap K L k) * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

theorem val_mul_lt_one {π y : L} (hπ : v.valuation π < 1) (hy : y ∈ v) :
    v.valuation (π * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((v.valuation_le_one_iff _).2 hy)) hπ

/-- An element of `v` with valuation one has its inverse in `v`. -/
theorem inv_mem_of_val_eq_one {w : L} (hw : v.valuation w = 1) : w⁻¹ ∈ v := by
  rw [← v.valuation_le_one_iff, map_inv₀, hw, inv_one]

theorem mem_of_val_eq_one {w : L} (hw : v.valuation w = 1) : w ∈ v := by
  rw [← v.valuation_le_one_iff, hw]

theorem ne_zero_of_val_eq_one {w : L} (hw : v.valuation w = 1) : w ≠ 0 := by
  rintro rfl
  simp at hw

/-- If `u * z ∈ v` and `u` has valuation one, then `z ∈ v`. -/
theorem mem_of_val_mul {u z : L} (hu : v.valuation u = 1) (h : u * z ∈ v) : z ∈ v := by
  rw [← v.valuation_le_one_iff] at h ⊢
  rwa [map_mul, hu, one_mul] at h

variable (hK : ∀ k : K, algebraMap K L k ∈ v) {π : L} (hπv : π ∈ v)
include hK hπv

theorem aeval_mem (q : K[X]) : aeval π q ∈ v := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (hK a) (pow_mem hπv n)

omit hK hπv in
theorem aeval_eq_coeff_zero_add (q : K[X]) :
    aeval π q = algebraMap K L (q.coeff 0) + π * aeval π (divX q) := by
  conv_lhs => rw [← X_mul_divX_add q]
  rw [map_add, map_mul, aeval_X, aeval_C, add_comm]

theorem val_aeval_eq_one (hπ : v.valuation π < 1) {q : K[X]} (hq : q.coeff 0 ≠ 0) :
    v.valuation (aeval π q) = 1 := by
  rw [aeval_eq_coeff_zero_add q, add_comm,
    Valuation.map_add_eq_of_lt_right _ (by
      rw [val_algebraMap_eq_one hK hq]; exact val_mul_lt_one hπ (aeval_mem hK hπv _)),
    val_algebraMap_eq_one hK hq]

theorem val_aeval_lt_one (hπ : v.valuation π < 1) {q : K[X]} (hq : q.coeff 0 = 0) :
    v.valuation (aeval π q) < 1 := by
  rw [aeval_eq_coeff_zero_add q, hq, map_zero, zero_add]
  exact val_mul_lt_one hπ (aeval_mem hK hπv _)

omit hK hπv in
theorem exists_X_pow_mul {q : K[X]} (hq : q ≠ 0) : ∃ e : ℕ, ∃ r : K[X], q = X ^ e * r ∧ r.coeff 0 ≠ 0 := by
  obtain ⟨r, hr, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 0
  refine ⟨_, r, by simpa using hr, ?_⟩
  intro h0
  exact hdvd (by simpa using X_dvd_iff.2 h0)

/-- A uniformizer is transcendental over `K`. -/
theorem transcendental_of_val (hπ0 : π ≠ 0) (hπ : v.valuation π < 1) : Transcendental K π := by
  rintro ⟨q, hq, h0⟩
  obtain ⟨e, r, rfl, hr⟩ := exists_X_pow_mul hq
  rw [map_mul, map_pow, aeval_X] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · exact hπ0 (pow_eq_zero_iff'.1 h).1
  · exact ne_zero_of_val_eq_one (val_aeval_eq_one hK hπv hπ hr) h

end Basic

section Relation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- In a function field of one variable, any transcendental `π` is a transcendence basis. -/
theorem isTranscendenceBasis_of_transcendental {X : L}
    (hXalg : Algebra.IsAlgebraic (IntermediateField.adjoin K {X}) L) {π : L}
    (hπt : Transcendental K π) : IsTranscendenceBasis K (fun _ : Unit ↦ π) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin K {X}) L :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin K {X}) (IntermediateField.adjoin K {X}) L
  have h1 : Algebra.trdeg K L ≤ 1 := by
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({X} : Set L)
  refine AlgebraicIndependent.isTranscendenceBasis_of_lift_trdeg_le_of_finite
    (algebraicIndependent_unique_type_iff.2 hπt) ?_
  simpa using h1

theorem isAlgebraic_adjoin_of_transcendental {X : L}
    (hXalg : Algebra.IsAlgebraic (IntermediateField.adjoin K {X}) L) {π : L}
    (hπt : Transcendental K π) : Algebra.IsAlgebraic (Algebra.adjoin K {π}) L := by
  have := (isTranscendenceBasis_of_transcendental hXalg hπt).isAlgebraic
  rwa [Set.range_const] at this

theorem isAlgebraic_adjoin_field_of_transcendental {X : L}
    (hXalg : Algebra.IsAlgebraic (IntermediateField.adjoin K {X}) L) {π : L}
    (hπt : Transcendental K π) : Algebra.IsAlgebraic (IntermediateField.adjoin K {π}) L := by
  have := (isTranscendenceBasis_of_transcendental hXalg hπt).isAlgebraic_field
  rwa [Set.range_const] at this

/-- Every element satisfies a nonzero relation `P(π, z) = 0` with `P ∈ K[T][S]`. -/
theorem exists_rel {π : L} (hπt : Transcendental K π)
    (hA : Algebra.IsAlgebraic (Algebra.adjoin K {π}) L) (z : L) :
    ∃ P : K[X][X], P ≠ 0 ∧ P.eval₂ (aeval π).toRingHom z = 0 := by
  obtain ⟨p, hp, hz⟩ := hA.isAlgebraic z
  set e := algEquivOfTranscendental K π hπt
  refine ⟨p.map e.symm.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).2 hp, ?_⟩
  rw [eval₂_map]
  have : (aeval π).toRingHom.comp e.symm.toRingHom = algebraMap (Algebra.adjoin K {π}) L := by
    refine RingHom.ext fun a ↦ ?_
    conv_rhs => rw [← e.apply_symm_apply a]
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe, e,
      algEquivOfTranscendental_apply]
    exact aeval_algHom_apply (Algebra.adjoin K {π}).val
      (⟨π, Algebra.self_mem_adjoin_singleton K π⟩ : Algebra.adjoin K {π}) _
  rw [this]
  exact hz

/-- Every element satisfies a primitive relation `P(π, z) = 0`. -/
theorem exists_rel_primitive {π : L} (hπt : Transcendental K π)
    (hA : Algebra.IsAlgebraic (Algebra.adjoin K {π}) L) (z : L) :
    ∃ P : K[X][X], P.IsPrimitive ∧ P.eval₂ (aeval π).toRingHom z = 0 := by
  classical
  obtain ⟨P, hP, hz⟩ := exists_rel hπt hA z
  refine ⟨P.primPart, P.isPrimitive_primPart, ?_⟩
  rw [P.eq_C_content_mul_primPart, eval₂_mul, eval₂_C] at hz
  refine (mul_eq_zero.1 hz).resolve_left fun h ↦ ?_
  exact (content_eq_zero_iff.not.2 hP)
    (transcendental_iff_injective.1 hπt (by simpa using h))

omit [Field L] [Algebra K L] in
theorem exists_coeff_coeff_zero_ne {P : K[X][X]} (hP : P.IsPrimitive) :
    ∃ i, (P.coeff i).coeff 0 ≠ 0 := by
  by_contra! h
  exact not_isUnit_X (hP X ((C_dvd_iff_dvd_coeff _ _).2 fun i ↦ X_dvd_iff.2 (h i)))

end Relation

section Residue

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {v : ValuationSubring L}
  (hK : ∀ k : K, algebraMap K L k ∈ v) {π : L} (hπv : π ∈ v) (hπ1 : v.valuation π < 1)
include hK hπv hπ1

/-- Reducing a primitive relation at `π = 0`: some nonzero `f ∈ K[S]` has `f(x)` in the maximal
ideal. -/
theorem exists_poly_val_lt_one {x : L} (hx : x ∈ v) {P : K[X][X]} (hP : P.IsPrimitive)
    (hPx : P.eval₂ (aeval π).toRingHom x = 0) :
    ∃ f : K[X], f ≠ 0 ∧ v.valuation (aeval x f) < 1 := by
  obtain ⟨i, hi⟩ := exists_coeff_coeff_zero_ne hP
  refine ⟨P.map (evalRingHom 0), fun h ↦ hi ?_, ?_⟩
  · have := congrArg (coeff · i) h
    simpa [coeff_map, coeff_zero_eq_eval_zero] using this
  have h1 := eval₂_eq_sum_range' (aeval π).toRingHom (Nat.lt_succ_self P.natDegree) x
  have h2 : aeval x (P.map (evalRingHom 0)) = ∑ i ∈ Finset.range (P.natDegree + 1),
      algebraMap K L ((P.coeff i).coeff 0) * x ^ i := by
    rw [aeval_def, eval₂_map, eval₂_eq_sum_range' _ (Nat.lt_succ_self _)]
    simp [coeff_zero_eq_eval_zero]
  have h3 : aeval x (P.map (evalRingHom 0)) = -(π * ∑ i ∈ Finset.range (P.natDegree + 1),
      aeval π (divX (P.coeff i)) * x ^ i) := by
    rw [h2, eq_neg_iff_add_eq_zero, ← hPx, h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [aeval_eq_coeff_zero_add (P.coeff i)]
    ring
  rw [h3, Valuation.map_neg]
  exact val_mul_lt_one hπ1 (sum_mem fun i _ ↦ mul_mem (aeval_mem hK hπv _) (pow_mem hx _))

omit hπv hπ1 in
/-- A polynomial `g` with `g(x)` in the maximal ideal and `g'(x)` a unit (one of least degree among
those with `g(x)` in the maximal ideal). -/
theorem exists_poly_val_lt_one_deriv [CharZero K] {x : L} (hx : x ∈ v)
    (hf : ∃ f : K[X], f ≠ 0 ∧ v.valuation (aeval x f) < 1) :
    ∃ g : K[X], v.valuation (aeval x g) < 1 ∧ v.valuation (aeval x (derivative g)) = 1 := by
  classical
  have hex : ∃ n, ∃ f : K[X], f ≠ 0 ∧ f.natDegree = n ∧ v.valuation (aeval x f) < 1 := by
    obtain ⟨f, hf0, hfx⟩ := hf
    exact ⟨_, f, hf0, rfl, hfx⟩
  obtain ⟨g, hg0, hgd, hgx⟩ := Nat.find_spec hex
  refine ⟨g, hgx, le_antisymm ((v.valuation_le_one_iff _).2 (aeval_mem hK hx _)) ?_⟩
  by_contra hlt
  push Not at hlt
  have hdeg : g.natDegree ≠ 0 := by
    intro h0
    rw [natDegree_eq_zero] at h0
    obtain ⟨c, rfl⟩ := h0
    have hc : c ≠ 0 := by rintro rfl; exact hg0 (by simp)
    rw [aeval_C, val_algebraMap_eq_one hK hc] at hgx
    exact lt_irrefl _ hgx
  have hd0 : derivative g ≠ 0 := fun h ↦ hdeg (derivative_eq_zero.1 h)
  exact Nat.find_min hex (hgd ▸ natDegree_derivative_lt hdeg) ⟨_, hd0, rfl, hlt⟩

/-- Archimedean property: every element becomes regular after multiplication by a power of `π`. -/
theorem exists_pow_mul_mem (hπt : Transcendental K π)
    (hA : Algebra.IsAlgebraic (Algebra.adjoin K {π}) L) (z : L) : ∃ N : ℕ, π ^ N * z ∈ v := by
  by_cases hz : z ∈ v
  · exact ⟨0, by simpa using hz⟩
  have hz0 : z ≠ 0 := by rintro rfl; exact hz (zero_mem v)
  have hw : z⁻¹ ∈ v := (v.mem_or_inv_mem z).resolve_left hz
  obtain ⟨P, hP, hPz⟩ := exists_rel hπt hA z
  obtain ⟨e, r, her, hr⟩ := exists_X_pow_mul (leadingCoeff_ne_zero.2 hP)
  have hr1 := val_aeval_eq_one hK hπv hπ1 hr
  refine ⟨e, mem_of_val_mul hr1 ?_⟩
  set d := P.natDegree with hd
  have hcd : aeval π (P.coeff d) = π ^ e * aeval π r := by
    rw [← leadingCoeff, her, map_mul, map_pow, aeval_X]
  have hcd0 : aeval π (P.coeff d) ≠ 0 := fun h ↦
    leadingCoeff_ne_zero.2 hP (transcendental_iff_injective.1 hπt (by rw [leadingCoeff, h, map_zero]))
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_self d), Finset.sum_range_succ] at hPz
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hPz
  have hd1 : d ≠ 0 := by
    intro h0
    rw [h0, Finset.sum_range_zero, zero_add, pow_zero, mul_one] at hPz
    exact hcd0 (h0 ▸ hPz)
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd1
  have key : aeval π (P.coeff d) * z = -∑ i ∈ Finset.range d,
      aeval π (P.coeff i) * z⁻¹ ^ (d' - i) := by
    have hmul := congrArg (· * z⁻¹ ^ d') hPz
    simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
    have hzz : z ^ (d' + 1) * z⁻¹ ^ d' = z := by
      rw [pow_succ, mul_comm (z ^ d') z, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow,
        mul_one]
    have h1 : aeval π (P.coeff d) * z ^ d * z⁻¹ ^ d' = aeval π (P.coeff d) * z := by
      rw [mul_assoc, hd', Nat.succ_eq_add_one, hzz]
    rw [h1] at hmul
    rw [eq_neg_iff_add_eq_zero, add_comm, ← hmul]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ d' := by rw [Finset.mem_range, hd'] at hi; omega
    have hgen : ∀ k, z ^ i * z⁻¹ ^ (i + k) = z⁻¹ ^ k := fun k ↦ by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, one_mul]
    have := hgen (d' - i)
    rw [Nat.add_sub_cancel' hi'] at this
    rw [mul_assoc, this]
  rw [show aeval π r * (π ^ e * z) = aeval π (P.coeff d) * z by rw [hcd]; ring, key]
  exact neg_mem (sum_mem fun i _ ↦ mul_mem (aeval_mem hK hπv _) (pow_mem hw _))

end Residue

section PartialSums

variable {R L : Type*} [CommRing R] [Field L] [Algebra R L]

/-- **Partial sums of a relation are integral.** If `∑_{i ≤ d} cᵢ xⁱ = 0`, then for `k ≤ d` the
partial sum `t_k = ∑_{i ≤ d - k} c_{k+i} xⁱ` is integral over `R`: it maps the span of
`1, x, …, x^d` into itself, since also `x^k t_k = -∑_{i < k} cᵢ xⁱ`. -/
theorem isIntegral_partialSum (c : ℕ → R) (d : ℕ) (x : L)
    (h : ∑ i ∈ Finset.range (d + 1), algebraMap R L (c i) * x ^ i = 0) {k : ℕ} (hk : k ≤ d) :
    IsIntegral R (∑ i ∈ Finset.range (d + 1 - k), algebraMap R L (c (k + i)) * x ^ i) := by
  set t := ∑ i ∈ Finset.range (d + 1 - k), algebraMap R L (c (k + i)) * x ^ i with ht
  have hid : x ^ k * t = -∑ i ∈ Finset.range k, algebraMap R L (c i) * x ^ i := by
    have hs := Finset.sum_range_add (fun i ↦ algebraMap R L (c i) * x ^ i) k (d + 1 - k)
    rw [Nat.add_sub_cancel' (by omega : k ≤ d + 1)] at hs
    rw [eq_neg_iff_add_eq_zero, ← h, hs, ht, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add]
    ring
  let N : Submodule R L := Submodule.span R ((fun i : ℕ ↦ x ^ i) '' Set.Iio (d + 1))
  have hmem : ∀ i ≤ d, x ^ i ∈ N := fun i hi ↦
    Submodule.subset_span ⟨i, by simp only [Set.mem_Iio]; omega, rfl⟩
  have hN0 : N ≠ ⊥ := by
    intro h0
    have := hmem 0 (Nat.zero_le _)
    rw [h0, Submodule.mem_bot, pow_zero] at this
    exact one_ne_zero this
  have hfg : N.FG := Submodule.fg_span ((Set.finite_Iio _).image _)
  have hle : N ≤ N.comap (LinearMap.mulLeft R t) := by
    rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    simp only [Set.mem_Iio] at hm
    show t * x ^ m ∈ N
    by_cases hmk : m < k
    · rw [ht, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [mul_assoc, ← pow_add, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (hmem _ (by omega))
    · push Not at hmk
      have he : t * x ^ m = -∑ i ∈ Finset.range k, algebraMap R L (c i) * x ^ (i + (m - k)) := by
        rw [show x ^ m = x ^ k * x ^ (m - k) by rw [← pow_add]; congr 1; omega, ← mul_assoc,
          mul_comm t, hid, neg_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc, ← pow_add]
      rw [he]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ ?_)
      rw [Finset.mem_range] at hi
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (hmem _ (by omega))
  exact isIntegral_of_smul_mem_submodule N hN0 hfg t fun n hn ↦ hle hn

end PartialSums

section Bound

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {v : ValuationSubring L}
  (hK : ∀ k : K, algebraMap K L k ∈ v) {π : L} (hπv : π ∈ v) (hπ1 : v.valuation π < 1)
  (hπt : Transcendental K π) (hA : Algebra.IsAlgebraic (Algebra.adjoin K {π}) L)
include hK hπv hπ1 hπt hA

theorem eventually_pow_mul_mem (z : L) : ∀ᶠ M in Filter.atTop, π ^ M * z ∈ v := by
  obtain ⟨N, hN⟩ := exists_pow_mul_mem hK hπv hπ1 hπt hA z
  refine Filter.eventually_atTop.2 ⟨N, fun M hM ↦ ?_⟩
  rw [← Nat.sub_add_cancel hM, pow_add, mul_assoc]
  exact mul_mem (pow_mem hπv _) hN

omit hπ1 hπt hA in
/-- A `K`-derivation with `δ π = 1` maps `K[π]` into `v`. -/
theorem deriv_mem_of_mem_adjoin (δ : Derivation K L L) (hδ : δ π = 1) {a : L}
    (ha : a ∈ Algebra.adjoin K {π}) : δ a ∈ v := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨q, rfl⟩ := ha
  change δ (aeval π q) ∈ v
  rw [Derivation.map_aeval, hδ, smul_eq_mul, mul_one]
  exact aeval_mem hK hπv _

omit hπ1 hπt hA in
theorem mem_of_mem_adjoin {a : L} (ha : a ∈ Algebra.adjoin K {π}) : a ∈ v := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨q, rfl⟩ := ha
  exact aeval_mem hK hπv q

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- **`δ` is bounded on elements integral over `K[π]`**: they lie in the `K[π]`-span of a
trace-dual basis of `L/K(π)`. -/
theorem exists_bound_integral [CharZero K] [FiniteDimensional (IntermediateField.adjoin K {π}) L]
    (δ : Derivation K L L) (hδ : δ π = 1) :
    ∃ N : ℕ, ∀ y : L, IsIntegral (Algebra.adjoin K {π}) y → π ^ N * δ y ∈ v := by
  classical
  have : IsIntegrallyClosed (Algebra.adjoin K {π}) :=
    IsIntegrallyClosed.of_equiv (algEquivOfTranscendental K π hπt).toRingEquiv
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral (Algebra.adjoin K {π})
    (IntermediateField.adjoin K {π}) L
  have hspan := integralClosure_le_span_dualBasis b hb
  set b' := (Algebra.traceForm (IntermediateField.adjoin K {π}) L).dualBasis
    (traceForm_nondegenerate _ L) b
  have hev : ∀ i : s, ∀ᶠ M in Filter.atTop, π ^ M * b' i ∈ v ∧ π ^ M * δ (b' i) ∈ v := fun i ↦
    (eventually_pow_mul_mem hK hπv hπ1 hπt hA _).and (eventually_pow_mul_mem hK hπv hπ1 hπt hA _)
  obtain ⟨N, hN⟩ := (Filter.eventually_all.2 hev).exists
  refine ⟨N, fun y hy ↦ ?_⟩
  have hy' : y ∈ Submodule.span (Algebra.adjoin K {π}) (Set.range b') :=
    hspan ((mem_integralClosure_iff _ _).2 hy)
  refine (Submodule.span_induction (p := fun y _ ↦ π ^ N * y ∈ v ∧ π ^ N * δ y ∈ v)
    ?_ ?_ ?_ ?_ hy').2
  · rintro _ ⟨i, rfl⟩
    exact hN i
  · simp
  · intro x y _ _ hx hy
    rw [map_add, mul_add, mul_add]
    exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  · intro a x _ hx
    have hsm : a • x = (a : L) * x := by rw [Subalgebra.smul_def, smul_eq_mul]
    have ha : (a : L) ∈ v := mem_of_mem_adjoin hK hπv a.2
    have hda := deriv_mem_of_mem_adjoin hK hπv δ hδ a.2
    rw [hsm, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rw [mul_left_comm]
      exact mul_mem ha hx.1
    · rw [show π ^ N * ((a : L) * δ x + x * δ a) = a * (π ^ N * δ x) + δ a * (π ^ N * x) by ring]
      exact add_mem (mul_mem ha hx.2) (mul_mem hda hx.1)

/-- **Uniform bound on `v`.** Every `x ∈ v` is `b / s` with `b, s` integral over `K[π]` and `s` a
unit of `v`: with `P(π, x) = 0` primitive and `j` the last index whose coefficient does not vanish
at `π = 0`, take the partial sums `s = t_j` and `b = x t_j = t_{j-1} - c_{j-1}`. -/
theorem exists_bound [CharZero K] [FiniteDimensional (IntermediateField.adjoin K {π}) L]
    (δ : Derivation K L L) (hδ : δ π = 1) : ∃ N : ℕ, ∀ x ∈ v, π ^ N * δ x ∈ v := by
  classical
  obtain ⟨N, hN⟩ := exists_bound_integral hK hπv hπ1 hπt hA δ hδ
  refine ⟨N, fun x hx ↦ ?_⟩
  obtain ⟨P, hP, hPx⟩ := exists_rel_primitive hπt hA x
  set d := P.natDegree with hd
  set e := algEquivOfTranscendental K π hπt
  let c : ℕ → Algebra.adjoin K {π} := fun i ↦ e (P.coeff i)
  have hc : ∀ i, algebraMap (Algebra.adjoin K {π}) L (c i) = aeval π (P.coeff i) := fun i ↦
    (aeval_algHom_apply (Algebra.adjoin K {π}).val
      (⟨π, Algebra.self_mem_adjoin_singleton K π⟩ : Algebra.adjoin K {π}) _).symm
  have hrel : ∑ i ∈ Finset.range (d + 1), algebraMap _ L (c i) * x ^ i = 0 := by
    rw [eval₂_eq_sum_range' _ (Nat.lt_succ_self d)] at hPx
    simpa [hc] using hPx
  -- the last index whose coefficient does not vanish at `π = 0`
  obtain ⟨i₀, hi₀⟩ := exists_coeff_coeff_zero_ne hP
  have hle : ∀ i, (P.coeff i).coeff 0 ≠ 0 → i ≤ d := fun i hi ↦
    le_natDegree_of_ne_zero (fun h ↦ hi (by rw [h, coeff_zero]))
  set J := (Finset.range (d + 1)).filter (fun i ↦ (P.coeff i).coeff 0 ≠ 0)
  have hJ : J.Nonempty :=
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hle _ hi₀)), hi₀⟩⟩
  set j := J.max' hJ
  have hj : (P.coeff j).coeff 0 ≠ 0 := (Finset.mem_filter.1 (J.max'_mem hJ)).2
  have hjd : j ≤ d := hle _ hj
  have hgt : ∀ i, j < i → (P.coeff i).coeff 0 = 0 := fun i hi ↦ by
    by_contra h
    have : i ∈ J := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hle _ h)), h⟩
    exact absurd (J.le_max' i this) (not_le.2 hi)
  -- partial sums
  let t : ℕ → L := fun k ↦ ∑ i ∈ Finset.range (d + 1 - k), algebraMap _ L (c (k + i)) * x ^ i
  have hsplit : ∀ k, k ≤ d → t k = algebraMap _ L (c k) + x * t (k + 1) := by
    intro k hk
    simp only [t]
    rw [show d + 1 - k = (d + 1 - (k + 1)) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum,
      add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show k + (i + 1) = k + 1 + i by ring, pow_succ]
      ring
  have hint : ∀ k, k ≤ d → IsIntegral (Algebra.adjoin K {π}) (t k) := fun k hk ↦
    isIntegral_partialSum c d x hrel hk
  obtain ⟨w, hwv, hwt⟩ : ∃ w ∈ v, t (j + 1) = π * w := by
    refine ⟨∑ i ∈ Finset.range (d + 1 - (j + 1)), aeval π (divX (P.coeff (j + 1 + i))) * x ^ i,
      sum_mem fun i _ ↦ mul_mem (aeval_mem hK hπv _) (pow_mem hx _), ?_⟩
    simp only [t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc, aeval_eq_coeff_zero_add (P.coeff (j + 1 + i)), hgt _ (by omega), map_zero, zero_add]
    ring
  have hcj : v.valuation (algebraMap _ L (c j)) = 1 := by
    rw [hc]
    exact val_aeval_eq_one hK hπv hπ1 hj
  have ht1 : v.valuation (t j) = 1 := by
    rw [hsplit j hjd, hwt, add_comm, Valuation.map_add_eq_of_lt_right, hcj]
    rw [hcj, mul_left_comm]
    exact val_mul_lt_one hπ1 (mul_mem hx hwv)
  have hj0 : j ≠ 0 := by
    intro h0
    have h00 : t 0 = 0 := by simpa [t] using hrel
    rw [h0, h00, map_zero] at ht1
    exact zero_ne_one ht1
  have hb : x * t j = t (j - 1) - algebraMap _ L (c (j - 1)) := by
    have := hsplit (j - 1) (by omega)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj0)] at this
    rw [this]
    ring
  have hbint : IsIntegral (Algebra.adjoin K {π}) (x * t j) :=
    hb ▸ (hint _ (by omega)).sub isIntegral_algebraMap
  refine mem_of_val_mul ht1 ?_
  have : t j * (π ^ N * δ x) = π ^ N * δ (x * t j) - x * (π ^ N * δ (t j)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [this]
  exact sub_mem (hN _ hbint) (mul_mem hx (hN _ (hint j hjd)))

end Bound

section Descent

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {v : ValuationSubring L}
  (hK : ∀ k : K, algebraMap K L k ∈ v) {π : L} (hπ : IsUnif v π)
include hK hπ

/-- **Descent.** If `π^(N+1) δ` maps `v` into `v`, so does `π^N δ`: with `g(x) = π u` and `g'(x)` a
unit, `g'(x) δ x = δ (π u) = u + π δ u`. -/
theorem descent_step [CharZero K] (δ : Derivation K L L) (hδ : δ π = 1) {N : ℕ}
    (hN : ∀ x ∈ v, π ^ (N + 1) * δ x ∈ v)
    (hres : ∀ x ∈ v, ∃ f : K[X], f ≠ 0 ∧ v.valuation (aeval x f) < 1) :
    ∀ x ∈ v, π ^ N * δ x ∈ v := by
  intro x hx
  have hπv : π ∈ v := (v.valuation_le_one_iff _).1 hπ.2.1.le
  obtain ⟨g, hg1, hg2⟩ := exists_poly_val_lt_one_deriv hK hx (hres x hx)
  obtain ⟨u, hu, hgu⟩ := hπ.2.2 _ hg1
  refine mem_of_val_mul hg2 ?_
  have h := congrArg δ hgu
  rw [Derivation.map_aeval, Derivation.leibniz, hδ, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_one] at h
  rw [mul_left_comm, h, mul_add, ← mul_assoc, ← pow_succ]
  exact add_mem (hN u hu) (mul_mem (pow_mem hπv N) hu)

/-- **A derivation with `δ π = 1` maps `v` into `v`.** -/
theorem deriv_mem_of_isUnif [CharZero K] (hπt : Transcendental K π)
    (hA : Algebra.IsAlgebraic (Algebra.adjoin K {π}) L)
    [FiniteDimensional (IntermediateField.adjoin K {π}) L]
    (δ : Derivation K L L) (hδ : δ π = 1) {x : L} (hx : x ∈ v) : δ x ∈ v := by
  have hπv : π ∈ v := (v.valuation_le_one_iff _).1 hπ.2.1.le
  obtain ⟨N, hN⟩ := exists_bound hK hπv hπ.2.1 hπt hA δ hδ
  have hres : ∀ x ∈ v, ∃ f : K[X], f ≠ 0 ∧ v.valuation (aeval x f) < 1 := fun x hx ↦
    let ⟨_, hP, hPx⟩ := exists_rel_primitive hπt hA x
    exists_poly_val_lt_one hK hπv hπ.2.1 hx hP hPx
  have key : ∀ n : ℕ, (∀ x ∈ v, π ^ n * δ x ∈ v) → ∀ x ∈ v, δ x ∈ v := by
    intro n
    induction n with
    | zero => intro h x hx; simpa using h x hx
    | succ n ih => intro h; exact ih (descent_step hK hπ δ hδ h hres)
  exact key N hN x hx

end Descent

section Pieces

variable {C K L : Type*} [Field C] [Field K] [Field L] [Algebra C K] [Algebra K L] [Algebra C L]
  [IsScalarTower C K L]

omit [Field C] [Algebra C K] [Algebra C L] [IsScalarTower C K L] in
/-- The logarithmic derivative of an integer power. -/
theorem deriv_zpow (D : Derivation K L L) {a : L} (ha : a ≠ 0) (n : ℤ) :
    D (a ^ n) = (n * D a / a) * a ^ n := by
  have hnat : ∀ m : ℕ, D (a ^ m) = (m * D a / a) * a ^ m := by
    intro m
    cases m with
    | zero => simp
    | succ m =>
      rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, pow_succ]
      field_simp
  cases n with
  | ofNat m => simpa using hnat m
  | negSucc m =>
    rw [zpow_negSucc, Derivation.leibniz_inv, hnat, smul_eq_mul, Int.cast_negSucc]
    field_simp

-- `hXt` and `hdX` belong to the setting of the statement; the proof does not need them.
set_option linter.unusedVariables false in
/-- Piece 2: derivatives of regular functions with respect to a uniformizer are regular.
`L` is a function field of one variable over `K`: algebraic over `K(X)` with `X` transcendental, and `dX X = 1`. -/
theorem div_dX_mem [CharZero K] (dX : Derivation K L L) (hfg : (⊤ : IntermediateField K L).FG)
    (X : L) (hXt : Transcendental K X) (hXalg : Algebra.IsAlgebraic (IntermediateField.adjoin K {X}) L)
    (hdX : dX X = 1)
    (v : ValuationSubring L) (hv : IsPlace (K := K) v) {π : L} (hπ : IsUnif v π) {x : L}
    (hx : x ∈ v) : dX x / dX π ∈ v := by
  by_cases h0 : dX π = 0
  · simp [h0]
  have hπv : π ∈ v := (v.valuation_le_one_iff _).1 hπ.2.1.le
  have hπt := transcendental_of_val hv.1 hπv hπ.1 hπ.2.1
  have hA := isAlgebraic_adjoin_of_transcendental hXalg hπt
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K {π}) L :=
    isAlgebraic_adjoin_field_of_transcendental hXalg hπt
  have : Algebra.EssFiniteType K L := IntermediateField.fg_top_iff.1 hfg
  have : Algebra.EssFiniteType (IntermediateField.adjoin K {π}) L :=
    Algebra.EssFiniteType.of_comp K _ L
  have : Module.Finite (IntermediateField.adjoin K {π}) L :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hδ : ((dX π)⁻¹ • dX) π = 1 := by
    rw [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ h0]
  have := deriv_mem_of_isUnif hv.1 hπ hπt hA _ hδ hx
  rwa [Derivation.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at this

-- As in piece 2, `hXt` and `hdX` are part of the setting; the instances over `C` are those of the
-- section's setting.
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
/-- Piece 3: a logarithmic derivative has the order as its residue. Same setting as piece 2. -/
theorem hasResidue_logDeriv [CharZero K] [CharZero C] (dX : Derivation K L L)
    (hfg : (⊤ : IntermediateField K L).FG)
    (X : L) (hXt : Transcendental K X) (hXalg : Algebra.IsAlgebraic (IntermediateField.adjoin K {X}) L)
    (hdX : dX X = 1)
    (v : ValuationSubring L) (hv : IsPlace (K := K) v)
    {u : L} {n : ℤ} (hu : OrdEq v u n) :
    HasResidue C dX v (dX u / u) (n : C) := by
  obtain ⟨π, hπ, w, hw, rfl⟩ := hu
  refine ⟨π, hπ, 0, ?_⟩
  have hw0 := ne_zero_of_val_eq_one hw
  have hπ0 := hπ.1
  have hlog : dX (π ^ n * w) / (π ^ n * w) = n * dX π / π + dX w / w := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_zpow dX hπ0 n]
    have : π ^ n ≠ 0 := zpow_ne_zero n hπ0
    field_simp
    ring
  rw [map_zero, sub_zero, map_intCast, hlog, add_sub_cancel_left,
    show dX w / w / dX π = dX w / dX π * w⁻¹ by ring]
  exact mul_mem (div_dX_mem dX hfg X hXt hXalg hdX v hv hπ (mem_of_val_eq_one hw))
    (inv_mem_of_val_eq_one hw)

end Pieces

end VerifiedRisch.FlatResidue
