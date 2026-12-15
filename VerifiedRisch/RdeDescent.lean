import VerifiedRisch.RdeBar

/-!
# Reading the ansatz back from `K̄` to `K`

* `ratFunc_descent`: a rational function over `K` that is a polynomial over `K̄` is a polynomial
  over `K` (its denominator stays coprime to its numerator);
* `descent_curve`: if `y` on the curve over `K` satisfies `ψbar y · D(x) = W(x, y)` over `K̄`
  with `deg_y W < n`, then `y · D(x) = Σ_{i<n} qᵢ(x) yⁱ` with `qᵢ ∈ K[x]` of the same degrees as
  the coefficients of `W`.
-/

open Polynomial CPoly Differential IntermediateField Curves

set_option linter.unusedSectionVars false

namespace VerifiedRisch

/-- **A rational function over `K` that is a polynomial over `L` is a polynomial over `K`.** -/
lemma ratFunc_descent {K L : Type*} [Field K] [Field L] (g : K →+* L) (r : RatFunc K) (p : L[X])
    (h : ratFuncMap g r = algebraMap L[X] (RatFunc L) p) :
    ∃ q : K[X], r = algebraMap K[X] (RatFunc K) q ∧ q.map g = p := by
  have hd0 : r.denom.map g ≠ 0 := (r.monic_denom.map g).ne_zero
  have hr := RatFunc.num_div_denom r
  rw [← hr, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap,
    div_eq_iff ((RatFunc.algebraMap_ne_zero) hd0), ← map_mul,
    (IsFractionRing.injective L[X] (RatFunc L)).eq_iff] at h
  have hcop : IsCoprime (r.num.map g) (r.denom.map g) :=
    (RatFunc.isCoprime_num_denom r).map (mapRingHom g)
  have hu : IsUnit (r.denom.map g) := hcop.isUnit_of_dvd' (Dvd.intro_left _ h.symm) dvd_rfl
  have h1 : r.denom = 1 := by
    have hdeg : (r.denom.map g).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map] at hdeg
    exact eq_one_of_monic_natDegree_zero r.monic_denom hdeg
  refine ⟨r.num, ?_, ?_⟩
  · conv_lhs => rw [← hr]
    rw [h1, map_one, div_one]
  · rw [h, h1, Polynomial.map_one, mul_one]

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}
variable (hS : C0.shapeOK = true) (habs : AbsIrr f C0)
  [Fact (Irreducible (FbarX f C0))] [Fact (FbarX f C0).Monic]
  [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic]

attribute [local instance] ρAlg

lemma evXY_bar (W : (Kbar f)[X][X]) : (curveBar hS habs).evXY W =
    AdjoinRoot.mk (FbarX f C0) (W.map (algebraMap (Kbar f)[X] (RatFunc (Kbar f)))) := by
  change (W.map (aeval (xb f C0)).toRingHom).eval (AdjoinRoot.root _) = _
  have h : (aeval (xb f C0)).toRingHom =
      (AdjoinRoot.of _).comp (algebraMap (Kbar f)[X] (RatFunc (Kbar f))) :=
    RingHom.ext fun q ↦ by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_xb]; rfl
  rw [h, ← Polynomial.map_map, eval_map, ← AdjoinRoot.aeval_eq, aeval_def,
    AdjoinRoot.algebraMap_eq]

include hS habs in
lemma natDegree_fbarX : (FbarX f C0).natDegree = C0.n := by
  rw [FbarX, natDegree_map_eq_of_injective (IsFractionRing.injective _ _)]
  exact natDegree_F_bar hS habs

include hS habs in
lemma natDegree_fx : (FX f C0).natDegree = C0.n := by
  rw [← natDegree_fbarX hS habs, ← fx_map, natDegree_map]

/-- **Descent of the ansatz.** -/
theorem descent_curve (y : LC f C0) (D : (NFK.NF f)[X]) (Wz : (Kbar f)[X][X])
    (hWn : Wz.natDegree < C0.n)
    (h : ψbar f C0 y * aeval (curveBar hS habs).x (D.map (algebraMap (NFK.NF f) (Kbar f))) =
      (curveBar hS habs).evXY Wz) :
    ∃ q : ℕ → (NFK.NF f)[X], (∀ i, (q i).map (algebraMap (NFK.NF f) (Kbar f)) = Wz.coeff i) ∧
      y * AdjoinRoot.of _ (algebraMap (NFK.NF f)[X] (RatFunc (NFK.NF f)) D) =
        ∑ i ∈ Finset.range C0.n, AdjoinRoot.of _ (algebraMap (NFK.NF f)[X] (RatFunc (NFK.NF f))
          (q i)) * AdjoinRoot.root _ ^ i := by
  have hmon : (FX f C0).Monic := Fact.out
  have hn := natDegree_fx hS habs
  have hn0 : 0 < C0.n := (CurveNF.shapeFacts C0 hS).1
  obtain ⟨p₀, rfl⟩ := AdjoinRoot.mk_surjective y
  set p := p₀ %ₘ FX f C0 with hpdef
  have hmk : AdjoinRoot.mk (FX f C0) p₀ = AdjoinRoot.mk _ p := by
    rw [hpdef, AdjoinRoot.mk_eq_mk]
    refine ⟨p₀ /ₘ FX f C0, ?_⟩
    have := modByMonic_add_div p₀ (FX f C0)
    linear_combination -this
  have hp : p.natDegree < C0.n := by
    rw [← hn]
    exact natDegree_modByMonic_lt _ hmon (fun h1 ↦ by
      rw [h1, natDegree_one] at hn; omega)
  set d : RatFunc (NFK.NF f) := algebraMap (NFK.NF f)[X] (RatFunc (NFK.NF f)) D with hd
  rw [hmk] at h ⊢
  rw [ψbar_mk, show (curveBar hS habs).x = xb f C0 from rfl, aeval_xb, evXY_bar,
    ← ratFuncMap_algebraMap, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← map_mul, AdjoinRoot.mk_eq_mk] at h
  have heq : p.map (ρ f) * C (ρ f d) =
      Wz.map (algebraMap (Kbar f)[X] (RatFunc (Kbar f))) := by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_natDegree_lt h ?_)
    rw [natDegree_fbarX hS habs]
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (natDegree_mul_C_le _ _).trans_lt (by rw [natDegree_map]; exact hp)
    · exact natDegree_map_le.trans_lt hWn
  have hc : ∀ i, ρ f (p.coeff i * d) = algebraMap (Kbar f)[X] (RatFunc (Kbar f)) (Wz.coeff i) :=
    fun i ↦ by
      have := congrArg (·.coeff i) heq
      simp only [coeff_mul_C, coeff_map] at this
      rw [map_mul, this]
  choose q hq using fun i ↦ ratFunc_descent _ _ _ (hc i)
  refine ⟨q, fun i ↦ (hq i).2, ?_⟩
  rw [← AdjoinRoot.mk_C, ← map_mul]
  conv_lhs => rw [as_sum_range' (p * C d) C0.n
    ((natDegree_mul_C_le _ _).trans_lt hp)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, coeff_mul_C,
    (hq i).1]

end CurveBar

end VerifiedRisch
